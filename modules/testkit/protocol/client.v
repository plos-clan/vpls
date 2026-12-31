module protocol

import modules.lsp { DiagnosticReport }
import modules.server { Action, RequestContext, Session }
import modules.host { Toolchain }
import json2
import modules.rpc { Codec, Id, Payload, Response }
import modules.text { Position }
import modules.vfs { Path, Store }
import modules.project {
	ImportContext,
	ImportKey,
	ImportLookup,
	SourceInputs,
	RenamePlan,
	PathRenames,
	WorkspaceInputs,
	ModuleSet,
	ModuleInputs,
	CapturedSources,
}

pub const save_caps = '{"textDocument":{"synchronization":{"didSave":true}}}'

pub struct DocumentMethod {
pub:
	name    string @[required]
	id      Id = i32(1)
	context string
}

pub fn (m DocumentMethod) at(mut session Session, uri string, point Position) Response {
	document := '{"uri":${json2.encode(uri)}}'
	context := if m.context == '' { '' } else { ',"context":' + m.context }
	args := '"textDocument":${document},"position":${json2.encode(point)}'
	packet := '{"jsonrpc":"2.0","id":${json2.encode(m.id)},' +
		'"method":"textDocument/${m.name}","params":{${args}${context}}}'
	message := Codec{}.decode(packet) or { panic(err) }
	return session.handle(message) as Response
}

@[params]
pub struct ClientOptions {
pub:
	source ?server.WorkspaceSource
	root   ?string
	lenses ?lsp.LensOptions
}

@[heap]
pub struct Workspace {
pub:
	store   &Store
	workers int = 1
pub mut:
	groups [][]project.Module[vfs.FileId]
}

pub fn (w &Workspace) entry_path(input Path) !Path {
	return input
}

pub fn (w &Workspace) resolve_path(path Path) !Path {
	return path
}

pub fn (w &Workspace) read(uri string) !string {
	id := w.store.id(uri) or { return error('missing source') }
	return w.store.view(id)!.text.content
}

pub fn (w &Workspace) run_file(uri string) !project.RunFile {
	return error('no configured build target')
}

pub fn (w &Workspace) rename_files(moves PathRenames,
	input WorkspaceInputs) !RenamePlan {
	return RenamePlan{}
}

pub fn (w &Workspace) rename_contexts(query project.RenameQuery,
	input WorkspaceInputs) !project.RenameContexts {
	return w.discover(input)!.rename_contexts(query)
}

pub fn (w &Workspace) discover(entries WorkspaceInputs) !project.Workspace {
	mut groups := []ModuleSet{cap: w.groups.len}
	mut files := CapturedSources{}
	for group in w.groups { groups << w.capture(group, mut files)! }

	for uri in entries.files {
		if uri in files { continue }
		input := project.Module[string]{uri, [uri]}
		groups << ModuleSet([input])
		files[uri] = project.CapturedFile{}
	}
	return project.Workspace{
		groups: groups
		files:  files
		local:  files.keys()
	}
}

fn (w &Workspace) capture(group ModuleInputs,
	mut files CapturedSources) !ModuleSet {
	mut modules := ModuleSet{ cap: group.len }
	for input in group {
		uris := input.files.map(w.store.uri(it)!)
		modules << project.Module[string]{input.path, uris}
		for uri in uris { files[uri] = project.CapturedFile{} }
	}
	return modules
}

pub fn (w &Workspace) import_context(uri string) !ImportContext {
	return ImportContext{ key: ImportKey(uri) }
}

pub fn (w &Workspace) imports(context ImportContext,
	inputs SourceInputs) !ImportLookup {
	mut paths := project.ImportModules{}
	caller := w.store.id(context.key) or { return paths }
	mut modules := []project.Module[vfs.FileId]{}
	for group in w.groups {
		if group.any(caller in it.files) { modules << group }
	}
	for item in modules {
		if caller in item.files { continue }
		path := item.path.identity()
		paths[path] = item.files.map(w.store.uri(it)!)
	}
	return paths
}

@[heap; noinit]
pub struct Client {
pub:
	store &Store
mut:
	workspace ?&Workspace
pub mut:
	session &Session
}

pub fn Client.workspace(root ?string) !&Client {
	source := Toolchain.system()!.workspace
	return Client.initialize(save_caps, root: root, source: source)
}

pub fn Client.start(encoding string, options ClientOptions) !&Client {
	capabilities := '{"general":' +
		'{"positionEncodings":[${json2.encode(encoding)}]},' +
		'"textDocument":{"diagnostic":{}}}'
	return Client.initialize(capabilities, options)
}

pub fn Client.initialize(capabilities string, options ClientOptions) !&Client {
	store := &Store{}
	mut memory := ?&Workspace(none)
	provider := options.source or {
		workspace := &Workspace{ store: store }
		memory = workspace
		server.WorkspaceSource(workspace)
	}
	mut client := &Client{store, memory, Session.new(store, provider)}
	root := json2.encode(options.root)
	params := '{"rootUri":${root},"capabilities":${capabilities},' +
		'"initializationOptions":${json2.encode(options.lenses)}}'
	response := client.request('initialize', params)!
	if response.outcome !is Payload { return error(response.encode()) }
	client.notify('initialized', '{}')!
	return client
}

pub fn (mut c Client) open(uri string, version i32, content string) !Action {
	file := json2.encode(uri)
	body := json2.encode(content)
	params := '{"textDocument":{"uri":${file},"version":${version},' +
		'"languageId":"v","text":${body}}}'
	return c.notify('textDocument/didOpen', params)
}

pub fn (mut c Client) change(uri string, rev int, content string) !Action {
	file := json2.encode(uri)
	changes := '[{"text":${json2.encode(content)}}]'
	params := '{"textDocument":{"uri":${file},"version":${rev}},' +
		'"contentChanges":${changes}}'
	return c.notify('textDocument/didChange', params)
}

pub fn (mut c Client) notify(method string, params string) !Action {
	name := json2.encode(method)
	body := '{"jsonrpc":"2.0","method":${name},"params":${params}}'
	return c.session.handle(Codec{}.decode(body)!)
}

pub fn (mut c Client) request(method string, params string,
	context RequestContext) !Response {
	name := json2.encode(method)
	body := '{"jsonrpc":"2.0","id":1,"method":${name},"params":${params}}'
	return c.session.handle(Codec{}.decode(body)!, context) as Response
}

pub fn (mut c Client) result[T](method string, params string) !T {
	reply := c.request(method, params)!
	outcome := reply.outcome
	if outcome !is Payload { return error(reply.encode()) }
	payload := outcome as Payload
	return payload.decode[T]()!
}

pub fn (mut c Client) modules(groups ...[]project.Module[vfs.FileId]) {
	mut workspace := c.workspace or { panic('expected memory workspace') }
	workspace.groups = groups
}

pub fn (mut c Client) pull(uri string, prior ?string) !DiagnosticReport {
	document := lsp.DocumentIdentifier{uri}
	params := lsp.DiagnosticParams{
		text_document:      document
		previous_result_id: prior
	}
	return c.result[DiagnosticReport](pull_method, json2.encode(params))
}
