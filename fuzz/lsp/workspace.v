module main

import json2
import modules.project { BuildConfig, Discovery }
import modules.host { Disk }
import modules.testkit.io { TempDir }
import modules.rpc { Payload }
import modules.lsp
import modules.server { Silent }
import modules.testkit.protocol { Client, ClientOptions, DocumentMethod }
import os
import rand
import rand.wyrand { WyRandRNG }

enum Library {
	left
	right
}

struct Consumer {
	source  string
	library Library
	site    lsp.Location
}

fn Consumer.generate(uri string) !Consumer {
	dependency := rand.element([Library.left, .right])!
	prefix := '// 中😀\n'.repeat(rand.intn(3)!)
	padding := '/* 中😀 */ '.repeat(rand.intn(3)!)
	alias := if rand.intn(2)! == 0 { 'api' } else { 'renamed' }
	content := prefix + 'import ${dependency.str()} as ${alias}\n' +
		'fn consumer() { ${padding}println(${alias}.shared()) }\n'
	site := workspace_encoding.locate(uri, content, 'shared')!
	return Consumer{content, dependency, site}
}

fn (doc Consumer) verify(mut s WorkspaceSequence,
	mut uses []lsp.Location) !DocumentState {
	target := s.libs[int(doc.library)]
	definition := NavigationCheck.definition
	references := NavigationCheck.references
	if doc.library == .left { uses << doc.site }
	if rand.intn(2)! == 0 {
		references.verify(mut s.client, s.main, uses)!
	}
	hits := definition.verify(mut s.client, doc.site, [target])!
	right := s.libs[int(Library.right)]
	if hits[0] != right { return DocumentState.zero() }
	references.verify(mut s.client, doc.site, [target, doc.site])!
	return .right_definition
}

const workspace_encoding = PositionEncoding{'utf-16', .utf16}

struct WorkspaceSequence {
	uri    string
	main   lsp.Location
	libs   []lsp.Location
	client &Client
mut:
	version int
	disk    ?Consumer
	overlay ?Consumer
}

fn WorkspaceSequence.new(root TempDir) !WorkspaceSequence {
	os.mkdir_all(root + '/unrelated')!
	manifest := if rand.intn(2)! == 0 { '' } else { 'invalid manifest' }
	os.write_file(root + '/unrelated/v.mod', manifest)!
	decoy := 'fn other(sha int, har int, are int, red int) {}'
	unrelated := root + '/unrelated/item.v'
	os.write_file(unrelated, 'module unrelated\n' + decoy)!
	os.write_file(root + '/v.mod', "Module { name: 'sequence' }")!
	base := root.uri()
	mut libs := []lsp.Location{}
	for name in ['left', 'right'] {
		path := '/${name}/library.v'
		source := 'module ${name}\npub fn shared() int { return 1 }\n'
		os.mkdir_all(root + '/' + name)!
		os.write_file(root + path, source)!
		libs << workspace_encoding.locate(base + path, source, 'shared')!
	}
	program := 'module main\nimport left as api\n' +
		'fn main() { println(api.shared()) }\n'
	os.write_file(root + '/main.v', program)!
	site := workspace_encoding.locate(base + '/main.v', program, 'shared')!
	root_uri := if rand.intn(2)! == 0 { ?string(base) } else { none }
	config := BuildConfig.from_platform('linux', 'amd64')!
	source := Discovery{ fs: Disk{}, config: config }
	options := ClientOptions{ root: root_uri, source: source }
	mut client := Client.initialize(protocol.save_caps, options)!
	client.open(site.uri, 1, program)!
	mut parent := base
	if root_uri != none && rand.intn(2)! == 0 {
		os.mkdir_all(root + '/unindexed')!
		parent += '/unindexed'
	}
	uri := parent + '/unsaved.v'
	return WorkspaceSequence{uri, site, libs, client, 1, none, none}
}

fn (mut s WorkspaceSequence) apply(step WorkspaceStep) !DocumentState {
	rand.seed([step.seed, step.seed >> 16])
	match step.action {
		.open { s.open()! }
		.edit { s.edit()! }
		.save { s.save()! }
		.close { s.close()! }
		.delete { s.delete()! }
		.query {}
	}
	return s.verify()
}

fn (mut s WorkspaceSequence) open() ! {
	if s.overlay != none { return }
	content := s.disk or { Consumer.generate(s.uri)! }
	s.version++
	assert s.client.open(s.uri, s.version, content.source)! is Silent
	s.overlay = content
}

fn (mut s WorkspaceSequence) edit() ! {
	if s.overlay == none { return }
	content := Consumer.generate(s.uri)!
	s.version++
	assert s.client.change(s.uri, s.version, content.source)! is Silent
	s.overlay = content
}

fn (mut s WorkspaceSequence) save() ! {
	content := s.overlay or { return }
	path := TempDir.file_path(s.uri)!
	os.write_file(path, content.source)!
	kind := if s.disk == none { 1 } else { 2 }
	s.disk = content
	if rand.intn(2)! == 0 { return s.watch(kind) }
	document := lsp.DocumentIdentifier{s.uri}
	params := json2.encode(lsp.DocumentParams{document})
	assert s.client.notify('textDocument/didSave', params)! is Silent
}

fn (mut s WorkspaceSequence) close() ! {
	if s.overlay == none { return }
	params := '{"textDocument":{"uri":${json2.encode(s.uri)}}}'
	action := s.client.notify('textDocument/didClose', params)!
	assert action is Silent
	s.overlay = none
}

fn (mut s WorkspaceSequence) delete() ! {
	if s.disk == none { return }
	path := TempDir.file_path(s.uri)!
	os.rm(path)!
	s.disk = none
	s.watch(3)!
}

fn (mut s WorkspaceSequence) watch(kind int) ! {
	uri := json2.encode(s.uri)
	params := '{"changes":[{"uri":${uri},"type":${kind}}]}'
	action := s.client.notify('workspace/didChangeWatchedFiles', params)!
	assert action is Silent
}

fn (mut s WorkspaceSequence) verify() !DocumentState {
	mut state := DocumentState.zero()
	if s.overlay != none { state.set(.opened) }
	if disk := s.disk {
		state.set(.saved)
		if disk.library == .right { state.set(.disk_right) }
	}
	left := s.libs[int(Library.left)]
	mut uses := [left, s.main]
	mut visible := s.disk
	if overlay := s.overlay { visible = overlay }
	if doc := visible {
		state |= doc.verify(mut s, mut uses)!
	}
	NavigationCheck.definition.verify(mut s.client, s.main, [left])!
	hits := NavigationCheck.references.verify(mut s.client, s.main, uses)!
	if hits.len > 2 { state.set(.listed_consumer) }
	return state
}

enum WorkspaceAction {
	open
	edit
	save
	close
	delete
	query
}

fn (a WorkspaceAction) enabled(state DocumentState) bool {
	return match a {
		.open { !state.has(.opened) }
		.edit, .save, .close { state.has(.opened) }
		.delete { state.has(.saved) }
		.query { true }
	}
}

enum NavigationCheck {
	implementation
	definition
	references
}

fn (kind NavigationCheck) verify(mut client Client, site lsp.Location,
	expected []lsp.Location) ![]lsp.Location {
	include := '{"includeDeclaration":true}'
	context := if kind == .references { include } else { '' }
	method := DocumentMethod{ name: kind.str(), context: context }
	reply := method.at(mut client.session, site.uri, site.range.start)
	if reply.outcome !is Payload { return error(reply.encode()) }
	payload := reply.outcome as Payload
	actual := if payload == Payload{} {
		[]lsp.Location{}
	} else {
		payload.decode[[]lsp.Location]()!
	}
	same := actual.len == expected.len && expected.all(it in actual)
	if same { return actual }
	want := json2.encode(expected)
	got := json2.encode(actual)
	return WorkspaceFailure{
		kind:   kind
		uri:    site.uri
		detail: '${kind} at ${site}: expected ${want}, got ${got}'
	}
}

struct WorkspaceFailure {
	kind   NavigationCheck
	uri    string
	detail string
}

fn (e WorkspaceFailure) msg() string {
	return e.detail
}

fn (e WorkspaceFailure) code() int {
	return int(e.kind)
}

fn WorkspaceFailure.same(first IError, second IError) bool {
	if first is WorkspaceFailure && second is WorkspaceFailure {
		return first.kind == second.kind && first.uri == second.uri
	}
	return first.msg() == second.msg()
}

@[flag]
enum DocumentState {
	opened
	saved
	disk_right
	right_definition
	listed_consumer
}

struct WorkspaceStep {
	action WorkspaceAction @[required]
	seed   u32             @[required]
}

struct WorkspacePlan {
	seed u32 @[required]
mut:
	steps []WorkspaceStep @[required]
}

fn WorkspacePlan.replay(path string) ! {
	mut plan := json2.decode[WorkspacePlan](os.read_file(path)!)!
	plan.run(none)!
}

fn (mut p WorkspacePlan) run(guide ?&WorkspaceSearch) ! {
	root := TempDir.create('sequence 中')!
	defer { root.remove() }
	rand.seed([p.seed, p.seed >> 16])
	mut session := WorkspaceSequence.new(root)!
	mut state := session.verify()!
	for step in p.steps { state = session.apply(step)! }
	if mut search := guide { search.extend(mut p, mut session, state)! }
	session.close()!
	document := lsp.DocumentIdentifier{session.main.uri}
	params := json2.encode(lsp.DocumentParams{document})
	session.client.notify('textDocument/didClose', params)!
	session.verify()!
}

fn (mut p WorkspacePlan) reproduces(failure IError) bool {
	p.run(none) or { return WorkspaceFailure.same(failure, err) }
	return false
}

const workspace_steps = 20

const workspace_actions = [
	WorkspaceAction.open,
	.edit,
	.save,
	.close,
	.delete,
	.query,
]!

struct WorkspaceSearch {
	SearchCorpus[WorkspacePlan]
mut:
	rng    WyRandRNG
	visits map[u32]u32
}

fn (mut s WorkspaceSearch) next(state DocumentState) WorkspaceStep {
	start := int(s.rng.u32() % u32(workspace_actions.len))
	base := u32(state) << 8
	mut best := WorkspaceAction.query
	mut minimum := max_u32
	for i in 0 .. workspace_actions.len {
		action := workspace_actions[(start + i) % workspace_actions.len]
		if !action.enabled(state) { continue }
		count := s.visits[base | u32(action)]
		if count >= minimum { continue }
		minimum = count
		best = action
		if count == 0 { break }
	}
	s.visits[base | u32(best)]++
	return WorkspaceStep{best, s.rng.u32()}
}

fn (mut s WorkspaceSearch) extend(mut p WorkspacePlan,
	mut session WorkspaceSequence, initial DocumentState) ! {
	mut state := initial
	for p.steps.len < workspace_steps {
		step := s.next(state)
		p.steps << step
		updated := session.apply(step)!
		route := u64(state) << 16 | u64(step.action) << 8 | u64(updated)
		s.retain(route, Witness[WorkspacePlan]{p, p.steps.len, 1})
		state = updated
	}
}

fn (mut search WorkspaceSearch) exercise(seed u32) ! {
	rand.seed([seed, seed >> 16])
	search.rng.seed([rand.u32(), seed])
	parent := search.parent() or { WorkspacePlan{seed, []} }
	length := int_min(parent.steps.len, workspace_steps - 1)
	mut plan := WorkspacePlan{parent.seed, parent.steps[..length].clone()}
	plan.run(search) or {
		return Campaign.reproduction('workspace', plan, err)
	}
}
