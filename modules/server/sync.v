module server

import modules.formatting { IndentCursor }
import modules.lsp { DocumentVersion, FileAnchor, FileEvent }
import modules.project { WorkspaceRoots, EntryPaths }
import modules.analysis { Files, Projects, Project }
import modules.rpc { Fault, Payload }
import modules.text { Encoding }
import modules.vfs {
	Path,
	FileId,
	UriAlias,
	View,
	ChangedUris,
	DiskChanges,
	UriFilter,
}

type SyncHandler = fn (mut Documents, Payload) !

const entries_changed = Documents.paths[lsp.EntryFilesParams]
const files_renamed = Documents.paths[lsp.RenameFilesParams]
const sync_handlers = map[string]SyncHandler{
	'workspace/didCreateFiles':            entries_changed
	'workspace/didDeleteFiles':            entries_changed
	'workspace/didRenameFiles':            files_renamed
	'workspace/didChangeWatchedFiles':     Documents.watched_files
	'workspace/didChangeWorkspaceFolders': Documents.change_folders
	'textDocument/didOpen':                Documents.open
	'textDocument/didChange':              Documents.change
	'textDocument/didSave':                Documents.save
	'textDocument/didClose':               Documents.close
}

enum DocumentTarget {
	editor
	disk
}

const stale_target = Fault{.content_modified, 'document target has changed'}
const lost_document = Fault{
	kind:    .content_modified
	message: 'document needs full synchronization'
}

enum InputKind {
	unrelated
	source
	structure
}

fn InputKind.of(path Path) InputKind {
	if path.ends_with('.v') { return .source }
	if path.name() in project.workspace_metadata { return .structure }
	return .unrelated
}

struct FolderChange {
	before project.Roots
	after  project.Roots
}

fn (change &FolderChange) includes(uri string) bool {
	if !uri.starts_with('file:') { return true }
	path := Path.from_uri(uri) or { return false }
	dir := path.dir()
	return change.before.includes(dir) && change.after.includes(dir)
}

struct Documents {
	workspace_source WorkspaceSource
mut:
	store       &vfs.Store
	encoding    Encoding = .utf16
	lost        map[FileId]i32
	files       &Files
	projects    &Projects
	tokens      TokenCache
	structure   StructureReports
	indent      IndentCursor
	symbols     SymbolCatalog
	imports     ImportCatalog
	indexing    IndexReporter
	search      SearchIndex
	folders     WorkspaceRoots
	directories ?&project.DirectoryCache
	publisher   ?&DiagnosticPublisher
	graph       ?&WorkspaceCache
	consumers   ?&WorkspaceCache
}

fn Documents.new(store &vfs.Store, source WorkspaceSource) Documents {
	files := Files.new(store)
	return Documents{
		store:            store
		files:            files
		projects:         Projects.new(files)
		workspace_source: source
	}
}

fn (d &Documents) uri(requested string) !string {
	if id := d.store.id(requested) { return d.store.uri(id) }
	return d.canonical(requested)
}

fn (d &Documents) canonical(requested string) !string {
	return Path.canonical(requested, d.workspace_source) or {
		return Fault{.invalid_params, err.msg()}
	}
}

fn (mut d Documents) file(requested string) !FileId {
	if id := d.store.find(requested, .loaded) { return id }
	uri := d.uri(requested)!
	if id := d.store.find(uri, .loaded) { return id }
	return d.load_disk(uri) or { return Fault{.invalid_params, err.msg()} }
}

fn (mut d Documents) view(requested string) !View {
	return d.project_view(d.file(requested)!)
}

fn (d &Documents) project_view(id FileId) !View {
	d.synchronized(id)!
	return d.store.view(id) or {
		return Fault{.content_modified, err.msg()}
	}
}

fn (mut d Documents) project(view View) !&Project {
	return WorkspaceRead.local(mut d).focus(view)
}

fn (mut d Documents) load_disk(uri string) !FileId {
	d.symbols.remove(uri)
	content := d.workspace_source.read(uri)!
	return d.store.set_disk(uri, content)
}

fn (d &Documents) validate(anchor FileAnchor) ! {
	if !d.store.current_at(anchor.file, anchor.revision) {
		return Fault{.content_modified, 'document has changed'}
	}
	d.synchronized(anchor.file)!
}

fn (d &Documents) snapshot(anchor FileAnchor) !View {
	d.validate(anchor)!
	return d.store.view(anchor.file) or {
		return Fault{.content_modified, err.msg()}
	}
}

fn (mut d Documents) target(view View, backing DocumentTarget) !DocumentVersion {
	uri := d.store.document_uri(view.id)!
	source := d.workspace_source
	canonical := Path.canonical(uri, source) or { return stale_target }
	if canonical != view.uri { return stale_target }
	document := DocumentVersion{uri, view.version}
	if backing == .editor && view.version != none { return document }
	content := source.read(canonical) or { return stale_target }
	if content == view.text.content { return document }
	if view.version == none {
		d.symbols.remove(canonical)
		d.store.set_disk(canonical, content)!
	}
	return Fault{.content_modified, 'document differs from the saved file'}
}

fn (d &Documents) synchronized(id FileId) ! {
	if id in d.lost { return lost_document }
}

fn (mut d Documents) synchronize(note rpc.Notification) ! {
	handler := sync_handlers[note.method] or { return }
	payload := note.params or { return error('missing synchronization data') }
	return handler(mut d, payload)
}

fn (mut d Documents) open(payload Payload) ! {
	params := payload.decode[lsp.DidOpenParams]()!
	document := params.text_document
	version := document.version()!
	uri := d.uri(document.uri)!
	origin := UriAlias{uri, document.uri}
	id := d.store.open(origin, version, document.text)!
	d.tokens.remove(id)
	d.lost.delete(id)
}

fn (d &Documents) open_target(requested string, resolved ?string) !FileId {
	uri := resolved or { d.canonical(requested)! }
	mut target := d.store.find(requested, .open)
	if target == none && uri != requested {
		target = d.store.find(uri, .open)
	}
	id := target or {
		return Fault{.invalid_params, 'document is not open'}
	}
	if d.store.uri(id)! != uri { return stale_target }
	return id
}

fn (d &Documents) disk_input(uri string) !(Path, InputKind) {
	path := Path.from_uri(uri)!
	target := d.workspace_source.resolve_path(path)!
	kind := InputKind.of(target)
	if path == target || kind == .structure { return target, kind }
	alias := InputKind.of(path)
	if alias == .structure || kind == .unrelated { return target, alias }
	return target, kind
}

fn (mut d Documents) save(payload Payload) ! {
	params := payload.decode[lsp.DidSaveParams]()!
	requested := params.text_document.uri
	if !Path.has_scheme(requested) { return }
	target, kind := d.disk_input(requested)!
	uri := target.uri()!
	id := d.open_target(requested, uri)!
	content := if text := params.text {
		text.decode_string()!
	} else {
		d.workspace_source.read(uri)!
	}
	first := d.store.disk(id) == none
	before := d.store.changes(0).revision
	d.store.set_disk(uri, content)!
	if d.store.changes(0).revision == before { return }
	if kind == .structure || (first && kind == .source) {
		d.invalidate_structure()
	}
}

fn (mut d Documents) suspend(id FileId) {
	d.indent = IndentCursor{}
	d.structure = StructureReports{}
	d.search.invalidate()
	d.tokens.remove(id)
	if mut publisher := d.publisher { publisher.withdraw(id) }
}

fn (mut d Documents) close(payload Payload) ! {
	params := payload.decode[lsp.DocumentParams]()!
	uri := d.uri(params.text_document.uri)!
	d.close_file(uri)!
}

fn (mut d Documents) close_file(uri string) ! {
	id := d.store.close(uri)!
	d.lost.delete(id)
	d.suspend(id)
	if uri.starts_with('file:') {
		d.load_disk(uri) or { d.store.remove_disk(uri) }
	}
	if d.store.open_count() > 0 {
		d.projects.retain_open()
		return
	}
	if mut cached := d.graph {
		if !cached.validate(mut d) or { false } { d.graph = none }
	}
	if mut cached := d.consumers {
		if !cached.validate(mut d) or { false } { d.consumers = none }
	}
	d.projects.retain_open()
	d.imports = ImportCatalog{}
	d.store.reset()
	d.search = SearchIndex{}
	version := WorkspaceVersion.of(d)
	if mut cached := d.graph { cached.version = version }
	if mut cached := d.consumers { cached.version = version }
}

fn (mut d Documents) change(payload Payload) ! {
	d.apply_change(payload) or {
		failure := err
		header := payload.decode[lsp.VersionedParams]() or { return failure }
		d.reject_change(header.text_document)
		return failure
	}
}

fn (mut d Documents) apply_change(payload Payload) ! {
	params := payload.decode[lsp.DidChangeParams]()!
	document := params.text_document
	uri := d.uri(document.uri)!
	id := d.store.id(uri) or { return error('unknown document') }
	version := document.version()!
	observed := d.lost[id] or { d.store.version(id)! }
	if version <= observed { return error('document version must increase') }
	edits := params.edits()!
	full := edits.len > 0 && edits[0].range == none
	if !full { d.synchronized(id)! }
	d.store.change(uri, version, edits, d.encoding)!
	d.lost.delete(id)
}

fn (mut d Documents) reject_change(document lsp.VersionedDocument) {
	uri := d.uri(document.uri) or { return }
	id := d.store.id(uri) or { return }
	committed := d.store.version(id) or { return }
	observed := d.lost[id] or { committed }
	mut last := observed
	if version := document.version() {
		if version <= observed { return }
		last = version
	}
	if id !in d.lost {
		d.files.release(id)
		d.suspend(id)
	}
	d.lost[id] = last
}

fn (d &Documents) publications(at WorkspaceVersion) ?&DiagnosticPublisher {
	p := d.publisher?
	if p.checked == ?WorkspaceVersion(at) { return none }
	if d.store.open_count() == 0 && p.withdrawn.len == 0 { return none }
	return p
}

fn (mut d Documents) trim() {
	removed := d.projects.trim()
	d.search.trim(d.files.cache_limit())
	for uri in removed { d.store.remove_disk(uri) }
}

fn (mut d Documents) change_folders(payload Payload) ! {
	params := payload.decode[lsp.DidChangeWorkspaceFoldersParams]()!
	added := params.event.added.map(it.uri)
	removed := params.event.removed.map(it.uri)
	delta := project.Folders{added, removed}
	next := d.folders.update(d.workspace_source, delta)!
	change := FolderChange{d.folders.paths, next.paths}
	d.folders = next
	if change.before != change.after { d.invalidate_paths(change) }
}

fn (mut d Documents) invalidate_paths(scope UriFilter) {
	d.store.retain_disk(scope)
	d.symbols.retain(scope)
	d.projects.retain_open()
	d.imports.exports.retain(scope)
	d.graph = none
	d.invalidate_structure()
}

fn (mut d Documents) invalidate_structure() {
	d.imports.scopes.clear()
	if d.directories != none {
		d.directories = &project.DirectoryCache{ watched: d.folders.paths }
	}
	d.consumers = none
	d.search = SearchIndex{}
	d.projects.structure++
}

fn (mut d Documents) watched_files(payload Payload) ! {
	params := payload.decode[lsp.DidChangeWatchedFilesParams]()!
	d.refresh_workspace(params.changes)!
}

fn (mut d Documents) refresh_workspace(events []FileEvent) ! {
	mut changes := DiskChanges{}
	graph := d.graph or { &empty_workspace }
	mut topology := false
	for i := events.len - 1; i >= 0; i-- {
		event := events[i]
		path, kind := d.disk_input(event.uri)!
		if kind == .unrelated { continue }
		uri := path.uri()!
		if kind == .structure || event.kind != .changed { topology = true }
		if uri in changes { continue }
		changes[uri] = none
		if event.kind == .deleted { continue }
		loaded := d.store.find(uri, .loaded) != none
		if loaded { changes[uri] = d.workspace_source.read(uri)! }
		topology = topology || (!loaded && uri in graph.files)
	}
	d.store.update_disk(changes)!
	if topology { d.invalidate_structure() }
	index := d.consumers or { &empty_workspace }
	indexed := d.imports.revision > 0
	for uri, content in changes {
		d.symbols.remove(uri)
		d.search.headers.delete(uri)
		if indexed && uri.ends_with('.v') { d.imports.dirty[uri] = true }
		if topology || content != none { continue }
		d.search.invalidate()
		if uri in index.files { d.consumers = none }
	}
}

fn Documents.paths[T](mut documents Documents, payload Payload) ! {
	params := payload.decode[T]()!
	mut entries := EntryPaths{ resolver: documents.workspace_source }
	uris := $if T is lsp.RenameFilesParams {
		moves := params.paths()!
		entries.renamed(moves)!
	} $else {
		params.files.map(entries.resolve_uri(it.uri)!)
	}
	if uris.len > 0 { documents.invalidate_paths(ChangedUris.from(uris)) }
}
