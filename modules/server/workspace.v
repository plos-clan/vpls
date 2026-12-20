module server

import modules.analysis { Project }
import modules.lexer { Identifier }
import modules.lsp { FileAnchor }
import modules.rpc { Fault }
import modules.project {
	CapturedSources,
	ImportHeaders,
	WorkspaceInputs,
	WorkspaceScope,
	Membership,
	Reachability,
	BuildConfig,
	Builds,
	ModuleInputs,
	WorkspaceGraph,
}
import modules.vfs { DiskChanges, View }

struct WorkspaceVersion {
	structure u64
	revision  u64
}

fn WorkspaceVersion.of(documents &Documents) WorkspaceVersion {
	revision := documents.store.visible_revision()
	return WorkspaceVersion{documents.projects.structure, revision}
}

fn (before WorkspaceVersion) refresh(documents &Documents) ?RefreshScope {
	if before == WorkspaceVersion.of(documents) { return none }
	count := documents.store.open_count()
	if count == 0 { return .workspace }
	if before.structure != documents.projects.structure { return .document }
	for id in documents.store.changes(before.revision) {
		if count > 1 || !documents.store.is_open(id) { return .document }
	}
	return .workspace
}

struct WorkspaceCache {
	WorkspaceGraph
	scope WorkspaceScope
mut:
	version WorkspaceVersion
	warmed  bool
}

fn (g &WorkspaceCache) changes_sources(uri string, opened bool) bool {
	if !g.admits(uri, g.scope) { return false }
	return g.scope == .dependencies || !opened || !g.local.includes(uri)
}

fn (mut graph WorkspaceCache) validate(mut documents Documents) !bool {
	current := WorkspaceVersion.of(documents)
	if graph.version == current { return true }
	if graph.version.structure != current.structure { return false }
	revision := graph.version.revision
	store := documents.store
	changes := store.changes(revision)
	if !changes.complete { return false }
	for id in changes {
		uri := store.uri(id)!
		opened := store.open_state_changed_since(id, revision)
		if opened && documents.folders.paths.len == 0 { return false }
		new_file := opened && uri !in graph.files
		visible := store.is_open(id)
		if new_file && graph.changes_sources(uri, visible) { return false }
		previous := graph.files[uri] or { continue }
		if opened && store.find(uri, .loaded) == none { return false }
		view := store.view(id) or { continue }
		imports := documents.files.imports(view)!
		if *imports != *previous.imports { return false }
	}
	graph.version = current
	return true
}

const empty_workspace = WorkspaceCache{}
const no_sources = CapturedSources{}

struct WorkspaceRead {
	documents &Documents @[required]
	graph     &WorkspaceCache = &empty_workspace
	files     CapturedSources = no_sources
}

fn WorkspaceRead.open(mut documents Documents,
	scope WorkspaceScope) !WorkspaceRead {
	mut d := &documents
	global := scope == .consumers && d.folders.paths.len > 0
	use_consumers := global || (scope == .symbols && d.consumers != none)
	previous := if use_consumers { d.consumers } else { d.graph }
	mut changed := false
	if mut cached := previous {
		valid := cached.validate(mut d)!
		ready := scope != .symbols || cached.scope != .dependencies
		if valid && ready { return WorkspaceRead{d, cached, no_sources} }
		if use_consumers { d.consumers = none }
		changed = !use_consumers && !valid
	}
	mut files := []string{}
	if d.folders.paths.len == 0 { files = d.store.open_uris() }
	headers := if global { ImportHeaders(&d.symbols) } else { none }
	inputs := WorkspaceInputs{
		directories: d.folders.paths
		index:       d.directories
		files:       files
		scope:       scope
		sources:     d.files.inputs(headers)
	}
	input := d.workspace_source.discover(inputs)!
	graph := input.graph()
	d.files.poll(0)!
	if changed { d.projects.structure++ }
	cache := &WorkspaceCache{
		WorkspaceGraph: graph
		scope:          scope
		version:        WorkspaceVersion.of(d)
	}
	if !global { d.graph = cache }
	if scope != .dependencies { d.symbols.retain(graph.local) }
	covered := scope == .symbols && graph.local.all(it in graph.files)
	if global || covered { d.consumers = cache }
	return WorkspaceRead{d, cache, input.files}
}

fn WorkspaceRead.local(mut documents Documents) WorkspaceRead {
	mut d := &documents
	local := WorkspaceRead{ documents: d }
	if d.folders.paths.len == 0 && d.graph == none { return local }
	return WorkspaceRead.open(mut d, .dependencies) or { local }
}

fn (read &WorkspaceRead) focus(view View) !&Project {
	mut d := read.documents
	read.dependencies(view) or {
		return Fault{.content_modified, err.msg()}
	}
	for id, _ in d.lost {
		if id in d.projects.modules().owners { return lost_document }
	}
	return d.projects.project(view) or {
		return Fault{.content_modified, err.msg()}
	}
}

fn (read &WorkspaceRead) dependencies(view View) ! {
	mut d := read.documents
	d.validate(FileAnchor{view.id, view.revision})!
	if !d.projects.needs_discovery(view.id)! { return }
	membership := read.membership(view.uri)!
	if d.projects.install(membership, view.id) {
		d.tokens = TokenCache{ budget: d.tokens.budget, clock: d.tokens.clock }
	}
}

fn (read &WorkspaceRead) membership(uri string,
	config ?BuildConfig) !Membership {
	mut d := read.documents
	if owner := read.graph.module_for(uri, config) {
		modules := owner.select(Reachability.dependencies)!
		inputs := read.load([modules])!
		return read.graph.SourceSelection.membership(inputs)
	}
	loaded := read.discover(uri, config)!
	membership := Membership.load(mut d.store, loaded)!
	d.files.seed(loaded.files)
	return membership
}

fn (read &WorkspaceRead) import_uri(uri string, path string) !string {
	missing := Fault{.request_failed, 'import target is unavailable'}
	owner := read.graph.module_for(uri) or {
		graph := read.discover(uri)!.graph()
		graph.module_for(uri) or { return missing }
	}
	return owner.import_uri(path) or { return missing }
}

fn (read &WorkspaceRead) discover(uri string,
	config ?BuildConfig) !project.Workspace {
	d := read.documents
	input := WorkspaceInputs{
		files:   [uri]
		sources: d.files.inputs(none)
		config:  config
	}
	return d.workspace_source.discover(input)
}

fn (read &WorkspaceRead) contains_name(uri string, name string) !bool {
	mut d := read.documents
	d.files.poll(0)!
	known := d.store.find(uri, .loaded)
	content := if id := known {
		d.project_view(id)!.text.content
	} else {
		d.workspace_source.read(uri)!
	}
	if Identifier.find(content, name, 0) == none { return false }
	if known == none { d.store.set_disk(uri, content)! }
	return true
}

fn (read &WorkspaceRead) load(sets Builds) ![]ModuleInputs {
	mut d := read.documents
	d.files.poll(0)!
	if sets.len == 0 { return [] }
	if read.files.len == 0 && d.lost.len == 0 {
		if ready := sets.inputs(d.store) { return ready }
	}
	mut disk := DiskChanges{}
	for modules in sets {
		for group in modules { read.stage(group.files, mut disk)! }
	}
	d.files.poll(0)!
	if disk.len > 0 { d.store.update_disk(disk)! }
	if read.files.len > 0 { d.files.seed(read.files) }
	return sets.inputs(d.store)
}

fn (read &WorkspaceRead) stage(uris []string, mut disk DiskChanges) ! {
	mut d := read.documents
	for uri in uris {
		d.files.poll(0)!
		if uri in disk { continue }
		id := d.store.find(uri, .loaded)
		if id != none { d.synchronized(id)! }
		if id != none && read.files.len == 0 { continue }
		file := read.files[uri] or { project.CapturedFile{} }
		if id != none && file.disk == none { continue }
		disk[uri] = file.disk or { d.workspace_source.read(uri)! }
	}
}
