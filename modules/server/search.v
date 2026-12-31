module server

import modules.analysis {
	ImplementationQuery,
	Project,
	ReferencePlan,
	Source,
}
import modules.ast { ReferenceName }
import modules.hir { ItemId, Occurrences }
import modules.project { BuildConfig, Reachability, TestLists }
import modules.resolve {
	DispatchMap,
	FileDispatch,
	Implementations,
	ProviderQuery,
}
import modules.vfs { FileId }
import modules.storage

type SearchEntry = storage.CacheEntry[FileSearch]

struct FileSearch {
	id FileId
mut:
	inputs    map[FileId]SearchScope
	tests     ?TestSet
	uses      map[int]Occurrences
	bindings  ?&FileDispatch
	providers map[int]Implementations
}

fn (f &FileSearch) cache_cost() uint {
	unit := sizeof(FileId) + sizeof(SearchScope)
	mut bytes := sizeof(SearchEntry) + uint(f.inputs.len) * unit
	if tests := f.tests { bytes += uint(tests.cap) * sizeof(&TestBuild) }
	for _, found in f.uses {
		bytes += uint(found.items.cap) * sizeof(hir.Occurrence)
	}
	for _, providers in f.providers { bytes += providers.cache_cost() }
	if bindings := f.bindings { bytes += bindings.cache_cost() }
	return bytes
}

fn (mut f FileSearch) invalidate(scope SearchScope, same bool) {
	if !same { f.providers.clear() }
	if scope == .hierarchy { return }
	f.uses.clear()
	f.bindings = none
}

struct SearchIndex {
mut:
	directories TestLists
	headers     map[string]&TestHeader
	builds      map[string]&TestBuild
	files       map[FileId]&SearchEntry
	cache       &storage.Cache[FileSearch] = &storage.Cache[FileSearch]{}
	test_bytes  ?uint
	watched     map[FileId]Source
	config      ?BuildConfig
	version     WorkspaceVersion
}

fn (mut index SearchIndex) file(id FileId) &SearchEntry {
	if mut cached := index.files[id] {
		cached.touch()
		return cached
	}
	entry := index.cache.insert(FileSearch{ id: id }, .evictable)
	index.files[id] = entry
	return entry
}

fn (mut index SearchIndex) trim(limit uint) {
	used := index.test_bytes or {
		cost := index.test_cost()
		index.test_bytes = cost
		cost
	}
	if used > limit {
		index = SearchIndex{}
		return
	}
	for {
		mut entry := index.cache.excess(limit - used) or { break }
		index.files.delete(entry.value.id)
		entry.remove()
	}
}

fn (index &SearchIndex) test_cost() uint {
	mut bytes := uint(index.watched.len) * sizeof(Source)
	for _, tests in index.directories {
		bytes += uint(tests.cap) * sizeof(project.TestFile)
	}
	for _, header in index.headers { bytes += header.cache_cost() }
	mut modules := map[&project.ResolvedModule]bool{}
	for _, test in index.builds { bytes += test.cache_cost(mut modules) }
	return bytes
}

fn (mut index SearchIndex) refresh(d &Documents) {
	config := d.projects.modules().config
	version := WorkspaceVersion.of(d)
	if index.version == version && index.config == config { return }
	if index.config != config || !index.reusable(d) { index.invalidate() }
	index.version = version
	index.config = config
}

fn (mut index SearchIndex) reusable(d &Documents) bool {
	if index.version.structure != d.projects.structure { return false }
	since := index.version.revision
	changes := d.store.changes(since)
	if !changes.complete { return false }
	mut evicted := map[FileId]bool{}
	graph := d.consumers or { d.graph or { &empty_workspace } }
	for id in changes {
		if d.store.open_state_changed_since(id, since) { return false }
		open := d.store.is_open(id)
		if open && !index.revise(id, d) { return false }
		if open { continue }
		if d.store.disk(id) != none { return false }
		uri := d.store.uri(id) or { return false }
		if uri in graph.files { return false }
		evicted[id] = true
	}
	if evicted.len > 0 { index.release(mut evicted) }
	return true
}

fn (mut index SearchIndex) release(mut ids map[FileId]bool) {
	for uri, test in index.builds {
		if !test.inputs.any(it.files.any(it in ids)) { continue }
		ids[test.file] = true
		index.builds.delete(uri)
	}
	changed := ids.keys()
	for file, mut entry in index.files {
		affected := changed.any(it in entry.value.inputs)
		if !affected && file !in ids { continue }
		entry.remove()
		index.files.delete(file)
	}
	index.test_bytes = none
}

fn (mut index SearchIndex) revise(id FileId, d &Documents) bool {
	view := d.store.view(id) or { return false }
	before := index.watched[id] or {
		graph := d.consumers or { return false }
		return view.version != none && view.uri in graph.files
	}
	mut files := d.files
	after := files.source(view) or { return false }
	same := before.index().same_declarations(after.index())
	if !same {
		stable := files.imports_unchanged(before, view) or { return false }
		if !stable { return false }
	}
	index.watched[id] = after
	edits := if same { after.changed_bodies(before) } else { none }
	if edits != none && edits.len == 0 { return true }
	for _, mut test in index.builds { test.revise(id, edits) }
	index.test_bytes = none
	for _, mut entry in index.files {
		mut file := &entry.value
		scope := file.inputs[id] or { continue }
		file.invalidate(scope, same)
		entry.changed()
	}
	return true
}

fn (mut index SearchIndex) invalidate() {
	index = SearchIndex{ headers: index.headers.move() }
}

enum SearchScope {
	uses
	dispatch
	hierarchy
}

struct DeclarationSearch {
	WorkspaceDeclaration
	read  WorkspaceRead
	cache &SearchEntry
	local bool
	extra ?&Project
}

fn (q &DeclarationSearch) qualifier(source Source) string {
	view := source.view
	if name := q.read.graph.import_path(view.uri) { return name }
	base := source.index().surface.module_name
	tests := q.cache.value.tests or { return base }
	for test in tests {
		if path := test.inputs.import_path(view.id) { return path }
	}
	return base
}

fn (q &DeclarationSearch) occurrences(file ?FileId) !Occurrences {
	mut entry := q.cache
	mut cache := &entry.value
	at := q.selection.start
	shared := cache.uses[at] or {
		found := q.references(file)!
		if file == none { cache.uses[at] = found }
		entry.changed()
		found
	}
	hits := shared.in_file(file)
	mut extra := q.extra or { return hits }
	mut items := hits.items.clone()
	items << extra.declaration_references(q.symbol, file).items
	return Occurrences.sorted(mut items)
}

fn (q &DeclarationSearch) references(file ?FileId) !Occurrences {
	projects, mut tests := q.builds(.uses)!
	id := q.symbol
	mut items := []hir.Occurrence{}
	single := projects.len == 1 && tests.len == 0
	member := q.item.is_member()
	name := ReferenceName(q.name())
	mut query := ReferencePlan.new(q.Declaration, name)
	for project in projects {
		found := project.declaration_references(id, file, query)
		q.at.documents.files.poll(0)!
		if single { return found.Occurrences }
		items << found.items
	}
	for mut test in tests {
		direct := file == none || file == ?FileId(test.file)
		if !direct && !member { continue }
		test.bind(q.at, mut query, direct)!
		index := test.index
		if member && index != none { index.usages(id, mut items) }
		if !direct { continue }
		uses := test.uses or { continue }
		uses.collect(id, mut items)
	}
	q.at.documents.files.poll(0)!
	return Occurrences.sorted(mut items)
}

fn (q &DeclarationSearch) bindings() !&FileDispatch {
	mut entry := q.cache
	mut cache := &entry.value
	if known := cache.bindings { return known }
	projects, mut tests := q.builds(.dispatch)!
	mut query := ReferencePlan.new(q.Declaration)
	mut maps := []&DispatchMap{cap: projects.len + tests.len}
	for p in projects { maps << query.dispatch(p)! }
	for mut test in tests {
		test.bind(q.at, mut query, false)!
		maps << test.index or { continue }
	}
	q.at.documents.files.poll(0)!
	file := FileDispatch.from(q.symbol.owner, maps)
	cache.bindings = file
	entry.changed()
	return file
}

fn (q &DeclarationSearch) providers(query ImplementationQuery) ![]ItemId {
	mut entry := q.cache
	mut cache := &entry.value
	root := query.owner
	impls := cache.providers[root.ordinal] or {
		declared := q.implementations(root)!
		cache.providers[root.ordinal] = declared
		entry.changed()
		declared
	}
	active := if impls.generic { q.bindings()! } else { none }
	shared := impls.targets(q.symbol.owner, active)
	extra := q.extra or { return shared }
	mut ids := shared.clone()
	ids << extra.implementations(query)!
	return ids
}

fn (q &DeclarationSearch) implementations(owner ItemId) !Implementations {
	projects, tests := q.builds(.hierarchy)!
	mut query := ProviderQuery{ owner: owner }
	for p in projects { p.providers(mut query)! }
	for test in tests {
		snapshot := test.snapshot(q.at)!
		snapshot.providers(mut query, test.file)!
	}
	return query.finish()
}

fn (q &DeclarationSearch) tests(kind SearchScope) !TestSet {
	mut cache := &q.cache.value
	if !q.local && cache.tests != none { return cache.tests }
	mut d := q.read.documents
	d.search.test_bytes = none
	graph := q.read.graph
	modules := d.projects.modules()
	scope := graph.test_scope(modules, q.source.view, q.local)!
	files := scope.files(d.store, mut d.search.directories)!
	if files.len == 0 {
		if !q.local { cache.tests = TestSet{} }
		return []
	}
	direct := kind == .uses && !q.item.is_member()
	name := if direct { ReferenceName(q.name()) } else { none }
	mut search := TestSearch{scope, q, d.files.inputs(none), name}
	builds := search.select(files)!
	if !q.local && !direct { cache.tests = builds }
	return builds
}

fn (q &DeclarationSearch) builds(use SearchScope) !([]&Project, TestSet) {
	via := if use == .hierarchy { none } else { Reachability.consumers }
	projects := if q.local {
		[q.at.project]
	} else {
		q.at.contexts(q.read, q.source.view.uri, via)!
	}
	for p in projects {
		p.declared(q.symbol) or { return error('stale declaration') }
	}
	mut d := q.read.documents
	tests := q.tests(use)!
	for test in tests { q.watch(test.file, use)! }
	for id in d.store.open_files() {
		active := projects.any(it.source(id) != none)
		if !active && !tests.any(it.contains(id)) { continue }
		q.watch(id, use)!
	}
	d.search.version = WorkspaceVersion.of(d)
	return projects, tests
}

fn (q &DeclarationSearch) watch(id FileId, scope SearchScope) ! {
	mut d := q.read.documents
	if d.store.is_open(id) && id !in d.search.watched {
		view := d.store.view(id)!
		d.search.watched[id] = d.files.source(view)!
		d.search.test_bytes = none
	}
	mut cache := &q.cache.value
	if scope == .hierarchy && id in cache.inputs { return }
	cache.inputs[id] = scope
}
