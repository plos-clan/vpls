module server

import modules.ast { ImportSummary, ReferenceName, NameIndex }
import modules.project {
	Membership,
	ModuleInputs,
	ResolvedModule,
	SourceInputs,
	TestScope,
	TestFile,
	WorkspaceInputs,
}
import modules.analysis { Project, ReferencePlan }
import modules.resolve { DispatchMap, ReferenceIndex }
import modules.vfs { FileId }

type TestSet = []&TestBuild

struct TestBuild {
	file   FileId
	inputs ModuleInputs
mut:
	index ?&DispatchMap
	uses  ?ReferenceIndex
}

fn (t &TestBuild) cache_cost(mut seen map[&ResolvedModule]bool) uint {
	mut bytes := sizeof(TestBuild)
	bytes += uint(t.inputs.cap) * sizeof(project.Module[FileId])
	for group in t.inputs {
		path := group.path
		if path is &ResolvedModule && path in seen { continue }
		if path is &ResolvedModule { seen[path] = true }
		bytes += uint(group.files.cap) * sizeof(FileId)
	}
	if index := t.index { bytes += index.cache_cost() }
	if uses := t.uses { bytes += uses.cache_cost() }
	return bytes
}

fn (t &TestBuild) contains(id FileId) bool {
	return t.inputs.any(id in it.files)
}

fn (mut t TestBuild) revise(id FileId, edits ?map[int]bool) {
	if edits == none && !t.contains(id) { return }
	if edits == none || t.file == id {
		t.index = none
		t.uses = none
		return
	}
	bound := t.index or { return }
	if bound.affected(id, edits) { t.index = none }
}

fn (t &TestBuild) validate(d &Documents) ! {
	for id, _ in d.lost {
		if t.contains(id) { return lost_document }
	}
}

fn (t &TestBuild) snapshot(at ProjectPosition) !&Project {
	mut files := at.documents.files
	files.poll(0)!
	return files.snapshot(t.inputs, at.project)
}

fn (mut t TestBuild) bind(at ProjectPosition, mut q ReferencePlan,
	direct bool) ! {
	mut files := at.documents.files
	expand := q.expands(t.inputs, t.index, mut files)!
	mut collect := direct && t.uses == none
	if collect {
		view := at.documents.project_view(t.file)!
		collect = q.first(view) != none
	}
	if !collect && !expand { return }
	model := t.snapshot(at)!
	mut d := at.documents
	d.search.test_bytes = none
	if expand { t.index = q.dispatch(model, t.file)! }
	if collect { t.uses = model.external_uses(t.file)! }
}

struct TestHeader {
	imports &ImportSummary
mut:
	words ?NameIndex
}

fn (h &TestHeader) cache_cost() uint {
	mut bytes := sizeof(TestHeader) + sizeof(ImportSummary)
	bytes += uint(h.imports.paths.cap) * sizeof(ast.BuildImport)
	if words := h.words { bytes += uint(words.cap) * sizeof(int) }
	return bytes
}

struct TestSearch {
	TestScope
	target &DeclarationSearch
	input  SourceInputs
	name   ?ReferenceName
}

fn (q &TestSearch) load(uris []string) ! {
	mut d := q.target.read.documents
	input := WorkspaceInputs{
		files:   uris
		scope:   .tests
		config:  q.config
		sources: q.input
	}
	workspace := d.workspace_source.discover(input)!
	mut files := d.files
	mut store := d.store
	modules := Membership.load(mut store, workspace)!
	files.seed(workspace.files)
	for uri in uris {
		id := store.id(uri) or { continue }
		owner := modules.owners[id] or { continue }
		inputs := modules.groups[owner.context]
		d.search.builds[uri] = &TestBuild{ file: id, inputs: inputs }
	}
}

fn (mut q TestSearch) candidate(test TestFile) !bool {
	mut d := q.target.read.documents
	uri := test.uri
	if id := d.store.find(uri, .loaded) {
		view := d.store.view(id)!
		imports := d.files.imports(view)!
		if !q.matches(test, imports, q.input) { return false }
		name := q.name or { return true }
		if id in d.lost { return true }
		if name.find(view.text.content, 0) != none { return true }
		if view.version != none { q.target.watch(id, .uses)! }
		return false
	}
	if prior := d.search.headers[uri] {
		words := prior.words
		if words != none && !words.includes(q.name) { return false }
		if !q.matches(test, prior.imports, q.input) { return false }
	}
	text := d.workspace_source.read(uri) or { return false }
	mut header := d.search.headers[uri] or {
		file := q.input.capture(uri, text, none)!
		fresh := &TestHeader{ imports: file.imports }
		d.search.headers[uri] = fresh
		if !q.matches(test, fresh.imports, q.input) { return false }
		fresh
	}
	name := q.name
	if name != none && name.find(text, 0) == none {
		header.words = NameIndex.read(text, d.files.Control)!
		return false
	}
	d.store.set_disk(uri, text) or { return false }
	d.search.headers.delete(uri)
	return true
}

fn (mut q TestSearch) select(files []TestFile) !TestSet {
	mut d := q.target.read.documents
	owner := q.target.symbol.owner.file
	mut pending := []string{}
	for file in files {
		d.files.poll(0)!
		if file.uri in d.search.builds { continue }
		if q.candidate(file)! { pending << file.uri }
	}
	if pending.len > 0 { q.load(pending)! }
	count := int_min(files.len, d.search.builds.len)
	mut builds := TestSet{ cap: count }
	for file in files {
		test := d.search.builds[file.uri] or { continue }
		if !test.contains(owner) { continue }
		test.validate(d)!
		builds << test
	}
	return builds
}
