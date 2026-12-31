module project

import modules.ast { ImportSummary }
import modules.sequence { sort_unique }
import modules.vfs { Path, PathResolver, DiskChanges, FileId, Store }

pub type Roots = []vfs.Path

pub fn (roots Roots) includes(path Path) bool {
	for root in roots {
		if root.encloses(path) { return true }
	}
	return false
}

pub struct WorkspaceRoots {
	origins map[string]Path
pub:
	paths Roots
}

pub fn WorkspaceRoots.new(origins map[string]Path) WorkspaceRoots {
	mut paths := origins.values()
	sort_unique(mut paths)
	return WorkspaceRoots{origins, paths}
}

pub fn (r WorkspaceRoots) update(fs PathResolver,
	f Folders) !WorkspaceRoots {
	mut origins := r.origins.clone()
	for uri in f.removed { origins.delete(uri) }
	for uri in f.added {
		origins[uri] = fs.resolve_path(Path.from_uri(uri)!)!
	}
	return WorkspaceRoots.new(origins)
}

pub struct Folders {
pub:
	added   []string
	removed []string
}

pub struct Workspace {
pub:
	groups    Builds @[required]
	files     CapturedSources
	selection SourceSelection
	local     []string
	catalog   ?&WorkspaceCatalog
}

pub fn (input &Workspace) graph() WorkspaceGraph {
	mut files := WorkspaceFiles{ cap: input.files.len }
	for uri, file in input.files {
		files[uri] = WorkspaceFile{ imports: file.imports }
	}
	mut owners := ModuleOwners{}
	for context, modules in input.groups {
		owners.index(modules, context, mut files)
	}
	for _, slots in owners {
		first := slots[0]
		group := input.groups[first.context][first.index]
		files.bind(group.files, slots)
	}
	mut local := input.local.clone()
	sort_unique(mut local)
	return WorkspaceGraph{
		SourceSelection: input.selection
		contexts:        input.groups
		files:           files
		catalog:         input.catalog
		owners:          owners
		local:           local
	}
}

pub fn (w &Workspace) rename_contexts(query RenameQuery) !RenameContexts {
	mut inputs := RenameInputs{ RenameQuery: query }
	for group in w.groups { inputs.include(group, '')! }
	return inputs.finish(w.files)
}

type WorkspaceFiles = map[string]WorkspaceFile

fn (mut files WorkspaceFiles) bind(uris []string, slots []ModuleSlot) {
	for uri in uris {
		file := files[uri] or { WorkspaceFile{} }
		files[uri] = WorkspaceFile{file.imports, file.join(slots)}
	}
}

type ModuleOwners = map[string][]ModuleSlot

fn (mut owners ModuleOwners) index(modules ModuleSet, context int,
	mut files WorkspaceFiles) {
	for index, group in modules {
		slot := ModuleSlot{context, index}
		path := group.path
		if path is string { files.bind(group.files, [slot]) }
		if path is &ResolvedModule { owners[path.base] << slot }
	}
}

pub type ModuleInputs = []Module[vfs.FileId]

pub fn (inputs ModuleInputs) import_path(id FileId) ?string {
	for group in inputs {
		if id in group.files { return group.qualifier(inputs) }
	}
	return none
}

pub fn (inputs ModuleInputs) retain(mut files map[FileId]bool) {
	for group in inputs {
		for id in group.files { files[id] = true }
	}
}

@[noinit]
pub struct ModuleScope {
pub:
	root    FileId
	context int
	path    string
}

type SourceOwners = map[vfs.FileId]ModuleScope

fn (mut owners SourceOwners) claim(group Module[FileId], context int) {
	root := group.files[0] or { return }
	scope := ModuleScope{root, context, group.path.identity()}
	for id in group.files {
		if id !in owners { owners[id] = scope }
	}
}

struct MemberDir {
	DirectoryListing
	owner string
	local bool
}

pub struct SourceSelection {
	directories map[Path]MemberDir
	roots       Roots
pub:
	config ?BuildConfig
	focus  string
}

pub fn (s &SourceSelection) admits(uri string, use WorkspaceScope) bool {
	local := use == .dependencies
	config := s.config or { return !local }
	path := Path.from_uri(uri) or { return !local }
	if local && path.dir() !in s.directories { return false }
	return config.accepts(path.name())
}

pub fn (s SourceSelection) membership(groups []ModuleInputs) Membership {
	mut owners := SourceOwners{}
	for context, modules in groups {
		for group in modules { owners.claim(group, context) }
	}
	return Membership{s, groups, owners}
}

pub const empty_membership = Membership{ groups: [], owners: {} }

@[noinit]
pub struct Membership {
	SourceSelection
pub:
	groups []ModuleInputs @[required]
	owners SourceOwners   @[required]
}

pub fn (m &Membership) same_module(first FileId, second FileId) bool {
	if first == second { return true }
	left := m.owners[first] or { return false }
	right := m.owners[second] or { return false }
	return left.root == right.root
}

pub fn Membership.load(mut store Store, input &Workspace) !Membership {
	mut disk := DiskChanges{}
	for uri, file in input.files {
		content := file.disk or { continue }
		known := store.disk(store.id(uri))
		if known != none && known.content == content { continue }
		disk[uri] = content
	}
	for modules in input.groups { modules.require_sources(store, disk)! }
	store.update_disk(disk)!
	return input.selection.membership(input.groups.inputs(store)!)
}

pub struct TestFile {
	owner string
pub:
	uri string
}

fn (t TestFile) importer(g &WorkspaceGraph, header &ImportSummary) string {
	slots := g.owners[t.owner] or { return t.uri }
	slot := slots[0]
	group := g.contexts[slot.context][slot.index]
	first := group.files[0] or { return t.uri }
	source := g.files[first] or { return t.uri }
	same := ModuleSources.same_package(source.imports, header)
	if same { return t.owner }
	return t.uri
}

pub type TestLists = map[string][]TestFile

pub struct TestScope {
	directories map[Path]MemberDir
	local       string
	graph       &WorkspaceGraph
mut:
	modules map[string]bool
	lookup  ?&Capture
pub:
	config ?BuildConfig
}

pub fn (mut s TestScope) matches(test TestFile, header &ImportSummary,
	input SourceInputs) bool {
	if s.local == test.owner || test.owner in s.modules { return true }
	if s.config != s.graph.config { return true }
	if header.paths.len == 0 { return false }
	return s.reaches(test, header, input) or { true }
}

fn (mut s TestScope) reaches(test TestFile, header &ImportSummary,
	input SourceInputs) !bool {
	catalog := s.graph.catalog or { return true }
	mut lookup := s.lookup or {
		request := WorkspaceInputs{ sources: input, config: s.config }
		probe := Capture.open(catalog.source, request, .partial)!
		s.lookup = probe
		probe
	}
	dir := Path.from_uri(test.uri)!.dir()
	site := lookup.site(dir)!
	if site.layout.base != test.owner { return true }
	importer := test.importer(s.graph, header)
	mut loader := site.loader
	for edge in header.paths {
		target := loader.resolve(importer, edge.path)!
		if target.base in s.modules { return true }
		if target.base !in s.graph.owners { return true }
	}
	return false
}

pub fn (s &TestScope) files(store &Store, mut out TestLists) ![]TestFile {
	config := s.config or { return [] }
	key := s.local
	if known := out[key] { return known }
	opened := store.open_uris()
	mut overlays := map[Path][]string{}
	for uri in opened {
		if !config.test_file(uri) { continue }
		path := Path.from_uri(uri) or { continue }
		overlays[path.dir()] << uri
	}
	mut found := map[string]string{}
	for path, dir in s.directories {
		included := if key == '' { dir.local } else { key == dir.owner }
		if !included { continue }
		tests := dir.tests(config, .partial)!
		for test in tests { found[test.uri] = dir.owner }
		for uri in overlays[path] { found[uri] = dir.owner }
	}
	mut files := []TestFile{cap: found.len}
	for uri, owner in found { files << TestFile{owner, uri} }
	files.sort(a.uri < b.uri)
	out[key] = files
	return files
}
