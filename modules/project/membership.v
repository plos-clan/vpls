module project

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
	groups    []ModuleSet @[required]
	files     CapturedSources
	selection SourceSelection
	local     []string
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
		if path is &ResolvedModule { owners[path.base] << slot }
		if path is string { files.bind(group.files, [slot]) }
	}
}

pub type ModuleInputs = []Module[vfs.FileId]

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
}

type SourceOwners = map[vfs.FileId]ModuleScope

fn (mut owners SourceOwners) claim(files []FileId, context int) {
	root := files[0] or { return }
	scope := ModuleScope{root, context}
	for id in files {
		if id !in owners { owners[id] = scope }
	}
}

pub struct SourceSelection {
	directories SourceDirectories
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

pub fn (s &SourceSelection) tests(uri string, opened []string) ![]string {
	config := s.config or { return [] }
	path := Path.from_uri(uri) or { return [] }
	if !config.accepts(path.name()) { return [] }
	dir := s.directories[path.dir()] or { return [] }
	mut tests := dir.tests(config)!.map(it.uri)
	for overlay in opened {
		if !config.test_file(overlay) { continue }
		target := Path.from_uri(overlay) or { continue }
		if target.dir() == dir.path { tests << overlay }
	}
	sort_unique(mut tests)
	return tests
}

pub fn (s SourceSelection) membership(groups []ModuleInputs) Membership {
	mut owners := SourceOwners{}
	for context, modules in groups {
		for group in modules { owners.claim(group.files, context) }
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
	return input.selection.membership(Builds(input.groups).inputs(store)!)
}
