module project

import modules.vfs { DiskChanges, Store, FileId, Path, View }
import modules.sequence { SortedStrings }
import modules.ast { ImportSummary }

pub struct Module[T] {
pub:
	path  ModulePath
	files []T
}

fn (group Module[T]) linked(active bool) Module[T] {
	path := group.path as &ResolvedModule
	if active || !path.globals { return group }
	hidden := &ResolvedModule{ ...path, globals: false }
	return Module[T]{hidden, group.files}
}

fn (group Module[T]) qualifier(modules []Module[T]) ?string {
	own := group.path
	if own !is &ResolvedModule { return none }
	if own.import_path != '' { return own.import_path }
	for caller in modules {
		if name := caller.path.import_name(own.base) { return name }
	}
	return none
}

struct ModuleLayout {
	base string
pub:
	subdirs Roots
}

fn (l ModuleLayout) owner(path Path) ModuleLayout {
	if path == l.base || l.subdirs.includes(path) {
		return l
	}
	return ModuleLayout{ base: path }
}

fn (l ModuleLayout) importable_from(caller Path) bool {
	mut dir := Path(l.base)
	for {
		parent := dir.dir()
		if parent == '' { break }
		if parent.encloses(caller) { break }
		if dir.name() == 'internal' { return false }
		dir = parent
	}
	return true
}

pub type ModulePath = &ResolvedModule | string

pub fn (p ModulePath) == (other ModulePath) bool {
	if p is string { return other is string && p == other }
	if other is string { return false }
	first := p as &ResolvedModule
	second := other as &ResolvedModule
	return voidptr(first) == voidptr(second) || *first == *second
}

pub fn (p ModulePath) identity() string {
	return match p {
		string { p }
		&ResolvedModule { p.base }
	}
}

fn (source ModulePath) import_name(directory string) ?string {
	if source !is &ResolvedModule { return none }
	for edge in source.targets {
		if edge.path == directory { return edge.module_path }
	}
	return none
}

@[noinit]
pub struct ResolvedModule {
	ModuleLayout
pub:
	targets     []Directory
	import_path string
	conditions  BuildConditions
	globals     bool
}

fn (p &ResolvedModule) bindings(modules map[string]int) !map[string]int {
	mut bindings := map[string]int{}
	for target in p.targets {
		id := modules[target.path] or {
			return error('unknown import target: ${target.path}')
		}
		bindings[target.module_path] = id
	}
	return bindings
}

type ModuleMask = []bool

fn (mut mask ModuleMask) cover(linked []int, mut builds map[int]ModuleSet) {
	for slot in linked {
		if slot >= mask.len { continue }
		mask[slot] = true
		builds.delete(slot)
	}
}

fn (mut seen ModuleMask) enqueue(slots []int, mut queue []int) {
	for slot in slots {
		if seen[slot] { continue }
		seen[slot] = true
		queue << slot
	}
}

type ModuleEdges = [][]int

fn (edges ModuleEdges) visit(mut queue []int, extra ...int) ModuleMask {
	mut seen := ModuleMask{ len: edges.len }
	for root in queue { seen[root] = true }
	seen.enqueue(extra, mut queue)
	for cursor := 0; cursor < queue.len; cursor++ {
		seen.enqueue(edges[queue[cursor]], mut queue)
	}
	return seen
}

pub struct ModuleImports {
mut:
	imports  ModuleEdges
	callers  ModuleEdges
	symbolic []int
pub:
	bindings []map[string]int
pub mut:
	providers []int
}

pub fn ModuleImports.new(size int) ModuleImports {
	return ModuleImports{
		imports: ModuleEdges{ len: size }
		callers: ModuleEdges{ len: size }
	}
}

pub fn ModuleImports.from[T](modules []Module[T]) !ModuleImports {
	mut graph := ModuleImports.new(modules.len)
	graph.bindings = []map[string]int{cap: modules.len}
	mut paths := map[string]int{}
	paths.reserve(u32(modules.len))
	for slot, group in modules {
		name := group.path.identity()
		if name == '' || name in paths {
			return error('module paths must be nonempty and unique')
		}
		paths[name] = slot
	}
	for slot, group in modules {
		path := group.path
		if path is string {
			graph.symbolic << slot
			graph.bindings << paths
			continue
		}
		resolved := path as &ResolvedModule
		if resolved.globals { graph.providers << slot }
		names := resolved.bindings(paths)!
		graph.bindings << names
		for _, target in names { graph.connect(slot, target) }
	}
	return graph
}

pub fn (mut g ModuleImports) connect(from int, to int) {
	g.imports[from] << to
	g.callers[to] << from
}

pub fn (g &ModuleImports) extend(mut queue []int, scope Reachability) {
	if queue.len == 0 { return }
	edges, seeds, all := if scope == .consumers {
		g.callers, g.symbolic, g.providers
	} else {
		g.imports, g.providers, g.symbolic
	}
	seen := edges.visit(mut queue, ...seeds)
	if all.any(seen[it]) { queue = []int{len: edges.len, init: index} }
}

pub fn (g &ModuleImports) importers(slot int) []int {
	mut modules := [slot]
	g.callers.visit(mut modules, ...g.symbolic)
	return modules
}

pub fn (g &ModuleImports) linked(slot int) []int {
	if g.providers.len == 0 { return [] }
	mut modules := [slot]
	g.callers.visit(mut modules)
	active := g.imports.visit(mut modules)
	return g.providers.filter(active[it])
}

pub type ModuleSet = []Module[string]

fn ModuleSet.coalesce(groups []ModuleSet) []ModuleSet {
	if groups.len < 2 { return groups }
	mut providers := map[string]int{}
	mut modules := map[string]Module[string]{}
	for group in groups {
		for input in group {
			path := input.path as &ResolvedModule
			name := path.base
			if name in modules && modules[name] != input { return groups }
			modules[name] = input
			if path.globals { providers[name]++ }
		}
	}
	for _, count in providers {
		if count != groups.len { return groups }
	}
	return [ModuleSet(modules.values())]
}

fn (modules ModuleSet) require_sources(store &Store, disk &DiskChanges) ! {
	if disk.len == 0 { return }
	for group in modules {
		files := group.files
		loaded := files.all(it in disk || store.find(it, .loaded) != none)
		if !loaded { return error('missing workspace source') }
	}
}

fn (modules ModuleSet) consumers_of(uri string) !ModuleSet {
	for index, group in modules {
		if uri !in group.files { continue }
		links := ModuleImports.from(modules)!
		return modules.select(index, .consumers, &links)
	}
	return []
}

fn (modules ModuleSet) select(index int, direction Reachability,
	links &ModuleImports) ModuleSet {
	mut required := [index]
	if direction == .consumers { links.extend(mut required, direction) }
	if required.len == modules.len { return modules }
	links.extend(mut required, .dependencies)
	if required.len == modules.len { return modules }
	required.sort()
	return required.map(modules[it])
}

pub type Builds = []ModuleSet

type ModuleFiles = map[&ResolvedModule]Module[vfs.FileId]

fn (mut known ModuleFiles) bind(group Module[string], store &Store,
	mut inputs ModuleInputs) ! {
	path := group.path
	if path is &ResolvedModule && path in known {
		inputs << known[path]
		return
	}
	loaded := Module[FileId]{path, store.loaded(group.files)!}
	if path is &ResolvedModule { known[path] = loaded }
	inputs << loaded
}

pub fn (sets Builds) inputs(store &Store) ![]ModuleInputs {
	mut result := []ModuleInputs{cap: sets.len}
	mut known := ModuleFiles{}
	for set in sets {
		mut inputs := ModuleInputs{ cap: set.len }
		for group in set { known.bind(group, store, mut inputs)! }
		result << inputs
	}
	return result
}

pub enum Reachability {
	dependencies
	consumers
}

struct ModuleSlot {
	context int
	index   int
}

pub struct WorkspaceFile {
pub:
	imports &ImportSummary = ast.no_imports
	slots   []ModuleSlot
}

pub fn (f WorkspaceFile) context() ?int {
	return if f.slots.len == 1 { f.slots[0].context } else { none }
}

fn (file WorkspaceFile) join(slots []ModuleSlot) []ModuleSlot {
	if file.slots.len == 0 { return slots }
	mut owners := map[int]ModuleSlot{}
	for slot in file.slots { owners[slot.context] = slot }
	for slot in slots {
		prior := owners[slot.context]
		if slot.index >= prior.index { owners[slot.context] = slot }
	}
	mut merged := owners.values()
	merged.sort(a.context < b.context)
	return merged
}

struct ContextLinks {
mut:
	by_context map[int]&ModuleImports
}

@[heap]
pub struct WorkspaceGraph {
	SourceSelection
	links  &ContextLinks = &ContextLinks{}
	owners ModuleOwners
pub:
	catalog  ?&WorkspaceCatalog
	contexts []ModuleSet
	files    map[string]WorkspaceFile
	local    SortedStrings
}

fn (g &WorkspaceGraph) owns(uri string) bool {
	if g.local.includes(uri) { return true }
	path := Path.from_uri(uri) or { return false }
	return g.roots.includes(path)
}

pub fn (g &WorkspaceGraph) membership(uri string) WorkspaceFile {
	return g.files[uri] or { WorkspaceFile{} }
}

pub fn (g &WorkspaceGraph) builds(uri string, via ?Reachability) !Builds {
	file := g.membership(uri)
	mut sets := Builds{ cap: file.slots.len }
	for slot in file.slots {
		owner := GraphModule{g, slot}
		sets << owner.select(via)!
	}
	return sets
}

pub fn (g &WorkspaceGraph) test_scope(m Membership, view View,
	local bool) !TestScope {
	rooted := g.roots.len > 0
	if rooted && !g.owns(view.uri) { return TestScope{ graph: g } }
	if !m.admits(view.uri, .consumers) { return TestScope{ graph: g } }
	owner := m.owners[view.id] or { return TestScope{ graph: g } }
	base := owner.path
	restricted := local || !rooted
	dirs := if restricted { m.directories } else { g.directories }
	mut scope := TestScope{
		directories: dirs
		config:      m.config
		graph:       g
		local:       if restricted { base } else { '' }
	}
	if restricted { return scope }
	scope.modules[base] = true
	slots := g.owners[base] or { return scope }
	for slot in slots {
		links := g.imports(slot.context)!
		callers := links.importers(slot.index)
		group := g.contexts[slot.context]
		for i in callers { scope.modules[group[i].path.identity()] = true }
	}
	return scope
}

pub fn (g &WorkspaceGraph) import_path(uri string) ?string {
	file := g.files[uri] or { return none }
	for slot in file.slots {
		set := g.contexts[slot.context]
		if path := set[slot.index].qualifier(set) { return path }
	}
	return none
}

pub fn (g &WorkspaceGraph) module_for(uri string) ?GraphModule {
	if g.focus != '' && g.focus != uri { return none }
	file := g.membership(uri)
	if file.slots.len != 1 { return none }
	return GraphModule{g, file.slots[0]}
}

fn (g &WorkspaceGraph) imports(context int) !&ModuleImports {
	mut links := g.links
	if ready := links.by_context[context] { return ready }
	imports := ModuleImports.from(g.contexts[context])!
	links.by_context[context] = &imports
	return &imports
}

@[noinit]
pub struct GraphModule {
	graph &WorkspaceGraph
	slot  ModuleSlot
}

pub fn (m GraphModule) import_uri(path string) ?string {
	context := m.slot.context
	links := m.graph.imports(context) or { return none }
	target := links.bindings[m.slot.index][path] or { return none }
	return m.graph.contexts[context][target].files[0] or { none }
}

pub fn (m GraphModule) select(via ?Reachability) !ModuleSet {
	g, s := m.graph, m.slot
	modules := g.contexts[s.context]
	direction := via or { return modules }
	links := g.imports(s.context)!
	return modules.select(s.index, direction, links)
}
