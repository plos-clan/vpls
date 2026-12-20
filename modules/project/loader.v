module project

import modules.vfs { Path }

struct Loader {
	capture &Capture
	root    Path
	paths   []Path
	layout  ModuleLayout
mut:
	pending   []ModuleLayout
	scheduled map[string]int
}

fn (mut d Loader) schedule(layout ModuleLayout) int {
	if slot := d.scheduled[layout.base] { return slot }
	slot := d.pending.len
	d.scheduled[layout.base] = slot
	d.pending << layout
	return slot
}

fn (mut d Loader) load(roots Roots) ![]ModuleSet {
	entries := d.pending.len
	mut modules := ModuleSet{ cap: entries }
	mut edges := ModuleEdges{ cap: entries }
	for slot := 0; slot < d.pending.len; slot++ {
		d.capture.tree.inputs.control.poll(0)!
		layout := d.pending[slot]
		mut source := d.capture.inventory(layout)!
		if roots.len == 0 { d.capture.tree.prefetch(source.files)! }
		local := slot < entries || roots.includes(layout.base)
		if local { d.capture.include_module(mut source) }
		input, active := d.bind(mut source)!
		edges << active
		modules << input
	}
	return d.programs(modules, edges, entries)
}

fn (d &Loader) programs(modules ModuleSet, edges ModuleEdges,
	entries int) []ModuleSet {
	providers := modules.any((it.path as &ResolvedModule).globals)
	if !providers { return [modules] }
	mut potential := ModuleEdges{}
	mut builds := map[int]ModuleSet{}
	mut covered := ModuleMask{ len: entries }
	for root in 0 .. entries {
		if covered[root] { continue }
		mut linked := [root]
		active := edges.visit(mut linked)
		if linked.len == modules.len { return [modules] }
		if potential.len == 0 { potential = d.import_edges(modules) }
		covered.cover(linked, mut builds)
		mut included := [root]
		potential.visit(mut included)
		included.sort()
		program := included.map(modules[it].linked(active[it]))
		builds[root] = ModuleSet(program)
	}
	return builds.values()
}

fn (d &Loader) import_edges(modules ModuleSet) ModuleEdges {
	mut edges := ModuleEdges{ cap: modules.len }
	for group in modules {
		path := group.path as &ResolvedModule
		edges << path.targets.map(d.scheduled[it.path])
	}
	return edges
}

fn (mut d Loader) bind(mut source ModuleSources) !(Module[string], []int) {
	root := source.layout.base
	header := source.header(mut d.capture.tree)!
	mut conditions := BuildConditions{}
	platform := d.capture.active.target
	implicit := d.capture.tree.implicit
	capacity := header.paths.len + implicit.len
	mut targets := []Directory{cap: capacity}
	mut links := []int{cap: capacity}
	mut active := false
	paths := header.paths
	for slot, edge in paths {
		enabled := conditions.evaluate(edge.guard, platform) or { false }
		active = active || enabled
		next := slot + 1
		if next < paths.len && paths[next].path == edge.path { continue }
		target := d.resolve(root, edge.path)!
		linked := active
		active = false
		if target.base == '' { continue }
		id := d.schedule(target)
		targets << Directory{edge.path, target.base}
		if linked { links << id }
	}
	for directory in implicit {
		if root == directory.path { continue }
		layout_target := d.capture.tree.import_layout(directory.path)!
		if layout_target.base == root { continue }
		links << d.schedule(layout_target)
		targets << Directory{directory.module_path, layout_target.base}
	}
	import_path := d.module_path(root)
	if prior := source.resolved {
		same := prior.import_path == import_path
		existing := Module[string]{prior, source.files}
		if same && prior.targets == targets { return existing, links }
	}
	path := &ResolvedModule{
		ModuleLayout: source.layout
		targets:      targets
		import_path:  import_path
		conditions:   conditions
		globals:      header.globals
	}
	source.resolved = path
	return Module[string]{path, source.files}, links
}

fn (d &Loader) module_path(directory string) string {
	if !directory.starts_with('/') { return '' }
	mut base := Path(directory)
	for {
		if base in d.capture.loaders || base in d.paths { break }
		base = base.dir()
		if base == '' { return '' }
	}
	relative := directory[base.len..].trim_left('/')
	return relative.replace('/', '.')
}

fn (mut d Loader) resolve(importer string, path string) !ModuleLayout {
	mut c := d.capture
	mut search := d.search(path)!
	mut dir := Path(importer)
	test := importer.starts_with('file:')
	if test { dir = Path.from_uri(importer)!.dir() }
	physical := dir.starts_with('/')
	if physical && dir != d.layout.base {
		local := search.at(dir)!
		if local.base != '' { return local }
	}
	if test && search.names_directory(dir) {
		layout := c.site(dir)!.layout
		mut source := c.inventory(layout)!
		header := source.header(mut c.tree)!
		if header.module_name == search.parts.last() { return layout }
	}
	for root in d.paths {
		target := search.at(root)!
		if target.base != '' { return target }
	}
	if !physical { return ModuleLayout{} }
	mut current := dir
	mut tree := c.tree
	for {
		listing := tree.known(current)!
		if listing.entries.includes('.v.mod.stop') { return ModuleLayout{} }
		current = current.dir()
		if current == '' { break }
		known := current in tree.listings
		if !known && !tree.is_directory(current)! { break }
		if current in d.paths { continue }
		found := search.at(current)!
		if found.base != '' { return found }
	}
	if search.parts[0] == d.root.name() {
		return search.find(d.root, search.parts[1..])
	}
	return ModuleLayout{}
}

fn (d &Loader) search(path string) !&ImportSearch {
	mut c := d.capture
	if known := c.imports[path] { return known }
	parts := path.split('.')
	if !parts.all(it.is_identifier()) {
		return error('invalid import path: ${path}')
	}
	search := &ImportSearch{ capture: c, parts: parts }
	c.imports[path] = search
	return search
}

struct ImportSearch {
	capture &Capture
	parts   []string
mut:
	found map[Path]ModuleLayout
}

fn (s &ImportSearch) names_directory(dir Path) bool {
	return dir.ends_with('/' + s.parts.join('/'))
}

fn (mut s ImportSearch) at(root Path) !ModuleLayout {
	if known := s.found[root] { return known }
	target := s.find(root, s.parts)!
	if target.base != '' { s.found[root] = target }
	return target
}

fn (s &ImportSearch) find(root Path, parts []string) !ModuleLayout {
	mut d := s.capture
	mut current := root
	for part in parts {
		listing := d.tree.known(current)!
		if !listing.entries.includes(part) { return ModuleLayout{} }
		entry := listing.entry(part)!
		if !entry.kind.has(.directory) { return ModuleLayout{} }
		current = entry.resolve(d.tree.fs)!
	}
	layout := d.tree.import_layout(current)!
	if d.inventory(layout)!.files.len == 0 { return ModuleLayout{} }
	return layout
}
