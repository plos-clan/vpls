module project

import modules.vfs { Path }
import modules.ast { ImportSummary }

struct ModuleSite {
	loader &Loader
	layout ModuleLayout
}

enum FileUse {
	opened
	focused
	module_root
}

@[heap]
struct Capture {
	tree &SourceTree @[required]
mut:
	active       BuildConfig @[required]
	local        []string
	sites        map[Path]ModuleSite
	imports      map[string]&ImportSearch
	loaders      map[Path]&Loader
	modules      map[string]&ModuleSources
	dependencies ?&Capture
}

fn Capture.open(env Discovery, input WorkspaceInputs,
	policy Completeness) !&Capture {
	sources := input.sources
	headers := if policy == .partial { sources.headers } else { none }
	inputs := SourceInputs{ ...sources, headers: headers }
	tree := &SourceTree{
		SourceEnvironment: env.SourceEnvironment
		inputs:            inputs
		index:             input.index
		overlays:          sources.entries(PathMapping{})!
		policy:            policy
	}
	active := input.config or { env.config }
	return &Capture{ tree: tree, active: active }
}

fn (c &Capture) build(config BuildConfig) &Capture {
	mut next := &Capture{ tree: c.tree, active: config }
	for root, loader in c.loaders {
		mut target := &Loader{ ...loader, capture: next }
		target.pending = loader.pending.clone()
		target.scheduled = loader.scheduled.clone()
		next.loaders[root] = target
	}
	return next
}

fn (mut c Capture) folders(roots Roots) !Roots {
	if roots.len == 0 { return [] }
	mut pending := roots.clone()
	mut seen := map[Path]bool{}
	for cursor := 0; cursor < pending.len; cursor++ {
		c.tree.inputs.control.poll(0)!
		path := pending[cursor]
		if path in seen { continue }
		seen[path] = true
		c.schedule_folder(c.tree.known(path)!, mut pending)!
	}
	return seen.keys()
}

fn (mut c Capture) schedule_folder(dir DirectoryListing,
	mut pending []Path) ! {
	site := c.site(dir.path)!
	layout := if dir.path == site.loader.root {
		c.tree.import_layout(dir.path)!
	} else {
		site.layout
	}
	site.loader.schedule(layout)
	package := c.tree.package(dir)!
	for pattern in package.members {
		pending << c.tree.member_paths(dir.path, pattern)!
	}
}

fn (mut c Capture) expand(root Path, scope WorkspaceScope) ! {
	package := c.tree.package(c.tree.known(root)!)!
	owner := if package.members.len > 0 { root } else { none }
	policy := c.tree.policy
	for relative in c.tree.directories_in(root, .all)! {
		c.tree.inputs.control.poll(0)!
		if relative == '' || relative.starts_with('.') { continue }
		if relative.contains('/.') { continue }
		path := root.join(relative)
		c.schedule(path, scope, owner) or { policy.recover(err)! }
	}
}

fn (mut c Capture) schedule(dir Path, scope WorkspaceScope, root ?Path) ! {
	listing := c.tree.listing(dir)!
	owner := c.tree.enclosing(listing)!
	if root != none && owner.path != root { return }
	site := c.bind(listing.path, owner)!
	if scope == .inventory {
		site.loader.schedule(site.layout)
		return
	}
	mut sources := c.inventory(site.layout)!
	if sources.files.len == 0 { return }
	c.include_module(mut sources)
	if scope == .consumers { site.loader.schedule(site.layout) }
}

fn (mut c Capture) include_file(uri string, use FileUse) ! {
	c.tree.inputs.control.poll(0)!
	if !Path.has_scheme(uri) {
		mut loader := c.context('', ModuleLayout{})
		loader.schedule(ModuleLayout{ base: uri })
		return
	}
	path := Path.from_uri(uri)!
	site := c.site(path.dir())!
	if !path.ends_with('.v') {
		site.loader.schedule(ModuleLayout{ base: uri })
		return
	}
	if use == .module_root {
		site.loader.schedule(site.layout)
		return
	}
	mut source := c.inventory(site.layout)!
	role := source.attach(uri, path, mut c)!
	if role == .module_sources { site.loader.schedule(site.loader.layout) }
	if role in [.module_sources, .module_test] {
		site.loader.schedule(site.layout)
		return
	}
	if role == .standalone || use == .focused {
		site.loader.schedule(ModuleLayout{ base: uri })
		return
	}
	c.tree.file(uri)!
	c.local << uri
}

fn (mut c Capture) include_module(mut source ModuleSources) {
	if source.local { return }
	source.local = true
	if c.tree.policy == .partial { c.local << source.files }
}

fn (mut c Capture) site(path Path) !ModuleSite {
	if known := c.sites[path] { return known }
	dir := c.tree.listing(path)!
	owner := c.tree.enclosing(dir)!
	return c.bind(dir.path, owner)
}

fn (mut c Capture) bind(path Path, owner DirectoryListing) !ModuleSite {
	loader := c.context(owner.path, c.tree.package(owner)!.sources)
	site := ModuleSite{loader, loader.layout.owner(path)}
	c.sites[path] = site
	return site
}

fn (mut c Capture) context(root Path, layout ModuleLayout) &Loader {
	if loader := c.loaders[root] { return loader }
	mut paths := []Path{cap: c.tree.roots.len + 1}
	if layout.base != '' { paths << layout.base }
	for path in c.tree.roots {
		if path != layout.base { paths << path }
	}
	loader := &Loader{
		capture: c
		root:    root
		paths:   paths
		layout:  layout
	}
	c.loaders[root] = loader
	return loader
}

fn (mut c Capture) inventory(layout ModuleLayout) !&ModuleSources {
	if known := c.modules[layout.base] { return known }
	if mut base := c.dependencies { return base.inventory(layout) }
	files := if layout.base.starts_with('/') {
		c.tree.collect(layout)!.select(c.active)
	} else {
		[layout.base]
	}
	source := &ModuleSources{ layout: layout, files: files }
	c.modules[layout.base] = source
	return source
}

fn (mut c Capture) tests(uris []string) !Workspace {
	mut groups := []ModuleSet{cap: uris.len}
	for uri in uris {
		c.tree.inputs.control.poll(0)!
		groups << c.test_build(uri) or { continue }
	}
	c.tree.inputs.control.poll(0)!
	return Workspace{ groups: groups, files: c.tree.sources }
}

fn (mut c Capture) test_build(uri string) ![]ModuleSet {
	mut test := &Capture{ tree: c.tree, active: c.active }
	test.include_file(uri, .focused)!
	test.dependencies = &c
	return test.groups([])
}

fn (mut c Capture) workspace(folders Roots, scope WorkspaceScope,
	focus string) !Workspace {
	if scope != .dependencies {
		for root in folders { c.expand(root, scope)! }
	}
	groups := c.groups(folders)!
	mut dirs := map[Path]MemberDir{}
	for base, source in c.modules {
		scan := c.tree.inventories[base] or { continue }
		local := source.local || folders.includes(base)
		for p, d in scan.visited { dirs[p] = MemberDir{d, base, local} }
	}
	selection := SourceSelection{
		config:      c.active
		focus:       focus
		directories: dirs
		roots:       folders
	}
	mut catalog := ?&WorkspaceCatalog(none)
	if folders.len > 0 {
		catalog = c.catalog(scope)
	}
	return Workspace{groups, c.tree.sources, selection, c.local, catalog}
}

fn (c &Capture) catalog(scope WorkspaceScope) &WorkspaceCatalog {
	tree := c.tree
	env := Discovery{tree.SourceEnvironment, c.active}
	if scope == .dependencies {
		return &WorkspaceCatalog{env, tree.listings, tree.packages}
	}
	return &WorkspaceCatalog{ source: env }
}

fn (mut c Capture) groups(folders Roots) ![]ModuleSet {
	if c.tree.inputs.headers != none { c.tree.prefetch(c.local)! }
	mut contexts := []ModuleSet{cap: c.loaders.len}
	for _, mut loader in c.loaders {
		if loader.pending.len == 0 { continue }
		contexts << loader.load(folders)!
	}
	return ModuleSet.coalesce(contexts)
}

enum FileRole {
	module_sources
	module_test
	standalone
	excluded
}

struct ModuleSources {
	layout ModuleLayout
mut:
	files    []string
	summary  ?&ImportSummary
	resolved ?&ResolvedModule
	local    bool
}

fn (mut m ModuleSources) header(mut tree SourceTree) !&ImportSummary {
	if known := m.summary { return known }
	mut files := []&ImportSummary{cap: m.files.len}
	for uri in m.files { files << tree.file(uri)! }
	result := ImportSummary.merge(files)
	m.summary = result
	return result
}

fn ModuleSources.same_package(file &ImportSummary,
	test &ImportSummary) bool {
	left, right := file.module_name, test.module_name
	if left == right { return true }
	return left in ['', 'main'] && right in ['', 'main']
}

fn (mut s ModuleSources) attach(uri string, path Path,
	mut c Capture) !FileRole {
	if uri in s.files { return .module_sources }
	mut member := uri
	if uri !in c.tree.inputs.overlays {
		dir := c.tree.known(path.dir())!
		entry := dir.entry(path.name())!
		if !entry.kind.has(.file) { return error('not a file: ${path}') }
		member = entry.resolve(c.tree.fs)!.uri()!
		if member in s.files { return .module_sources }
	}
	if !c.active.test_file(path) { return .excluded }
	first := s.files[0] or { return .standalone }
	test := c.tree.file(member)!
	owner := c.tree.file(first)!
	if !ModuleSources.same_package(owner, test) { return .standalone }
	s.files << member
	return .module_test
}
