module project

import modules.vfs { Path }
import os
import modules.ast { Imports }
import modules.syntax { Element }
import modules.text { Replacement }

pub struct ChangedHeader {
pub:
	original string
	edits    []Replacement
}

pub type RenamePlan = map[string]ChangedHeader

struct HeaderFile {
	content string
	root    Element
	dest    ModuleSite
}

struct ModuleRelocation {
	paths PathRenames
mut:
	before  &Capture
	after   &Capture
	modules map[string]&ModuleMoves
	plan    RenamePlan
}

fn (mut r ModuleRelocation) index(input WorkspaceInputs) ! {
	mut dirs := map[Path]bool{}
	mut roots := r.before.folders(input.directories)!
	mut files := map[Path]bool{}
	for uri in input.files {
		if !uri.starts_with('file:') { continue }
		path := Path.from_uri(uri)!
		files[path] = true
		if roots.len == 0 { dirs[path.dir()] = true }
	}
	if roots.len == 0 { r.moved_roots(mut roots, mut dirs) }
	for root in roots {
		children := r.before.tree.source_dirs(root, .all)!
		for child in children { dirs[root.join(child)] = true }
	}
	for dir, _ in dirs { r.collect(dir, mut files)! }
	for path, _ in files { r.include(path)! }
}

fn (r &ModuleRelocation) moved_roots(mut roots Roots,
	mut dirs map[Path]bool) {
	for path, _ in r.paths.forward {
		kind := r.before.tree.fs.kind(path) or { continue }
		if kind == .directory { roots << path }
		if kind == .file { dirs[path.dir()] = true }
	}
}

fn (r &ModuleRelocation) collect(dir Path, mut files map[Path]bool) ! {
	r.before.tree.inputs.control.poll(0)!
	listing := r.before.tree.listing(dir) or {
		if os.is_not_exist(err) { return }
		return err
	}
	for name in listing.entries {
		if !name.ends_with('.v') { continue }
		entry := listing.entry(name)!
		if entry.kind == .file { files[entry.path] = true }
	}
}

fn (mut r ModuleRelocation) include(path Path) ! {
	r.before.tree.inputs.control.poll(0)!
	source := r.before.site(path.dir())!
	base := source.layout.base
	source.loader.schedule(source.layout)
	new := r.paths.forward.project(path)
	active := new.ends_with('.v')
	mut dest := source
	if active { dest = r.after.site(new.dir())! }
	fallback := r.paths.forward.project(base)
	target := if active { dest.layout.base } else { fallback }
	mut module := r.modules[base] or {
		moves := &ModuleMoves{ home: source.loader, target: target }
		r.modules[base] = moves
		moves
	}
	if target != module.target { module.target = fallback }
	if !active { return }
	uri := path.uri()!
	inputs := r.before.tree.inputs
	content := inputs.overlay(uri) or { r.before.tree.fs.read(path)! }
	header := inputs.parsing.imports(content, inputs.control)!
	module.files[uri] = HeaderFile{content, header.tree.root(), dest}
}

fn (mut r ModuleRelocation) resolve(mut loader Loader) ! {
	path := r.paths.forward.project(loader.root)
	projected := r.after.site(path)!.loader
	for i := 0; i < loader.pending.len; i++ {
		source := ModuleSite{loader, loader.pending[i]}
		mut moves := r.modules[source.layout.base] or { continue }
		native := moves.home.root == loader.root
		context := if native { none } else { projected }
		moves.check(source, context, mut r)!
	}
}

fn (mut r ModuleRelocation) resident_name(layout ModuleLayout) !string {
	source := r.after.inventory(layout)!
	base := layout.base
	mut name := ''
	for uri in source.files {
		path := Path.from_uri(uri)!
		if r.paths.reverse.project(path) != path { continue }
		member := r.resident(uri, base)!
		if member == '' { continue }
		if name == '' { name = member }
		if name != member { return error('conflicting modules in ${base}') }
	}
	return name
}

fn (mut r ModuleRelocation) resident(uri string, base string) !string {
	if group := r.modules[base] {
		if file := group.files[uri] { return file.root.module_name() }
	}
	return r.before.tree.file(uri)!.module_name
}

struct ModuleMoves {
	home &Loader
mut:
	target  string
	files   map[string]HeaderFile
	checked bool
}

fn (mut m ModuleMoves) check(source ModuleSite, context ?&Loader,
	mut relocation ModuleRelocation) ! {
	mut routes := map[string]&ModuleTransfer{}

	for uri, file in m.files {
		relocation.before.tree.inputs.control.poll(0)!
		layout := file.dest.layout
		home := context or { file.dest.loader }
		mut transfer := routes[layout.base] or {
			site := ModuleSite{home, layout}
			route := &ModuleTransfer{&relocation, source, site, {}, {}}
			routes[layout.base] = route
			route
		}
		edits := transfer.edits(file.root)!
		if m.checked && relocation.plan[uri].edits != edits {
			return error('conflicting import contexts for ${uri}')
		}
		if m.checked || edits.len == 0 { continue }
		relocation.plan[uri] = ChangedHeader{file.content, edits}
	}
	m.checked = true
}

struct ModuleTransfer {
	relocation &ModuleRelocation
	source     ModuleSite
	dest       ModuleSite
mut:
	names    map[string]string
	bindings map[string]string
}

fn (mut t ModuleTransfer) edits(root Element) ![]Replacement {
	mut edits := []Replacement{}
	if token := root.module_identifier() {
		old := token.borrowed_text()
		name := t.module_name(old)!
		if name != old { edits << Replacement{token.start, token.end, name} }
	}
	for path in Imports.from(root) {
		spelling := path.borrowed_text()
		name := t.bindings[spelling] or {
			next := t.spelling(spelling)!
			t.bindings[spelling] = next
			next
		}
		if name != spelling { path.rewrite(name, mut edits) }
	}
	edits.sort(a.start < b.start)
	return edits
}

fn (t &ModuleTransfer) spelling(name string) !string {
	t.relocation.before.tree.inputs.control.poll(0)!
	old := t.source.loader.resolve(t.source.layout.base, name)!
	if old.base == '' { return name }
	t.source.loader.schedule(old)
	target := if moved := t.relocation.modules[old.base] {
		moved.target
	} else {
		t.relocation.paths.forward.project(old.base)
	}
	caller := t.dest.layout.base
	if target == caller && old.base != t.source.layout.base {
		return error('move would introduce a self-import in ${caller}')
	}
	loader := t.dest.loader
	if loader.resolve(caller, name)!.base == target { return name }
	mut path := loader.capture.tree.module_directory(target)!
	mut suffix := ''
	for {
		part := path.name()
		if !part.is_identifier() { break }
		suffix = if suffix == '' { part } else { part + '.' + suffix }
		if loader.resolve(caller, suffix)!.base == target { return suffix }
		path = path.dir()
	}
	return error('cannot resolve moved import ${name} from ${caller}')
}

fn (mut t ModuleTransfer) module_name(name string) !string {
	old, dest := t.source.layout.base, t.dest.layout
	if old == dest.base { return name }
	if known := t.names[name] { return known }
	mut next := ''
	merged := t.relocation.paths.forward.project(old) != dest.base
	if merged { next = t.relocation.resident_name(dest)! }
	if next == '' && name != 'main' {
		from := t.relocation.before.tree.module_directory(old)!
		if from.name() != name { return name }
		folder := t.relocation.after.tree.module_directory(dest.base)!
		next = folder.name()
	}
	if !next.is_identifier() { next = name }
	t.names[name] = next
	return next
}
