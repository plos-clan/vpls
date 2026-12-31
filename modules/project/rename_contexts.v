module project

import modules.ast { ReferenceName }
import modules.vfs { Path }

pub struct RenameQuery {
pub:
	owner       string
	name        string
	replacement string
}

fn (q RenameQuery) matches(text string) bool {
	if ReferenceName(q.name).find(text, 0) != none { return true }
	return ReferenceName(q.replacement).find(text, 0) != none
}

pub struct RenameContexts {
pub:
	files    CapturedSources
	builds   Builds
	coverage map[string]int
}

struct RenameInputs {
	RenameQuery
mut:
	by_test  map[string][]int
	builds   Builds
	coverage map[string]int
}

fn (r &RenameInputs) finish(files CapturedSources) RenameContexts {
	return RenameContexts{files, r.builds, r.coverage}
}

fn (mut r RenameInputs) include(all ModuleSet, test string) ! {
	selected := all.consumers_of(r.owner)!
	included := test != '' && selected.any(test in it.files)
	key := if included { test } else { '' }
	if r.by_test[key].any(r.builds[it] == selected) {
		if all.len == selected.len { return }
		r.count(selected, -1)
	} else if selected.len > 0 {
		r.by_test[key] << r.builds.len
		r.builds << selected
	}
	r.count(all, 1)
}

fn (mut r RenameInputs) count(modules ModuleSet, delta int) {
	for group in modules {
		for uri in group.files { r.coverage[uri] += delta }
	}
}

struct RenameSearch {
	RenameInputs
	base    &Capture
	folders Roots
	scope   WorkspaceScope
mut:
	seen    map[string]bool
	targets []BuildConfig
	files   SourceList
}

fn (mut s RenameSearch) resolve() !RenameContexts {
	active := s.base.active
	if active !in s.targets { s.targets << active }
	for i := 0; i < s.targets.len; i++ {
		s.base.tree.inputs.control.poll(0)!
		s.expand(i)!
	}
	s.verify()!
	return s.finish(s.base.tree.sources)
}

fn (mut s RenameSearch) expand(index int) ! {
	config := s.targets[index]
	known := s.files.len
	mut capture := s.base.build(config)
	s.record(mut capture, '')!
	if index == 0 && s.scope == .dependencies { s.collect(capture)! }
	for i in 0 .. known { s.select(s.files[i], config)! }
	active := index + 1
	for i := known; i < s.files.len; i++ {
		file := s.files[i]
		for j in 0 .. active { s.select(file, s.targets[j])! }
	}
}

fn (mut s RenameSearch) select(file SourceEntry, config BuildConfig) ! {
	s.base.tree.inputs.control.poll(0)!
	if !file.matches(config) {
		target := file.target(config)
		if target !in s.targets { s.targets << target }
		return
	}
	uri := file.uri
	if !file.test && uri in s.coverage { return }
	mut capture := &Capture{ tree: s.base.tree, active: config }
	if file.test {
		capture.include_file(uri, .focused)!
		return s.record(mut capture, uri)
	}
	capture.include_file(uri, .module_root)!
	s.record(mut capture, '')!
}

fn (mut s RenameSearch) record(mut capture Capture, test string) ! {
	roots := if test == '' { s.folders } else { Roots{} }
	for group in capture.groups(roots)! { s.include(group, test)! }
	if s.scope == .consumers { s.collect(capture)! }
}

fn (mut s RenameSearch) collect(capture &Capture) ! {
	tree := capture.tree
	if s.seen.len == tree.inventories.len { return }
	limited := s.scope == .dependencies
	for base, source in capture.modules {
		if base in s.seen { continue }
		inventory := tree.inventories[base] or { continue }
		s.seen[base] = true
		if !source.local && (limited || tree.is_library(base)) { continue }
		s.candidates(inventory)!
	}
}

fn (mut s RenameSearch) candidates(inventory &SourceInventory) ! {
	for files in inventory.directories { s.inspect(files)! }
	for _, dir in inventory.visited {
		tests := dir.tests(none, .complete)!
		s.inspect(tests)!
	}
}

fn (mut s RenameSearch) inspect(files SourceList) ! {
	for file in files {
		if !file.stem().contains_any('_.') { continue }
		if file.test && !s.relevant(file)! { continue }
		s.files << file
	}
}

fn (s &RenameSearch) relevant(file SourceEntry) !bool {
	mut tree := s.base.tree
	inputs := tree.inputs
	inputs.control.poll(0)!
	uri := file.uri
	overlay := inputs.overlay(uri)
	content := overlay or { tree.read(uri)! }
	matched := s.matches(content)
	follow := file.test && s.scope == .consumers
	if !matched && !follow { return false }
	if !matched && !content.contains('import') { return false }
	disk := if overlay == none { content } else { none }
	source := inputs.capture(uri, content, disk)!
	if !matched && source.imports.paths.len == 0 { return false }
	tree.sources[uri] = source
	return true
}

fn (s &RenameSearch) verify() ! {
	for file in s.files {
		uri := file.uri
		if s.coverage[uri] > 0 { continue }
		if file.test { return error('no build target for ${uri}') }
		if file.default_base() == none || !s.relevant(file)! { continue }
		for target in s.targets { s.check_default(uri, target)! }
	}
}

fn (s &RenameSearch) check_default(uri string, config BuildConfig) ! {
	mut probe := &Capture{ tree: s.base.tree, active: config }
	site := probe.site(Path.from_uri(uri)!.dir())!
	mut source := probe.inventory(site.layout)!
	source.files << uri
	site.loader.schedule(site.layout)
	for modules in site.loader.load([])! {
		if !modules.any(s.owner in it.files) { continue }
		return error('no build target for ${uri}')
	}
}
