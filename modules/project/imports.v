module project

import modules.vfs { Path }
import v.pref
import modules.ast { ImportSummary }
import modules.sequence { SortedStrings, sort_unique }

pub interface ImportHeaders {
mut:
	header(uri string) ?&ImportSummary
}

pub type ImportKey = string

pub struct ImportContext {
	dir    Path
	config ?BuildConfig
pub:
	key ImportKey @[required]
}

pub interface ImportLookup {
mut:
	spellings() !SortedStrings
	exports(names SortedStrings) !ExportPaths
	resolve(path string) !ImportModule
}

pub struct ImportModule {
	imports_caller bool
pub:
	files []string
}

pub fn (m ImportModule) allows(uri string) bool {
	if m.files.len == 0 { return false }
	return !m.imports_caller || pref.is_test_file_for_backend(uri, 'c')
}

pub struct ExportPaths {
pub:
	files map[string][]string
}

pub type ImportModules = map[string][]string

pub fn (modules ImportModules) resolve(path string) !ImportModule {
	return ImportModule{ files: modules[path] }
}

pub fn (modules ImportModules) spellings() !SortedStrings {
	mut names := SortedStrings(modules.keys())
	names.sort()
	return names
}

pub fn (modules ImportModules) exports(names SortedStrings) !ExportPaths {
	mut files := map[string][]string{}
	for path in names {
		sources := modules[path] or { continue }
		for uri in sources { files[uri] << path }
	}
	return ExportPaths{files}
}

struct DirectoryImports {
	ModuleSite
mut:
	safe map[string]bool
}

fn (mut s DirectoryImports) binding(path string) !ModuleLayout {
	caller := s.layout.base
	dest := s.loader.resolve(caller, path)!
	if dest.base == '' || dest.base == caller { return ModuleLayout{} }
	if !dest.importable_from(caller) { return ModuleLayout{} }
	return dest
}

fn (mut s DirectoryImports) resolve(path string) !ImportModule {
	dest := s.binding(path)!
	mut source := s.loader.capture.modules[dest.base] or {
		return ImportModule{}
	}
	header := source.header(mut s.loader.capture.tree)!
	name := path.all_after_last('.')
	if header.module_name != name { return ImportModule{} }
	return ImportModule{s.reaches_caller(dest)!, source.files}
}

fn (mut s DirectoryImports) reaches_caller(dest ModuleLayout) !bool {
	if dest.base in s.safe { return false }
	mut loader := s.loader
	mut pending := [dest]
	mut visited := {
		dest.base: true
	}
	for i := 0; i < pending.len; i++ {
		loader.capture.tree.inputs.control.poll(0)!
		root := pending[i].base
		mut source := loader.capture.inventory(pending[i])!
		imports := source.header(mut loader.capture.tree)!.paths
		for edge in imports {
			target := loader.resolve(root, edge.path)!
			base := target.base
			if base == s.layout.base { return true }
			if base == '' || base in visited { continue }
			if base in s.safe { continue }
			visited[base] = true
			pending << target
		}
	}
	for base, _ in visited { s.safe[base] = true }
	return false
}

fn (s DirectoryImports) spellings() !SortedStrings {
	mut tree := s.loader.capture.tree
	mut roots := s.loader.paths.clone()
	mut dir := Path(s.layout.base)
	roots << dir
	mut visible := roots.len
	for {
		listing := tree.known(dir) or { break }
		root := dir in s.loader.paths || listing.entries.includes('v.mod')
		if root { visible = roots.len }
		if listing.entries.includes('.v.mod.stop') { break }
		dir = dir.dir()
		if dir == '' { break }
		roots << dir
	}
	roots.trim(visible)
	sort_unique(mut roots)
	mut paths := []string{}
	for root in roots { s.import_paths(root, mut paths)! }
	sort_unique(mut paths)
	return SortedStrings(paths)
}

fn (s DirectoryImports) import_paths(root Path,
	mut paths []string) ! {
	mut tree := s.loader.capture.tree
	for relative in tree.directories_in(root, .imports)! {
		parts := relative.split('/')
		if !parts.all(it.is_identifier()) { continue }
		paths << parts.join('.')
	}
}

fn (mut s DirectoryImports) exports(names SortedStrings) !ExportPaths {
	mut capture := s.loader.capture
	mut paths := names.clone()
	paths.sort_with_compare(fn (left &string, right &string) int {
		if left.len == right.len { return left.compare(*right) }
		return left.len - right.len
	})
	mut seen := map[string]bool{}
	mut files := map[string][]string{}
	for path in paths {
		capture.tree.inputs.control.poll(0)!
		dest := s.binding(path) or { continue }
		sources := capture.modules[dest.base] or { continue }
		key := Path(dest.base).join(path.all_after_last('.'))
		if key in seen { continue }
		seen[key] = true
		for uri in sources.files { files[uri] << path }
	}
	return ExportPaths{files}
}
