module project

import modules.vfs { Path }
import modules.sequence { SortedStrings }
import modules.task { Control }
import os

pub const workspace_metadata = ['v.mod', '.v.mod.stop', '.gitignore']

pub interface FileSystem {
	canonical(path Path) !Path
	entries(directory Path) ![]string
	kind(path Path) !EntryKind
	read(path Path) !string
}

pub struct Directory {
pub:
	module_path string @[required]
	path        Path   @[required]
}

@[flag]
pub enum EntryKind as u8 {
	file
	directory
	link
	other
}

interface NativePaths {
	native(path Path) !string
}

interface DirectoryIndex {
	source_dirs(root Path, control Control) ?[]Path
}

@[heap]
pub struct DirectoryCache {
pub:
	watched Roots @[required]
mut:
	paths map[Path][]Path
}

type SourceDirectories = map[vfs.Path]DirectoryListing

struct EntryPath {
	path Path
	kind EntryKind
}

fn (p EntryPath) resolve(fs FileSystem) !Path {
	if p.kind.has(.link) { return fs.canonical(p.path) }
	return p.path
}

struct EntryCache {
mut:
	entries map[string]EntryPath
}

@[noinit]
pub struct DirectoryListing {
	path    Path
	fs      FileSystem
	entries SortedStrings
	cache   ?&EntryCache
}

pub fn DirectoryListing.read(fs FileSystem, path Path) !DirectoryListing {
	return DirectoryListing.at(fs, fs.canonical(path)!, .partial)
}

fn DirectoryListing.at(fs FileSystem, canonical Path,
	policy Completeness) !DirectoryListing {
	mut entries := fs.entries(canonical)!
	entries.sort()
	cache := if policy == .complete { &EntryCache{} } else { none }
	return DirectoryListing{canonical, fs, entries, cache}
}

fn (d DirectoryListing) entry(name string) !EntryPath {
	if name.contains_any('/\\') || name.contains_u8(0) {
		return error('invalid entry in ${d.path}: ${name}')
	}
	if cache := d.cache {
		if entry := cache.entries[name] { return entry }
	}
	path := d.path.join(name)
	kind := d.fs.kind(path) or {
		if !os.is_not_exist(err) { return err }
		EntryKind.other
	}
	entry := EntryPath{path, kind}
	if mut cache := d.cache { cache.entries[name] = entry }
	return entry
}

fn (dir DirectoryListing) expand(pattern string, mut matches []Path,
	mut pending []Path) ! {
	recursive := pattern == '**'
	if recursive { matches << dir.path }
	for name in dir.entries {
		if !recursive && !name.match_glob(pattern) { continue }
		entry := dir.entry(name)!
		if !entry.kind.has(.directory) { continue }
		path := entry.resolve(dir.fs)!
		if recursive { pending << path } else { matches << path }
	}
}

pub fn (d DirectoryListing) sources(config BuildConfig) ![]string {
	mut scan := SourceScan{}
	scan.read(d, .directory)!
	return scan.result.select(config)
}

fn (dir DirectoryListing) tests(config ?BuildConfig,
	policy Completeness) !SourceList {
	mut tests := SourceList{}
	for name in dir.entries {
		if !name.contains('_test.') { continue }
		file := SourceFile.parse(name) or { continue }
		if config != none && !file.matches(config) { continue }
		tests.add_test(dir, file) or { policy.recover(err)! }
	}
	return tests
}

fn (mut tests SourceList) add_test(dir DirectoryListing,
	file SourceFile) ! {
	entry := dir.entry(file.name)!
	if !entry.kind.has(.file) { return }
	path := entry.resolve(dir.fs)!
	tests << SourceEntry{file, path.uri()!}
}

enum DirectoryFilter {
	all
	imports
}

struct DirectoryWalk {
	root   Path
	filter DirectoryFilter
mut:
	pending []Path
	dirs    []Path
}

fn (mut walk DirectoryWalk) scan(relative Path, mut tree SourceTree) ! {
	dir := tree.known(walk.root.join(relative))!
	mut source := false
	for name in dir.entries {
		source = source || name == 'v.mod' || name.ends_with('.v')
		if name.starts_with('.') { continue }
		if walk.filter == .imports && !name.is_identifier() { continue }
		entry := dir.entry(name) or {
			tree.policy.recover(err)!
			continue
		}
		if entry.kind == .directory { walk.pending << relative.join(name) }
	}
	if source { walk.dirs << relative }
}
