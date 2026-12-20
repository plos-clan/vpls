module project

import modules.vfs { Path }
import os

type PathMapping = map[vfs.Path]vfs.Path

fn (paths PathMapping) project(path Path) Path {
	if paths.len == 0 { return path }
	mut root := path
	for root !in paths {
		root = root.dir()
		if root == '' { return path }
	}
	return path.rebase(root, paths[root])
}

pub struct PathRenames {
mut:
	forward PathMapping
	reverse PathMapping
}

fn (moves &PathRenames) resolved(resolver EntryResolver) !PathRenames {
	mut paths := EntryPaths{ resolver: resolver }
	mut result := PathRenames{}
	for old, new in moves.forward {
		from := resolver.entry_path(paths.destination(old)!)!
		to := paths.destination(new)!
		result.add(from, to)!
	}
	return result
}

pub fn (mut p PathRenames) add(old Path, new Path) ! {
	if old != new && old.encloses(new) {
		return error('cannot move a directory inside itself')
	}
	if old in p.forward && p.forward[old] != new {
		return error('conflicting rename for ${old}')
	}
	if new in p.reverse && p.reverse[new] != old {
		return error('conflicting rename to ${new}')
	}
	p.forward[old] = new
	p.reverse[new] = old
}

pub fn (p &PathRenames) affects_modules() bool {
	for old, new in p.forward {
		if old == new { continue }
		if old.dir() != new.dir() { return true }
		if !old.ends_with('.v') || !new.ends_with('.v') { return true }
	}
	return false
}

fn (p PathRenames) preview(fs FileSystem) RenamedFiles {
	mut preview := RenamedFiles{ FileSystem: fs, paths: p }
	for from, to in p.forward {
		if from == to { continue }
		parent := p.forward.project(from.dir())
		preview.listings[parent].removed[from.name()] = true
		preview.attach(to)
	}
	return preview
}

struct ListingChanges {
mut:
	created bool
	removed map[string]bool
	added   []string
}

struct RenamedFiles {
	FileSystem
	paths PathRenames
mut:
	listings map[Path]ListingChanges
}

fn (mut fs RenamedFiles) attach(path Path) {
	mut entry := path
	for {
		dir := entry.dir()
		if dir == '' { return }
		name := entry.name()
		fs.listings[dir].removed[name] = true
		fs.listings[dir].added << name
		if fs.listings[dir].created { return }
		origin := fs.paths.reverse.project(dir)
		if _ := fs.FileSystem.canonical(origin) { return }
		fs.listings[dir].created = true
		entry = dir
	}
}

fn (fs &RenamedFiles) original(path Path) !Path {
	old := fs.paths.reverse.project(path)
	if fs.paths.forward.project(old) == path { return old }
	return error_with_code('moved path: ${path}', os.error_code_noent)
}

fn (fs &RenamedFiles) canonical(path Path) !Path {
	if fs.listings[path].created { return path }
	old := fs.FileSystem.canonical(fs.original(path)!)!
	return fs.paths.forward.project(old)
}

fn (fs &RenamedFiles) kind(path Path) !EntryKind {
	if fs.listings[path].created { return .directory }
	old := fs.original(path)!
	kind := fs.FileSystem.kind(old)!
	if !kind.has(.link) { return kind }
	target := fs.FileSystem.canonical(old) or { return .link }
	if fs.paths.forward.project(target) != target { return .link }
	if old.dir() != path.dir() { return .link }
	return kind
}

fn (fs &RenamedFiles) read(path Path) !string {
	return fs.FileSystem.read(fs.original(path)!)
}

fn (fs &RenamedFiles) entries(dir Path) ![]string {
	if fs.listings[dir].created { return fs.listings[dir].added }
	names := fs.FileSystem.entries(fs.original(dir)!)!
	delta := fs.listings[dir] or { return names }
	mut entries := names.filter(it !in delta.removed)
	entries << delta.added
	return entries
}
