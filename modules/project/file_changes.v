module project

import modules.vfs { Path, PathResolver }

interface EntryNames {
	entry_path(input Path) !Path
}

pub interface EntryResolver {
	PathResolver
	EntryNames
}

pub struct EntryPaths {
pub:
	resolver EntryResolver @[required]
mut:
	parents map[vfs.Path]vfs.Path
}

fn (mut paths EntryPaths) destination(path Path) !Path {
	dir := path.dir()
	if dir == '' { return paths.resolver.resolve_path(path) }
	parent := paths.parents[dir] or {
		resolved := paths.resolver.resolve_path(dir)!
		paths.parents[dir] = resolved
		resolved
	}
	return path.rebase(dir, parent)
}

pub fn (mut paths EntryPaths) resolve_uri(uri string) !string {
	path := Path.from_uri(uri)!
	target := paths.destination(path)!
	return paths.resolver.entry_path(target)!.uri()
}

pub fn (mut paths EntryPaths) renamed(moves &PathRenames) ![]string {
	mut uris := []string{cap: moves.forward.len * 2}
	for old, new in moves.forward {
		if old == new { continue }
		from := paths.destination(old)!
		to := paths.resolver.entry_path(paths.destination(new)!)!
		if from == to { continue }
		uris << from.uri()!
		uris << to.uri()!
	}
	return uris
}
