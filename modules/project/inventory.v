module project

import modules.vfs { Path }
import modules.task { Control }

enum ScanDepth {
	directory
	recursive
}

struct SourceScan {
	control  Control
	overlays OverlayEntries
mut:
	pending []Path
	result  &SourceInventory = &SourceInventory{}
}

fn (mut s SourceScan) collect(layout ModuleLayout, mut tree SourceTree) ! {
	root := tree.known(layout.base)!
	nested := root.path in layout.subdirs
	depth := if nested { ScanDepth.recursive } else { .directory }
	for i := layout.subdirs.len - 1; i >= 0; i-- {
		s.pending << layout.subdirs[i]
	}
	s.read(root, depth)!
	for s.pending.len > 0 {
		s.control.poll(0)!
		path := s.pending.pop()
		if path in s.result.visited { continue }
		s.descend(path, mut tree) or { tree.policy.recover(err)! }
	}
}

fn (mut s SourceScan) descend(path Path, mut tree SourceTree) ! {
	dir := tree.known(path)!
	if dir.entries.includes('v.mod') { return }
	s.read(dir, .recursive)!
}

fn (mut s SourceScan) read(dir DirectoryListing, depth ScanDepth) ! {
	mut i := s.result
	i.visited[dir.path] = dir
	mut files := SourceList{}
	for slot, name in dir.entries {
		s.control.poll(slot)!
		descend := depth == .recursive && !name.starts_with('.')
		test := name.contains('_test.')
		if !descend && (test || !name.ends_with('.v')) { continue }
		entry := dir.entry(name)!
		child := descend && entry.kind.has(.directory)
		if child { s.pending << entry.resolve(dir.fs)! }
		if test || !entry.kind.has(.file) { continue }
		file := SourceFile.parse(name) or { continue }
		uri := entry.resolve(dir.fs)!.uri()!
		files << SourceEntry{file, uri}
		i.linked = i.linked || entry.kind.has(.link)
	}
	overlays := s.overlays[dir.path]
	for path in overlays {
		name := path.name()
		if dir.entries.includes(name) { continue }
		file := SourceFile.parse(name) or { continue }
		files << SourceEntry{file, path.uri()!}
	}
	if files.len > 0 { i.directories << files }
}

struct SourceInventory {
mut:
	visited     SourceDirectories
	directories []SourceList
	linked      bool
}

fn (i &SourceInventory) select(config BuildConfig) []string {
	mut files := []string{}
	for dir in i.directories { dir.select(config, mut files) }
	if !i.linked { return files }
	mut unique := map[string]bool{}
	for uri in files { unique[uri] = true }
	return unique.keys()
}

struct SourceEntry {
	SourceFile
	uri string
}

type SourceList = []SourceEntry

fn (files SourceList) overrides(config &BuildConfig) map[string]bool {
	mut specific := map[string]bool{}
	if !files.any(it.name.contains('_default.')) { return specific }
	for file in files {
		if file.test { continue }
		base := file.override_base(config) or { continue }
		if file.matches(config) { specific[base] = true }
	}
	return specific
}

fn (files SourceList) select(config &BuildConfig, mut uris []string) {
	specific := files.overrides(config)
	uris.ensure_cap(uris.len + files.len)
	for file in files {
		if file.test || !file.matches(config) { continue }
		base := file.default_base()
		if base != none && base in specific { continue }
		uris << file.uri
	}
}
