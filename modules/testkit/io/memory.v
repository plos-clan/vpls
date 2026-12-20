module io

import modules.vfs { Path }
import os
import modules.project { BuildConfig, DirectoryListing, EntryKind }

pub struct Memory {
pub mut:
	directories map[string][]string
	contents    map[string]string
	aliases     map[string]string
	failures    map[string]bool
}

pub fn Memory.from_files(contents map[string]string) &Memory {
	mut disk := &Memory{ contents: contents }
	for path, _ in contents { disk.index_file(path) }
	return disk
}

fn (mut m Memory) index_file(path string) {
	mut child := Path(path)
	for {
		parent := child.dir()
		if parent == '' { return }
		known := parent in m.directories
		m.directories[parent] << child.name()
		if known { return }
		child = parent
	}
}

pub fn (m &Memory) canonical(path Path) !Path {
	if target := m.aliases[path] {
		return target
	}
	if path in m.directories || path in m.contents {
		return path
	}
	return error_with_code('missing path: ${path}', os.error_code_noent)
}

pub fn (m &Memory) entries(directory Path) ![]string {
	if directory in m.failures {
		return error('unreadable directory: ${directory}')
	}
	names := m.directories[directory] or {
		return error('missing directory')
	}
	return names.clone()
}

pub fn (m &Memory) kind(path Path) !EntryKind {
	target := m.aliases[path] or { path }
	mut kind := match true {
		target in m.directories { EntryKind.directory }
		else { EntryKind.file }
	}
	if path in m.aliases {
		kind |= .link
	}
	return kind
}

pub fn (m &Memory) read(path Path) !string {
	if path in m.failures {
		return error('unreadable file: ${path}')
	}
	return m.contents[path] or { return error('missing file') }
}

pub fn Memory.selected(config &BuildConfig, names []string) ![]string {
	directories := {
		'/src': names
	}
	fs := Memory{ directories: directories }
	listing := DirectoryListing.read(fs, '/src')!
	files := listing.sources(config)!
	return files.map(Path.from_uri(it)!.name())
}
