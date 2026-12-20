module host

import modules.vfs { Path }
import modules.project { EntryKind }
import os

fn Disk.from_mode(kind os.FileType) EntryKind {
	return match kind {
		.regular { EntryKind.file }
		.directory { .directory }
		else { .other }
	}
}

pub fn (d Disk) read(path Path) !string {
	if os.stat(path)!.get_filetype() != .regular {
		return error('expected a regular file: ${path}')
	}
	return os.read_file(path)
}

pub fn (d Disk) canonical(path Path) !Path {
	os.stat(path) or {
		return error_with_code('${path}: ${err.msg()}', err.code())
	}
	return Path(os.real_path(path))
}

pub fn (d Disk) kind(path Path) !EntryKind {
	metadata := os.lstat(path)!
	kind := metadata.get_filetype()
	if kind != .symbolic_link { return Disk.from_mode(kind) }
	target := os.stat(path) or { return EntryKind.link }
	return Disk.from_mode(target.get_filetype()) | .link
}
