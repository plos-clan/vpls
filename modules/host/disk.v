module host

import modules.vfs { Path }
import os

pub struct Disk {}

pub fn Disk.virtual(path string) Path {
	slashes := os.to_slash(path)
	drive := os.volume_name(path)
	if drive == '' { return Path(slashes) }
	if !drive[0].is_capital() {
		return Path('/' + drive.to_upper_ascii() + slashes[drive.len..])
	}
	return Path('/' + slashes)
}

pub fn (d Disk) entries(directory Path) ![]string {
	return os.ls(d.native(directory)!)
}

pub fn (d Disk) native(path Path) !string {
	if path.contains_u8(0) { return error('invalid path') }
	$if windows {
		if path.contains_u8(`\\`) { return error('invalid separator') }
		colon := path.last_index_u8(`:`)
		root := path.root_len()
		if root == 0 && colon < 0 { return os.from_slash(path) }
		if root <= 1 || colon != 2 { return error('invalid drive path') }
		return os.from_slash(path.substr_unsafe(1, path.len))
	}
	return path
}
