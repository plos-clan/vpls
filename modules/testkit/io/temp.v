module io

import net.urllib
import os
import rand

pub type TempDir = string

pub fn TempDir.create(label string) !TempDir {
	name := 'vpls_${label}_${rand.u64()}'
	path := os.join_path_single(os.temp_dir(), name)
	os.mkdir(path, mode: 0o700)!
	return TempDir(os.real_path(path))
}

pub fn (dir TempDir) uri() string {
	return urllib.URL{ scheme: 'file', path: dir }.str()
}

pub fn (dir TempDir) remove() {
	os.rmdir_all(dir) or { panic(err) }
}
