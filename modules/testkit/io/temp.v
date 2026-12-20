module io

import modules.project { WorkspaceRoots }
import modules.host { Disk }
import modules.vfs { Path }
import os
import rand

pub type TempDir = string

pub fn TempDir.create(label string) !TempDir {
	name := 'vpls_${label}_${rand.u64()}'
	path := os.join_path_single(os.temp_dir(), name)
	os.mkdir(path, mode: 0o700)!
	disk := Disk{}
	root := disk.canonical(Disk.virtual(path)) or {
		os.rmdir(path) or {}
		return err
	}
	return TempDir(disk.native(root)!)
}

pub fn TempDir.folders(paths []string) !WorkspaceRoots {
	disk := Disk{}
	mut roots := map[string]Path{}
	for name in paths {
		path := Disk.virtual(name)
		roots[path.uri()!] = disk.canonical(path)!
	}
	return WorkspaceRoots.new(roots)
}

pub fn (dir TempDir) uri() string {
	return TempDir.file_uri(dir) or { panic(err) }
}

pub fn (dir TempDir) remove() {
	os.rmdir_all(dir) or { panic(err) }
}

pub fn TempDir.file_uri(path string) !string {
	return Disk.virtual(path).uri()
}

pub fn TempDir.file_path(uri string) !string {
	return Disk{}.native(Path.from_uri(uri)!)
}
