module host

import modules.testkit.io { TempDir }
import modules.vfs { Path }
import os

fn test_replacing_a_file_keeps_its_virtual_identity() {
	root := TempDir.create('disk #中')!
	defer { root.remove() }
	file := os.join_path_single(root, 'source.v')
	disk := Disk{}
	path := Disk.virtual(file)
	assert disk.native(path)! == file
	assert Path.from_uri(TempDir.file_uri(file)!)! == path
	for content in ['longer\r\n', '中', '', 'changed'] {
		temp := file + '.tmp'
		os.write_file(temp, content)!
		os.rename(temp, file)!
		assert disk.canonical(path)! == path
		assert disk.read(path)! == content
	}
	assert os.ls(root)! == ['source.v']
}

fn test_disk_resolves_existing_names_without_folding_case() {
	root := TempDir.create('Mixed case')!
	defer { root.remove() }
	dir := os.join_path_single(root, 'Modules')
	os.mkdir(dir)!
	name := os.join_path_single(dir, 'Thing.v')
	other := os.join_path(root, 'modules', 'thing.v')
	os.write_file(name, 'module thing')!
	disk := Disk{}
	path := Disk.virtual(name)
	assert disk.canonical(path)! == path
	if os.exists(other) {
		assert disk.canonical(Disk.virtual(other))! == path
		return
	}
	os.mkdir_all(os.dir(other))!
	os.write_file(other, 'module other')!
	assert disk.canonical(Disk.virtual(other))! != path
}
