module main

import modules.host { Disk }
import modules.analysis { Files }
import modules.project {
	BuildConfig,
	Module,
	Membership,
	Discovery,
}
import modules.testkit.semantic { ProjectModel }
import modules.vfs { FileId, Path, Store }
import os

fn Campaign.workspace_corpus(directory string) ! {
	mut parents := map[Path]bool{}
	for path in os.walk_ext(directory, '.v') {
		parents[Disk.virtual(os.parent_dir(path))] = true
	}
	if parents.len == 0 {
		return error('corpus contains no V sources')
	}
	mut paths := parents.keys()
	paths.sort()
	config := BuildConfig.from_platform('linux', 'amd64')!
	mut files := 0
	mut links := 0
	for path in paths {
		count, found := Campaign.check_module(path, config)!
		files += count
		links += found
		println('directory\t${path}\t${count}\t${found}')
	}
	println('directories=${paths.len}; files=${files}; links=${links}')
}

fn Campaign.check_module(path Path, config BuildConfig) !(int, int) {
	fs := Disk{}
	discovery := Discovery{ fs: fs, config: config }
	loaded := discovery.discover(directories: [fs.canonical(path)!])!
	mut store := &Store{}
	membership := Membership.load(mut store, loaded)!
	files := membership.groups[0][0].files
	if files.len == 0 { return 0, 0 }
	view := store.view(files[0])!
	mut registry := Files.new(store)
	input := Module[FileId]{'corpus', files}
	snapshot := registry.snapshot([input], none)!
	model := ProjectModel{snapshot}
	links := model.verify_files(store, files)!
	Membership.load(mut store, loaded)!
	assert store.view(view.id)! == view
	return files.len, links
}
