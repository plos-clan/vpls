module main

import modules.host { Disk }
import modules.analysis { Files }
import modules.project {
	BuildConfig,
	Membership,
	Discovery,
}
import modules.testkit.semantic { ProjectModel }
import modules.vfs { Store }

fn Campaign.discovery_corpus(args []string) ! {
	if args.len < 1 {
		return error('expected entry directory and optional search roots')
	}
	path := Disk{}.canonical(Disk.virtual(args[0]))!
	config := BuildConfig.from_platform('linux', 'amd64')!
	roots := args[1..].map(Disk.virtual(it))
	discovery := Discovery.new(Disk{}, config, roots)!
	workspace := discovery.discover(directories: [path])!
	mut store := &Store{}
	membership := Membership.load(mut store, workspace)!
	mut files := Files.new(store)
	mut links, mut count := 0, 0
	for modules in membership.groups {
		snapshot := files.snapshot(modules, none)!
		model := ProjectModel{snapshot}
		Membership.load(mut store, workspace)!
		links += Campaign.verify_group(model, store, modules)!
		count += modules.len
	}
	total := membership.owners.len
	println('modules=${count}; files=${total}; links=${links}')
}

fn Campaign.verify_group(model ProjectModel, store &Store,
	modules project.ModuleInputs) !int {
	mut links := 0
	for input in modules {
		resolved := input.path as &project.ResolvedModule
		println('${resolved.targets}')
		links += model.verify_files(store, input.files)!
	}
	return links
}
