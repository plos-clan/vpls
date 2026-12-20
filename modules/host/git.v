module host

import modules.stdio
import modules.vfs { Path }
import os
import strings
import modules.task { Control }

pub fn (d Disk) source_dirs(root Path, control Control) ?[]Path {
	path := d.native(root) or { return none }
	git := os.find_abs_path_of_executable('git') or { return none }
	mut args := ['-C', path, '-c', 'core.fsmonitor=false']
	args << ['ls-files', '-co', '--exclude-standard', '-z']
	args << ['--', '*.v', 'v.mod']
	command := stdio.Command{ program: git, args: args }
	mut found := GitDirectories{}
	command.run(control, found.collect) or { return none }
	if found.pending.len > 0 || found.dirs.len == 0 { return none }
	return found.dirs.keys()
}

struct GitDirectories {
mut:
	dirs    map[Path]bool
	pending strings.Builder
}

fn (mut found GitDirectories) collect(chunk string) {
	mut rest := chunk
	for rest.len > 0 {
		end := rest.index_u8(0)
		if end < 0 { break }
		found.include(rest.substr_unsafe(0, end))
		rest = rest.substr_unsafe(end + 1, rest.len)
	}
	if rest.len > 0 { found.pending.write_string(rest) }
}

fn (mut found GitDirectories) include(suffix string) {
	mut file := suffix
	if found.pending.len > 0 {
		found.pending.write_string(suffix)
		file = found.pending.str()
	}
	slash := file.last_index_u8(`/`)
	dir := file.substr_unsafe(0, int_max(0, slash))
	found.dirs[Path(dir)] = true
}
