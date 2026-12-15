module host

import os
import modules.testkit.io { TempDir }
import modules.task { Control }
import modules.formatting { Document }

fn test_library_and_compiler_are_independent_capabilities() {
	folder := TempDir.create('layers')!
	defer { folder.remove() }
	library := os.join_path_single(folder, 'library')
	builtin := os.join_path_single(library, 'builtin')
	modules := os.join_path_single(folder, 'modules')
	os.mkdir_all(builtin)!
	os.mkdir_all(os.join_path_single(modules, 'builtin'))!
	os.setenv('VMODULES', modules, true)
	for compiler in ['', @VEXE] {
		os.setenv('VPLS_VEXE', compiler, true)
		Library(library).verify(compiler != '')!
	}
}

fn (lib Library) verify(available bool) ! {
	for root in ['', string(lib)] {
		os.setenv('VLIB', root, true)
		tools := Toolchain.system()!
		assert (tools.formatter != none) == available
		implicit := tools.workspace.implicit
		assert (implicit.len == 1) == (root != '')
		if root == '' { continue }
		builtin := os.join_path_single(root, 'builtin')
		assert implicit[0].path == os.real_path(builtin)
	}
}

fn test_compiler_links_keep_the_selected_library_and_entry_point() {
	$if windows {
		return
	}
	folder := TempDir.create('links')!
	defer { folder.remove() }
	installed := os.join_path(folder, 'installed', 'v')
	library := os.join_path(os.dir(installed), 'vlib')
	os.mkdir_all(library)!
	script := [
		'#!/bin/sh',
		r'test -z "${VEXE+x}" || exit 1',
		r'test "$1 $2" = "fmt -no-migrate-json2" || exit 1',
		r'if test "$#" = 3; then',
		r'  test "$3" = "$VTMP/check.vsh" || exit 1',
		r'  cat "$3"',
		r'  exit',
		r'fi',
		r'test "$(cat)" = "module main" || exit 1',
		r'printf %s "$0"',
	]
	os.write_file(installed, script.join('\n') + '\n')!
	os.chmod(installed, 0o700)!
	entry := os.join_path(folder, 'selected', 'v')
	selected := os.join_path(os.dir(entry), 'vlib')
	os.mkdir_all(selected)!
	os.symlink(installed, entry)!
	alias := os.join_path_single(folder, 'v')
	os.symlink(os.join_path('selected', 'v'), alias)!
	driver := Compiler.find(alias)?
	assert string(driver) == alias
	assert driver.library()? == selected
	os.rmdir(selected)!
	assert driver.library()? == library
	input := Document{'untitled:driver', 'module main\n'}
	assert driver.format(input, Control{})! == alias
	shell := Document{'file:///check.vsh', 'println(42)'}
	assert driver.format(shell, Control{})! == shell.content
}

fn test_library_search_stays_within_the_compiler_installation() {
	folder := TempDir.create('layout')!
	defer { folder.remove() }
	packaged := os.join_path(folder, 'lib', 'vlib')
	checkout := os.join_path(folder, 'vlib')
	name := $if windows { 'v.exe' } $else { 'v' }
	bin := Compiler(os.join_path(folder, 'bin', name))
	tool := Compiler(os.join_path(folder, 'tools', name))
	os.mkdir_all(os.dir(bin))!
	os.mkdir_all(os.dir(tool))!
	os.write_file(bin, '')!
	os.write_file(tool, '')!
	os.mkdir_all(packaged)!
	assert bin.library()? == packaged
	other := Compiler(os.join_path(os.dir(bin), 'other'))
	os.write_file(other, '')!
	assert other.library() == none
	assert tool.library() == none
	os.mkdir_all(os.join_path_single(checkout, 'builtin'))!
	assert bin.library()? == checkout
	os.write_file(os.join_path_single(folder, 'v.mod'), 'Module {}')!
	assert tool.library()? == checkout
}
