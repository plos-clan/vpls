module host

import modules.stdio
import modules.vfs { Path }
import modules.task { Control }
import modules.formatting { DocumentFormatter, Document }
import modules.project { BuildConfig, Directory, Discovery }
import os
import rand
import runtime
import strings
import v.pref { host_arch }

@[noinit]
pub struct Toolchain {
pub:
	workspace Discovery
	formatter ?DocumentFormatter
}

pub fn Toolchain.system() !Toolchain {
	name := os.getenv_opt('VPLS_VEXE') or { 'v' }
	modules := os.getenv_opt('VMODULES') or {
		os.join_path_single(os.home_dir(), '.vmodules')
	}
	return Toolchain.load(name, os.getenv_opt('VLIB'), modules)
}

fn Toolchain.load(name string, vlib ?string, modules string) !Toolchain {
	compiler := Compiler.find(name)
	config := BuildConfig.from_platform(os.user_os(), host_arch())!
	mut roots := []Path{}
	mut implicit := []Directory{}
	if lib := Library.select(compiler, vlib) {
		roots << Disk.virtual(lib.root)
		if dir := lib.builtin {
			path := Disk{}.canonical(Disk.virtual(dir))!
			implicit << Directory{'builtin', path}
		}
	}
	for path in modules.split(os.path_delimiter) {
		root := os.expand_tilde_to_home(path)
		if root == '' || !os.is_dir(root) { continue }
		roots << Disk.virtual(root)
	}
	env := Discovery.new(Disk{}, config, roots)!
	workspace := Discovery{
		...env
		implicit: implicit
		workers:  int_min(runtime.nr_jobs(), runtime.nr_cpus())
	}
	formatter := if v := compiler { DocumentFormatter(v) } else { none }
	return Toolchain{workspace, formatter}
}

type Compiler = string

fn Compiler.find(name string) ?Compiler {
	entry := os.expand_tilde_to_home(name)
	path := os.find_abs_path_of_executable(entry) or { return none }
	if !os.is_file(path) || !os.is_executable(path) { return none }
	return Compiler(path)
}

fn (v Compiler) library() ?Library {
	mut path := string(v)
	mut links := map[string]bool{}
	for os.is_link(path) {
		dir := os.real_path(os.parent_dir(path))
		if local := Library.at(dir) { return local }
		if path in links { return none }
		links[path] = true
		path = os.readlink(path) or { break }
		if !os.is_abs_path(path) { path = os.join_path_single(dir, path) }
	}
	driver := Compiler(os.real_path(path))
	mut dir := os.parent_dir(driver)
	if local := Library.at(dir) { return local }
	if packaged := driver.packaged_library(dir) { return packaged }
	for dir != '' {
		if os.is_file(os.join_path_single(dir, 'v.mod')) { break }
		stop := os.join_path_single(dir, '.v.mod.stop')
		if os.exists(stop) { return none }
		dir = os.parent_dir(dir)
	}
	if dir == '' { return none }
	lib := Library.at(dir)?
	if lib.builtin == none { return none }
	return lib
}

fn (driver Compiler) packaged_library(dir string) ?Library {
	if os.file_name(dir) != 'bin' { return none }
	name := $if windows { 'v.exe' } $else { 'v' }
	entry := os.join_path_single(dir, name)
	if driver != entry && os.is_file(entry) {
		same := os.same_file(driver, entry) or { false }
		if !same { return none }
	}
	prefix := os.parent_dir(dir)
	if checkout := Library.at(prefix) { return checkout }
	return Library.at(os.join_path_single(prefix, 'lib'))
}

pub fn (v Compiler) format(document Document, control Control) !string {
	source := document.content
	if source.len == 0 { return source }
	local := Document.path(document.uri) or { return source }
	control.poll(0)!
	folder := os.join_path(os.temp_dir(), 'vpls-fmt-' + rand.uuid_v4())
	os.mkdir(folder, mode: 0o700)!
	defer { os.rmdir_all(folder) or {} }
	script := local.ends_with('.vsh')
	name := if script { os.file_name(local) } else { 'source.v' }
	path := os.join_path_single(folder, name)
	os.write_file(path, source)!
	mut environment := os.environ()
	environment.delete('VEXE')
	environment['VTMP'] = folder
	mut args := ['fmt', '-no-migrate-json2']
	if script { args << path }
	command := stdio.Command{
		program:     v
		args:        args
		environment: environment
		stdin_path:  if script { os.path_devnull } else { path }
	}
	mut output := strings.new_builder(source.len)
	command.run(control, output.write_string)!
	return output.str()
}

@[noinit]
struct Library {
	root    string
	builtin ?string
}

fn Library.select(compiler ?Compiler, override ?string) ?Library {
	if override == none { return compiler?.library() }
	return Library.open(os.expand_tilde_to_home(override))
}

fn Library.open(root string) ?Library {
	if root == '' || !os.is_dir(root) { return none }
	dir := os.join_path_single(root, 'builtin')
	builtin := if os.is_dir(dir) { dir } else { none }
	return Library{root, builtin}
}

fn Library.at(prefix string) ?Library {
	return Library.open(os.join_path_single(prefix, 'vlib'))
}
