module project

import modules.ast { BuildGuard, RunMode }
import v.pref { Target }
import modules.vfs { Path }

const define_suffixes = ['_notd_', '_d_']!

pub type BuildConditions = map[string]bool

fn (mut c BuildConditions) evaluate(guard BuildGuard, target Target) ?bool {
	if guard == '' { return true }
	if active := c[guard] { return active }
	options := pref.Preferences{ target: target, vroot: '', vexe: '' }
	mut values := []bool{cap: guard.count(' ') + 1}
	mut end := guard.len
	for end > 0 {
		start := guard.substr_unsafe(0, end).last_index_u8(` `) + 1
		op := guard.substr_unsafe(start, end)
		end = start - 1
		if op !in ['!', '&&', '||'] {
			values << BuildConditions.flag(op, &options)?
			continue
		}
		if values.len == 0 { return none }
		left := values.pop()
		if op == '!' {
			values << !left
			continue
		}
		if values.len == 0 { return none }
		right := values.pop()
		values << if op == '&&' { left && right } else { left || right }
	}
	active := values.all(it)
	c[guard] = active
	return active
}

fn BuildConditions.flag(name string, options &pref.Preferences) ?bool {
	if name == ast.unresolved_guard { return none }
	if name.ends_with('?') {
		flag := name.substr_unsafe(0, name.len - 1)
		return pref.comptime_optional_flag_value(options, flag)
	}
	if name == 'true' || name == options.target.os { return true }
	return pref.comptime_flag_value(options, name)
}

@[noinit]
pub struct BuildConfig {
	target Target @[required]
}

pub fn BuildConfig.from_platform(system string, arch string) !BuildConfig {
	platform := pref.target_from(system, arch) or {
		if system != 'plan9' { return err }
		base := pref.target_from('linux', arch)!
		Target{ ...base, os: system }
	}
	return BuildConfig{platform}
}

fn (c BuildConfig) for_file(name string) BuildConfig {
	file := SourceFile.parse(name) or { return c }
	if file.matches(c) { return c }
	return file.target(c)
}

fn (c &BuildConfig) accepts(name string) bool {
	file := SourceFile.parse(name) or { return false }
	return !file.test && file.matches(c)
}

fn (c &BuildConfig) test_file(path string) bool {
	if !path.contains('_test.') { return false }
	return pref.is_test_file_for_platform(Path(path).name(), 'c', c.target)
}

fn (c &BuildConfig) overrides(suffix string) bool {
	system := c.target.os
	return match suffix {
		'nix' { system != 'windows' }
		'bsd' { system in ['freebsd', 'openbsd', 'netbsd', 'dragonfly'] }
		'darwin' { system == 'macos' }
		'android_outside_termux' { system == 'android' }
		'android' { system in ['android', 'termux'] }
		else { system != 'plan9' && suffix == system }
	}
}

@[noinit]
pub struct SourceFile {
	name   string
	family string
	is_c   bool
	test   bool
}

pub fn SourceFile.parse(name string) ?SourceFile {
	if !name.ends_with('.v') || name.ends_with('.js.v') { return none }
	test := Path(name).name().contains('_test.')
	if test && !pref.is_test_file_for_backend(name, 'c') { return none }
	stem := name.substr_unsafe(0, name.len - 2)
	dot := stem.last_index_u8(`.`)
	if dot < 0 { return SourceFile{name, stem, false, test} }
	suffix := stem.substr_unsafe(dot + 1, stem.len)
	backend := suffix in pref.known_backend_suffixes
	special := backend || suffix in pref.known_arch_names
	family := if special { stem.substr_unsafe(0, dot) } else { stem }
	return SourceFile{name, family, suffix == 'c', test}
}

pub fn (a SourceFile) compatible(b SourceFile, module_name string) bool {
	if a.name == b.name { return false }
	return a.family == b.family || module_name == 'builtin'
}

pub fn (a SourceFile) < (b SourceFile) bool {
	if a.is_c != b.is_c { return a.is_c }
	return a.name < b.name
}

fn (f &SourceFile) stem() string {
	if f.is_c { return f.family }
	return f.name.substr_unsafe(0, f.name.len - 2)
}

fn (f &SourceFile) matches(c &BuildConfig) bool {
	if f.test { return c.test_file(f.name) }
	if !f.stem().contains_any('_.') { return true }
	for marker in define_suffixes {
		if f.name.contains(marker) { return marker == '_notd_' }
	}
	return !pref.file_has_incompatible_target_suffix(f.name, c.target)
}

fn (f &SourceFile) default_base() ?string {
	stem := f.stem()
	suffix := '_default'
	if !stem.ends_with(suffix) { return none }
	return stem.substr_unsafe(0, stem.len - suffix.len)
}

fn (f &SourceFile) override_base(config &BuildConfig) ?string {
	if define_suffixes.any(f.name.contains(it)) { return none }
	stem := f.stem()
	for i, byte in stem {
		if byte != `_` { continue }
		suffix := stem.substr_unsafe(i + 1, stem.len)
		if config.overrides(suffix) { return stem.substr_unsafe(0, i) }
	}
	return none
}

fn (file SourceFile) target(c BuildConfig) BuildConfig {
	name := file.name
	mut system := c.target.os
	mut arch := c.target.arch
	mut start := 0
	for {
		end := name.index_after_('.', start + 1)
		if end < 0 { break }
		part := name.substr_unsafe(start, end)
		system, arch = file.infer(part, system, arch)
		start = end
	}
	next := BuildConfig.from_platform(system, arch) or { return c }
	return if file.matches(next) { next } else { c }
}

fn (f &SourceFile) infer(part string, host string,
	cpu string) (string, string) {
	mut arch := cpu
	mut end := part.len
	if f.test && part.ends_with('_test') { end -= 5 }
	for i in 0 .. end {
		if part[i] !in [`_`, `.`] { continue }
		name := part.substr_unsafe(i + 1, end)
		if name in pref.known_backend_suffixes { break }
		arch = pref.arch_from_string(name) or { continue }
		end = i
		break
	}
	for i in 0 .. end {
		if part[i] != `_` { continue }
		name := part.substr_unsafe(i + 1, end)
		system := SourceFile.system(name, host) or { continue }
		if system == 'wasm32_emscripten' { arch = 'wasm32' }
		return system, arch
	}
	return host, arch
}

fn SourceFile.system(name string, host string) ?string {
	if name == 'android' && host == 'termux' { return host }
	if name in ['nix', 'bsd'] && pref.os_is_target_of(host, name) {
		return host
	}
	return match name {
		'nix' { 'linux' }
		'bsd' { 'freebsd' }
		'android_outside_termux' { 'android' }
		else { pref.directive_target_os(name) }
	}
}

pub struct CompilerInvocation {
pub:
	cwd  string
	args []string
}

@[noinit]
pub struct RunFile {
	cwd  string
	file string
pub:
	mode RunMode
}

fn RunFile.new(fs FileSystem, path Path, mode RunMode) !RunFile {
	dir := path.dir()
	if fs is NativePaths {
		return RunFile{fs.native(dir)!, fs.native(path)!, mode}
	}
	return RunFile{dir, path, mode}
}

pub fn (f RunFile) invocation(name string) CompilerInvocation {
	args := match f.mode {
		.program { ['run', '.'] }
		.test { ['-run-only', name, f.file] }
	}
	return CompilerInvocation{f.cwd, args}
}
