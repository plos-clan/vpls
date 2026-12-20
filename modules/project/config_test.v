module project

import modules.testkit.io { Memory, TempDir }
import os
import v.pref { get_v_files_from_dir_for_target }

fn test_source_selection_matches_the_compiler() {
	dir := TempDir.create('selection')!
	defer { dir.remove() }
	names := [
		'common.v',
		'common_test.v',
		'ignored.vsh',
		'ignored.v.tmp',
		'backend.c.v',
		'backend.js.v',
		'backend.native.v',
		'backend.wasm.v',
		'api_linux._windows.v',
		'api_windows._linux.v',
		'api_plan9.v',
		'os_linux.c.v',
		'os_windows.v',
		'os_default.c.v',
		'os_darwin.v',
		'os_android.v',
		'os_termux.v',
		'os_ios.v',
		'family_default.v',
		'family_bsd.c.v',
		'unix_default.c.v',
		'unix_nix.v',
		'alias_default.v',
		'alias_win32.v',
		'alias_mac.c.v',
		'alias_emscripten.v',
		'cross_default.v',
		'cross_android_outside_termux.v',
		'wasm_default.v',
		'wasm_wasm32_emscripten.v',
		'cpu_default.v',
		'cpu_arm64.v',
		'cpu.aarch64.v',
		'cpu.amd64.v',
		'cpu.x86_64.v',
		'cpu.armv7l.v',
		'cpu.powerpc.v',
		'cpu.ppc.v',
		'cpu.rv32.v',
		'cpu.rv64.v',
		'feature_default.v',
		'feature_d_linux.v',
		'feature_d_windows.v',
		'feature_notd_windows.v',
		'js_default.v',
		'js_linux.js.v',
		'name_default.part_default.v',
		'name_default.part_linux.v',
	]
	for name in names { os.write_file(os.join_path(dir, name), '')! }
	targets := [
		BuildConfig.from_platform('linux', 'amd64')!,
		BuildConfig.from_platform('linux', 'arm64')!,
		BuildConfig.from_platform('windows', 'amd64')!,
		BuildConfig.from_platform('windows', 'arm64')!,
		BuildConfig.from_platform('macos', 'amd64')!,
		BuildConfig.from_platform('macos', 'arm64')!,
		BuildConfig.from_platform('freebsd', 'amd64')!,
		BuildConfig.from_platform('ios', 'arm64')!,
		BuildConfig.from_platform('termux', 'arm64')!,
		BuildConfig.from_platform('android', 'arm64')!,
		BuildConfig.from_platform('wasm32_emscripten', 'wasm32')!,
		BuildConfig.from_platform('plan9', 'arm32')!,
	]
	for config in targets {
		files := get_v_files_from_dir_for_target(dir, [], config.target)
		mut expected := files.map(os.file_name(it))
		expected.sort()
		actual := Memory.selected(config, names)!
		assert actual == expected, config.target.str()
	}
	assert names[0] == 'common.v'
}

fn test_selection_owns_its_results() {
	config := BuildConfig.from_platform('linux', 'amd64')!
	mut names := ['a_default.v']
	selected := Memory.selected(config, names)!
	names[0] = 'changed.v'
	names.clear()
	assert selected == ['a_default.v']
}

fn test_platform_configuration_validates_both_aliases() {
	names := ['item_linux.v', 'item_windows.v', 'item_amd64.v', 'item_arm64.v']
	native := BuildConfig.from_platform('linux', 'amd64')!
	expected := Memory.selected(native, names)!
	for machine in ['amd64', 'x86_64', 'x64'] {
		config := BuildConfig.from_platform('linux', machine)!
		assert Memory.selected(config, names)! == expected
	}
	for system in ['unknown', 'nix', 'bsd'] {
		_ := BuildConfig.from_platform(system, 'amd64') or { continue }
		assert false, system
	}
	if _ := BuildConfig.from_platform('linux', 'unknown') {
		assert false
	}
}

fn test_entry_selection_filters_kinds_before_default_overrides() {
	config := BuildConfig.from_platform('linux', 'amd64')!
	names := ['a_linux.v', 'a_default.v', 'link_linux.v', 'link_default.v']
	fs := Memory{
		directories: {
			'/src':           names
			'/src/a_linux.v': []string{}
		}
		aliases:     {
			'/src/link_linux.v': '/target.v'
		}
	}
	listing := DirectoryListing.read(fs, '/src')!
	expected := ['file:///src/a_default.v', 'file:///target.v']
	assert listing.sources(config)! == expected
}

fn test_runnables_follow_the_workspace_filesystem_and_target() {
	names := ['worker_linux_test.v', 'worker_windows_test.v', 'entry_default.v']
	mut disk := &Memory{}
	disk.directories['/src'] = names
	config := BuildConfig.from_platform('windows', 'amd64')!
	source := Discovery{ fs: disk, config: config }
	test := 'file:///src/worker_windows_test.v'
	fallback := 'file:///src/entry_default.v'
	assert source.run_file(test)!.mode == .test
	assert source.run_file(fallback)!.mode == .program
	if _ := source.run_file('file:///src/worker_linux_test.v') {
		assert false
	}
	disk.directories['/src'] << 'entry_windows.v'
	disk.aliases['/src/entry_windows.v'] = '/src/worker_windows_test.v'
	for uri in [test, fallback] {
		_ := source.run_file(uri) or { continue }
		assert false, uri
	}
}

fn test_file_target_combines_constraints_and_preserves_compatible_hosts() {
	host := BuildConfig.from_platform('windows', 'amd64')!
	linux := BuildConfig.from_platform('linux', 'amd64')!
	arm := BuildConfig.from_platform('linux', 'arm64')!
	mac := BuildConfig.from_platform('macos', 'arm64')!
	bsd := BuildConfig.from_platform('freebsd', 'amd64')!
	wasm := BuildConfig.from_platform('emscripten', 'wasm32')!
	expected := {
		'io_wasm32_emscripten.v': wasm
		'io_nix.c.v':             linux
		'io_bsd.v':               bsd
		'io_linux.arm64.c.v':     arm
		'io_linux_arm64.v':       arm
		'io.aarch64._linux.v':    arm
		'io_darwin_arm64.c.v':    mac
		'io_nix._linux_test.v':   linux
		'io_linux._windows.v':    host
		'io_notd_linux.v':        host
	}
	for file, target in expected {
		assert host.for_file(file) == target, file
	}
	assert mac.for_file('io_bsd.c.v') == mac
	assert mac.for_file('io_nix.c.v') == mac
}
