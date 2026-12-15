module project

import os
import modules.testkit.io { Memory, TempDir }
import modules.vfs { Store }

fn test_workspace_capture_selection_install_and_refresh() {
	listing := {
		'/':    ['app', 'lib']
		'/app': ['main.v']
		'/lib': ['item_windows.v', 'item_linux.v', 'extra.v']
	}
	contents := {
		'/app/main.v':         'import lib\nfn f() lib.Item {}'
		'/lib/item_linux.v':   'pub struct Item {}'
		'/lib/item_windows.v': 'pub struct Other {}'
		'/lib/extra.v':        'pub struct Extra {}'
	}
	mut fs := Memory{ directories: listing, contents: contents }
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery.new(&fs, config, ['/'])!
	loaded := discovery.discover(directories: ['/app', '/lib'])!
	assert loaded.groups.len == 1
	mut store := &Store{}
	membership := Membership.load(mut store, loaded)!
	modules := membership.groups[0]
	assert modules.map(it.path.identity()) == ['/app', '/lib']
	assert modules[1].files.len == 2
	assert store.id('file:///lib/item_windows.v') == none
	app := store.id('file:///app/main.v')?
	lib := store.id('file:///lib/item_linux.v')?
	before := store.view(app)!
	assert before.revision == 1
	assert store.view(lib)!.revision == 1
	Membership.load(mut store, loaded)!
	assert store.view(app)! == before
	fs.contents['/lib/item_linux.v'] = 'pub struct Updated {}'
	fs.directories['/lib'] = ['item_linux.v']
	updated := discovery.discover(directories: ['/app', '/lib'])!
	Membership.load(mut store, updated)!
	assert store.view(app)!.text == before.text
	assert store.view(app)!.revision == 2
	assert store.view(lib)!.text.content == 'pub struct Updated {}'
	first := loaded.files['file:///lib/item_linux.v']!
	assert first.disk? == 'pub struct Item {}'
	extra := store.id('file:///lib/extra.v')?
	current := Membership.load(mut store, updated)!
	assert extra !in current.owners
	assert store.view(extra)!.text.content == 'pub struct Extra {}'
}

fn test_discovery_rejects_unreadable_and_invalid_directory_entries() {
	mut fs := Memory{
		directories: {
			'/lib': ['item.v']
		}
		contents:    {
			'/lib/item.v': 'struct Item {}'
		}
	}
	fs.directories['/'] = ['lib']
	config := BuildConfig.from_platform('linux', 'amd64')!
	fs.failures['/lib/item.v'] = true
	discovery := Discovery{ fs: &fs, config: config }
	if _ := discovery.discover(directories: ['/lib']) {
		assert false
	}
	fs.failures.clear()
	fs.directories['/lib'] = ['../item.v']
	if _ := discovery.discover(directories: ['/lib']) {
		assert false
	}
}

fn test_workspace_uris_escape_paths_and_invalid_text_is_atomic() {
	listing := {
		'/src #中': ['a %.v', 'b.v']
	}
	contents := {
		'/src #中/a %.v': 'struct Item {}'
		'/src #中/b.v':   'struct Valid {}'
	}
	mut fs := Memory{ directories: listing, contents: contents }
	fs.directories['/'] = fs.directories.keys().map(it.all_after_last('/'))
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery{ fs: &fs, config: config }
	loaded := discovery.discover(directories: ['/src #中'])!
	mut store := &Store{}
	membership := Membership.load(mut store, loaded)!
	uri := 'file:///src%20%23%E4%B8%AD/a%20%25.v'
	id := store.id(uri)?
	before := store.view(id)!
	fs.contents['/src #中/a %.v'] = 'struct Changed {}'
	fs.contents['/src #中/b.v'] = [u8(0xff)].bytestr()
	invalid := discovery.discover(directories: ['/src #中'])!
	if _ := Membership.load(mut store, invalid) {
		assert false
	}
	assert store.view(id)! == before
}

fn test_workspace_uri_conversion_preserves_escaped_paths() {
	cases := {
		'file:///a//b/../c':              '/a/c'
		'file:///a/.hidden/d.e-f_~':      '/a/.hidden/d.e-f_~'
		'file:///tmp/a%20b':              '/tmp/a b'
		'file://localhost/tmp/%E4%B8%AD': '/tmp/中'
		'file:///tmp/a%23b%25':           '/tmp/a#b%'
	}
	for uri, path in cases {
		assert LocalPath.from_uri(uri)! == path
	}
}

fn test_workspace_uri_rejects_remote_relative_and_invalid_paths() {
	cases := [
		'untitled:workspace',
		'https://host/project',
		'file://remote/project',
		'file:relative',
		'file:///tmp/%00',
		'file:///tmp/%zz',
		'file:///tmp?query=1',
		'file:///tmp#fragment',
	]
	for uri in cases {
		LocalPath.from_uri(uri) or { continue }
		assert false, uri
	}
}

fn test_source_roots_preserve_identity_after_deletion_through_aliases() {
	root := TempDir.create('roots')!
	defer { root.remove() }
	os.mkdir_all(root + '/actual dir')!
	os.symlink(root + '/actual dir', root + '/alias')!
	alias := LocalPath.uri(root + '/alias')!
	directory := DirectoryListing.read(Disk{}, LocalPath.from_uri(alias)!)!
	scope := SourceRoot(directory.path)
	config := BuildConfig.from_platform('linux', 'amd64')!
	resolver := Discovery.new(Disk{}, config, [])!
	uri := alias + '/missing%20file.v'
	canonical := LocalPath.canonical(uri, resolver)!
	assert scope.contains(LocalPath.from_uri(canonical)!)
	assert canonical == LocalPath.uri(root + '/actual dir/missing file.v')!
	os.write_file(root + '/actual dir/missing file.v', 'struct Item {}')!
	assert LocalPath.canonical(uri, resolver)! == canonical
	os.rm(root + '/actual dir/missing file.v')!
	assert LocalPath.canonical(uri, resolver)! == canonical
	hidden := LocalPath.canonical(alias + '/%2ehidden/file.v', resolver)!
	assert scope.contains(LocalPath.from_uri(hidden)!)
	assert !scope.contains(root + '/actual dir-sibling/file.v')
}

fn test_missing_relative_path_keeps_its_first_component() {
	name := 'vpls-missing-${os.getpid()}/file.v'
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery.new(Disk{}, config, [])!
	canonical := LocalPath.uri(env.resolve_path(name)!)!
	expected := os.join_path_single(os.real_path('.'), name)
	assert canonical == LocalPath.uri(expected)!
}

fn test_directory_identity_distinguishes_files_links_and_directory_cycles() {
	root := TempDir.create('entry')!
	defer { root.remove() }
	os.mkdir_all(root + '/src')!
	os.mkdir_all(root + '/other')!
	os.write_file(root + '/src/first.v', 'fn first() {}')!
	os.write_file(root + '/other/second.v', 'fn second() {}')!
	os.symlink(root + '/src', root + '/alias')!
	os.symlink(root + '/other/second.v', root + '/src/linked.v')!
	os.symlink('first.v', root + '/src/a.v')!
	os.symlink('linked.v', root + '/src/b.v')!
	os.symlink(root + '/other', root + '/src/folder.v')!
	os.symlink(root + '/src', root + '/src/again')!
	fs := Disk{}
	config := BuildConfig.from_platform('linux', 'amd64')!
	listing := DirectoryListing.read(fs, root + '/alias')!
	first := LocalPath.uri(root + '/src/first.v')!
	second := LocalPath.uri(root + '/other/second.v')!
	assert listing.sources(config)! == [first, second]
	file_link := EntryKind.file | .link
	directory_link := EntryKind.directory | .link
	assert fs.kind(root + '/src/linked.v')! == file_link
	assert fs.kind(root + '/src/folder.v')! == directory_link
	os.symlink(root + '/missing.v', root + '/src/broken.v')!
	changed := DirectoryListing.read(fs, root + '/alias')!
	assert changed.sources(config)! == [first, second]
}
