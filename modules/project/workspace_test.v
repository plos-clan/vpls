module project

import os
import modules.host { Disk }
import modules.testkit.io { Memory, TempDir }
import modules.vfs { Path, Store }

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
	fs.directories['/'] = fs.directories.keys().map(Path(it).name())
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

fn test_rename_projects_children_of_a_volume_root() {
	root := Path.from_uri('file:///C:/')!
	file := Path.from_uri('file:///C:/main.v')!
	scope := WorkspaceRoots.new({
		'file:///C:/': root
	})
	assert scope.paths.includes(file)
	mut moves := PathMapping{}
	moves[root] = '/D:/src'
	assert moves.project(file) == '/D:/src/main.v'
	assert moves.project('/D:/main.v') == '/D:/main.v'
}

fn test_source_roots_preserve_identity_after_deletion_through_aliases() {
	root := TempDir.create('roots')!
	defer { root.remove() }
	os.mkdir_all(root + '/actual dir')!
	os.symlink(root + '/actual dir', root + '/alias')!
	alias := root.uri() + '/alias'
	location := Path.from_uri(alias)!
	directory := DirectoryListing.read(Disk{}, location)!
	scope := directory.path
	config := BuildConfig.from_platform('linux', 'amd64')!
	resolver := Discovery.new(Disk{}, config, [])!
	uri := alias + '/missing%20file.v'
	canonical := Path.canonical(uri, resolver)!
	assert scope.encloses(Path.from_uri(canonical)!)
	file := root + '/actual dir/missing file.v'
	assert canonical == TempDir.file_uri(file)!
	os.write_file(file, 'struct Item {}')!
	assert Path.canonical(uri, resolver)! == canonical
	os.rm(file)!
	assert Path.canonical(uri, resolver)! == canonical
	hidden := Path.canonical(alias + '/%2ehidden/file.v', resolver)!
	assert scope.encloses(Path.from_uri(hidden)!)
	sibling := Disk.virtual(root + '/actual dir-sibling/file.v')
	assert !scope.encloses(sibling)
}

fn test_missing_relative_path_keeps_its_first_component() {
	name := 'vpls-missing-${os.getpid()}/file.v'
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery.new(Disk{}, config, [])!
	canonical := env.resolve_path(name)!.uri()!
	expected := os.join_path_single(os.real_path('.'), name)
	assert canonical == TempDir.file_uri(expected)!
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
	alias := Disk.virtual(root + '/alias')
	listing := DirectoryListing.read(fs, alias)!
	first := TempDir.file_uri(root + '/src/first.v')!
	second := TempDir.file_uri(root + '/other/second.v')!
	assert listing.sources(config)! == [first, second]
	file_link := EntryKind.file | .link
	directory_link := EntryKind.directory | .link
	assert fs.kind(Disk.virtual(root + '/src/linked.v'))! == file_link
	assert fs.kind(Disk.virtual(root + '/src/folder.v'))! == directory_link
	os.symlink(root + '/missing.v', root + '/src/broken.v')!
	changed := DirectoryListing.read(fs, alias)!
	assert changed.sources(config)! == [first, second]
}
