module project

import modules.testkit.io { Memory }
import modules.vfs { Path, FileId, Store }
import modules.parser { EntryPoint }
import modules.ast { ImportSummary }
import modules.task { Control }

struct CachedSource {
	id      FileId
	content string
	imports &ImportSummary
}

fn (s CachedSource) summary(id ?FileId, content string) ?&ImportSummary {
	if id? != s.id || content != s.content {
		return none
	}
	return s.imports
}

fn test_import_inputs_are_snapshots_and_missing_directories_are_rechecked() {
	mut fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	uri := 'file:///app/main.v'
	text := 'import missing'
	fs.contents['/app/main.v'] = text
	parsed := EntryPoint.declarations.source(text)!
	summary := ImportSummary.read(parsed.tree.root())
	mut store := &Store{}
	id := store.set_disk(uri, text)!
	cache := CachedSource{id, text, summary}
	inputs := SourceInputs{ cache: cache, store: store }
	env := Discovery.new(&fs, config, ['/stdlib'])!
	missing := env.discover(sources: inputs, directories: ['/app'])!
	assert missing.files[uri]!.syntax == none
	assert module_imports(missing, '/app') == {}
	fs.directories['/app'] << 'missing'
	fs.directories['/app/missing'] = ['item.v']
	fs.contents['/app/missing/item.v'] = 'pub struct Found {}'
	created := env.discover(sources: inputs, directories: ['/app'])!
	assert module_imports(created, '/app') == {
		'missing': '/app/missing'
	}
	fs.contents['/app/main.v'] = 'import local'
	retained := env.discover(sources: inputs, directories: ['/app'])!
	assert retained.files[uri]!.disk? == text
	changed := env.discover(directories: ['/app'])!
	assert module_imports(changed, '/app') == {
		'local': '/app/local'
	}
	assert module_imports(missing, '/app') == {}
}

const discovered_module_paths = [
	'/app',
	'/app/local',
	'/app/dep',
	'/stdlib/net/http',
]

fn discovery_files() Memory {
	listing := {
		'/app':             ['v.mod', 'main.v', 'local', 'dep']
		'/app/local':       ['a.v']
		'/app/dep':         ['local.v']
		'/stdlib':          ['dep', 'net']
		'/stdlib/dep':      ['unused.v']
		'/stdlib/net':      ['http']
		'/stdlib/net/http': ['http.v']
	}
	contents := {
		'/app/v.mod':              "Module { name: 'app' }"
		'/app/main.v':             'module main\nimport local\nimport missing'
		'/app/local/a.v':          'module local\nimport dep\nimport net.http'
		'/app/dep/local.v':        'import local\npub struct Item {}'
		'/stdlib/net/http/http.v': 'module http\nimport dep'
	}
	return Memory{ directories: listing, contents: contents }
}

fn test_discovery_follows_imports_cycles_precedence_and_missing_edges() {
	fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery.new(fs, config, ['/stdlib'])!
	workspace := discovery.discover(directories: [entry])!
	expected := discovered_module_paths
	assert workspace.groups[0].map(it.path.identity()) == expected
	assert module_imports(workspace, '/app') == {
		'local': '/app/local'
	}
	assert module_imports(workspace, '/app/local') == {
		'dep':      '/app/dep'
		'net.http': '/stdlib/net/http'
	}
	mut store := &Store{}
	installed := Membership.load(mut store, workspace)!
	assert installed.groups[0].map(it.path.identity()) == expected
	assert installed.owners.len == 4
	assert store.id('file:///stdlib/dep/unused.v') == none
	before := store.view(installed.groups[0][0].files[0])!
	repeated := discovery.discover(directories: [entry])!
	assert Membership.load(mut store, repeated)! == installed
	assert store.view(before.id)! == before
}

fn test_discovery_only_reads_selected_files_and_retains_conditional_edges() {
	mut fs := discovery_files()
	fs.directories['/app'] << 'excluded_windows.v'
	fs.contents['/app/main.v'] = '$if linux { import dep } ' +
		'$else { import local }\nimport net.\nfn f() { broken }'
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery.new(&fs, config, ['/stdlib'])!
	workspace := discovery.discover(directories: [entry])!
	assert workspace.groups[0].len == 4
	assert module_imports(workspace, '/app') == {
		'dep':   '/app/dep'
		'local': '/app/local'
	}
	assert module_imports(workspace, '/app/dep') == {
		'local': '/app/local'
	}
	assert 'file:///app/excluded_windows.v' !in workspace.files
}

fn test_discovery_keeps_contextual_imports_and_canonical_aliases() {
	mut fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	fs.directories['/app/local'] << 'dep'
	fs.directories['/app/local/dep'] = ['other.v']
	fs.contents['/app/local/dep/other.v'] = 'import local'
	discovery := Discovery.new(&fs, config, ['/stdlib'])!
	local := discovery.discover(directories: [entry])!
	assert module_imports(local, '/app/local')['dep'] == '/app/local/dep'
	assert module_imports(local, '/stdlib/net/http')['dep'] == '/app/dep'
	fs.directories['/app/local'] = ['a.v']
	fs.aliases['/app/dep'] = '/app/local'
	alias := discovery.discover(directories: [entry])!
	assert alias.groups[0].len == 3
	assert module_imports(alias, '/app/local')['dep'] == '/app/local'
	fs.aliases.clear()
	fs.failures['/app/dep/local.v'] = true
	if _ := discovery.discover(directories: [entry]) {
		assert false
	}
}

fn test_discovery_refresh_rechecks_missing_imports_and_replaces_membership() {
	mut fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery.new(&fs, config, ['/stdlib'])!
	first := discovery.discover(directories: [entry])!
	mut store := &Store{}
	membership := Membership.load(mut store, first)!
	fs.contents['/app/main.v'] = 'import missing'
	fs.directories['/app'] << 'missing'
	fs.directories['/app/missing'] = ['new.v']
	fs.contents['/app/missing/new.v'] = 'pub struct New {}'
	second := discovery.discover(directories: [entry])!
	installed := Membership.load(mut store, second)!
	paths := installed.groups[0].map(it.path.identity())
	assert paths == ['/app', '/app/missing']
	assert module_imports(second, '/app') == {
		'missing': '/app/missing'
	}
	old := store.id('file:///app/local/a.v')?
	assert old !in installed.owners
	assert old in membership.owners
	assert module_imports(first, '/app') == {
		'local': '/app/local'
	}
}

fn test_discovery_long_import_chain_uses_a_work_queue() {
	mut fs := Memory{}
	mut names := ['v.mod']
	fs.contents['/app/v.mod'] = 'Module {}'
	for index in 0 .. 1000 {
		name := 'm${index}'
		names << name
		fs.directories['/app/' + name] = ['item.v']
		fs.contents['/app/${name}/item.v'] = 'import m${index + 1}'
	}
	fs.directories['/app'] = names
	entry := '/app/m0'
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery{ fs: &fs, config: config }
	workspace := discovery.discover(directories: [entry])!
	assert workspace.groups[0].len == 1000
	assert module_imports(workspace, '/app/m999') == {}
}

fn test_discovery_skips_file_shadows_and_directories_named_like_sources() {
	mut fs := discovery_files()
	fs.directories['/app'] << 'net'
	fs.contents['/app/net'] = 'executable'
	fs.directories['/app'] << 'nested.v'
	fs.directories['/app'] << 'item_linux.v'
	fs.directories['/app/item_linux.v'] = []string{}
	fs.directories['/app'] << 'item_default.v'
	fs.contents['/app/item_default.v'] = 'struct Fallback {}'
	fs.directories['/app/nested.v'] = ['hidden.v']
	fs.contents['/app/nested.v/hidden.v'] = 'import nonexistent'
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery.new(&fs, config, ['/stdlib'])!
	workspace := discovery.discover(directories: [entry])!
	paths := workspace.groups[0].map(it.path.identity())
	assert paths.len == 4
	assert !paths.any(it.ends_with('/nonexistent'))
	assert workspace.files.len == 5
	assert 'file:///app/item_default.v' in workspace.files
}

fn test_discovery_preserves_missing_and_resolved_import_contexts() {
	mut fs := discovery_files()
	fs.contents['/app/main.v'] = 'import unknown\nimport local'
	fs.contents['/app/local/a.v'] = 'import unknown'
	fs.directories['/app/local'] << 'unknown'
	fs.directories['/app/local/unknown'] = ['item.v']
	fs.contents['/app/local/unknown/item.v'] = 'pub struct Item {}'
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery{ fs: &fs, config: config }
	workspace := discovery.discover(directories: [entry])!
	assert module_imports(workspace, '/app') == {
		'local': '/app/local'
	}
	assert module_imports(workspace, '/app/local') == {
		'unknown': '/app/local/unknown'
	}
}

fn test_discovery_preserves_explicit_root_order_and_rejects_failed_lookup() {
	mut fs := discovery_files()
	fs.contents['/app/main.v'] = 'import remote'
	fs.directories['/first'] = ['remote']
	fs.directories['/first/remote'] = ['item.v']
	fs.contents['/first/remote/item.v'] = 'pub struct First {}'
	fs.directories['/second'] = ['remote']
	fs.directories['/second/remote'] = ['item.v']
	fs.contents['/second/remote/item.v'] = 'pub struct Second {}'
	mut roots := ['/first', '/second']
	config := BuildConfig.from_platform('linux', 'amd64')!
	entry := '/app'
	discovery := Discovery.new(&fs, config, roots)!
	roots[0] = '/second'
	workspace := discovery.discover(directories: [entry])!
	assert 'file:///first/remote/item.v' in workspace.files
	assert 'file:///second/remote/item.v' !in workspace.files
	fs.failures['/first'] = true
	if _ := discovery.discover(directories: [entry]) {
		assert false
	}
}

fn test_workspace_group_install_is_atomic_and_keeps_shared_dependencies() {
	mut fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	fs.contents['/stdlib/dep/unused.v'] = 'pub struct Dependency {}'
	fs.directories['/other'] = ['v.mod', 'item.v']
	fs.contents['/other/v.mod'] = 'Module {}'
	fs.contents['/other/item.v'] = 'import net.http\npub struct Other {}'
	discovery := Discovery.new(&fs, config, ['/stdlib'])!
	roots := ['/app', '/other']
	both := discovery.discover(directories: roots)!
	second := discovery.discover(directories: ['/other'])!
	mut store := &Store{}
	memberships := Membership.load(mut store, both)!
	shared := store.id('file:///stdlib/net/http/http.v')?
	one := store.id('file:///app/main.v')?
	two := store.id('file:///other/item.v')?
	for id in [one, two] {
		scope := memberships.owners[id]
		modules := memberships.groups[scope.context]
		assert modules.any(shared in it.files)
	}
	shared_scope := memberships.owners[shared]
	first_scope := memberships.owners[one]
	assert shared_scope.context == first_scope.context
	assert !memberships.same_module(shared, one)
	assert memberships.owners[one] != memberships.owners[two]
	before := store.view(shared)!
	assert before.revision == 1
	fs.contents['/other/item.v'] = u8(255).ascii_str()
	broken := discovery.discover(directories: roots)!
	if _ := Membership.load(mut store, broken) {
		assert false
	}
	assert store.view(shared)! == before
	Membership.load(mut store, second)!
	assert store.view(shared)!.text == before.text
	removed := store.id('file:///app/main.v')?
	assert removed in memberships.owners
	assert removed !in Membership.load(mut store, second)!.owners
}

fn test_discovery_resolves_siblings_and_the_package_directory_name() {
	listing := {
		'/app':            ['v.mod', 'nested', 'lib']
		'/app/nested':     ['one', 'two']
		'/app/nested/one': ['main.v']
		'/app/nested/two': ['item.v']
		'/app/lib':        ['item.v']
	}
	contents := {
		'/app/v.mod':             "Module { name: 'metadata' }"
		'/app/nested/one/main.v': 'import two\nimport app.lib'
		'/app/nested/two/item.v': 'pub struct Nearby {}'
		'/app/lib/item.v':        'pub struct Shared {}'
	}
	mut fs := Memory{ directories: listing, contents: contents }
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery{ fs: &fs, config: config }
	workspace := discovery.discover(directories: ['/app/nested/one'])!
	assert module_imports(workspace, '/app/nested/one') == {
		'app.lib': '/app/lib'
		'two':     '/app/nested/two'
	}
	fs.directories['/app/nested/one'] << '.v.mod.stop'
	blocked := discovery.discover(directories: ['/app/nested/one'])!
	assert module_imports(blocked, '/app/nested/one') == {}
}

fn test_discovery_uses_captured_text_and_preserves_overlay_precedence() {
	mut fs := discovery_files()
	config := BuildConfig.from_platform('linux', 'amd64')!
	uri := 'file:///app/main.v'
	captured := 'module main
import local'
	overlay := 'module main
import missing'
	fs.failures['/app/main.v'] = true
	mut store := &Store{}
	store.set_disk(uri, captured)!
	store.open(uri, 1, overlay)!
	inputs := SourceInputs{ store: store, overlays: store.overlays() }
	env := Discovery.new(&fs, config, ['/stdlib'])!
	workspace := env.discover(sources: inputs, directories: ['/app'])!
	assert workspace.files[uri]!.disk? == captured
	assert module_imports(workspace, '/app') == {}
}

@[heap]
struct DirectoryReads {
	indexed_paths []Path
mut:
	indexed   []Path
	counts    map[string]int
	kinds     map[string]int
	canonical map[string]int
	files     map[string]int
}

struct CountedDirectories {
	FileSystem
	reads &DirectoryReads
}

fn (f CountedDirectories) canonical(path Path) !Path {
	mut reads := f.reads
	reads.canonical[path]++
	return f.FileSystem.canonical(path)
}

fn (f CountedDirectories) entries(path Path) ![]string {
	mut reads := f.reads
	reads.counts[path]++
	return f.FileSystem.entries(path)
}

fn (f CountedDirectories) kind(path Path) !EntryKind {
	mut reads := f.reads
	reads.kinds[path]++
	return f.FileSystem.kind(path)
}

fn (f CountedDirectories) read(path Path) !string {
	mut reads := f.reads
	reads.files[path]++
	return f.FileSystem.read(path)
}

fn (f CountedDirectories) source_dirs(root Path, _ Control) ?[]Path {
	mut reads := f.reads
	reads.indexed << root
	if f.reads.indexed_paths.len > 0 { return f.reads.indexed_paths }
	return none
}

fn test_directory_index_is_only_consulted_for_descendants() {
	fs := CountedDirectories{discovery_files(), &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery{ fs: fs, config: config }
	mut capture := Capture.open(env, WorkspaceInputs{}, .partial)!
	leaf := capture.tree.source_dirs('/app/local', .imports)!
	assert leaf == ['']
	assert fs.reads.indexed.len == 0
	dirs := capture.tree.source_dirs('/app', .imports)!
	assert dirs.sorted() == ['', 'dep', 'local']
	assert fs.reads.indexed == ['/app']
}

fn test_discovery_shares_sources_without_sharing_import_contexts() {
	listing := {
		'/one':           ['v.mod', 'main.v', 'dep']
		'/two':           ['v.mod', 'main.v', 'dep']
		'/one/dep':       ['item.v']
		'/two/dep':       ['item.v']
		'/stdlib':        ['shared']
		'/stdlib/shared': ['item.v']
	}
	contents := {
		'/one/v.mod':            'Module {}'
		'/two/v.mod':            'Module {}'
		'/one/main.v':           'import shared'
		'/two/main.v':           'import shared'
		'/one/dep/item.v':       'pub struct One {}'
		'/two/dep/item.v':       'pub struct Two {}'
		'/stdlib/shared/item.v': 'import dep'
	}
	memory := Memory{ directories: listing, contents: contents }
	fs := CountedDirectories{memory, &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	input := Discovery.new(fs, config, ['/stdlib'])!
	uris := ['file:///one/main.v', 'file:///two/main.v']
	workspace := input.discover(files: uris)!
	assert workspace.groups.len == 2
	uri := 'file:///stdlib/shared/item.v'
	parsed := workspace.files[uri]!.syntax?
	shared_source := contents['/stdlib/shared/item.v']
	expected := EntryPoint.declarations.source(shared_source)!
	assert parsed.tree.root().same_syntax(expected.tree.root())
	for group in workspace.groups {
		root := group[0].path.identity()
		shared := group.filter(it.path.identity() == '/stdlib/shared')[0]
		assert shared.files == [uri]
		targets := (shared.path as &ResolvedModule).targets
		assert targets == [Directory{'dep', root + '/dep'}]
	}
	assert fs.reads.files.len == contents.len
	for path, count in fs.reads.files {
		assert count == 1, path
	}
}

fn test_shared_import_paths_are_probed_once_per_capture() {
	mut memory := discovery_files()
	memory.contents['/app/local/a.v'] = 'import net.http'
	memory.contents['/app/main.v'] = 'import local\nimport net.http'
	observed := CountedDirectories{memory, &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery.new(observed, config, ['/stdlib'])!
	for pass in 1 .. 3 {
		workspace := env.discover(directories: ['/app'])!
		targets := module_imports(workspace, '/app/local')
		assert targets['net.http'] == '/stdlib/net/http'
		assert observed.reads.canonical['/stdlib'] == 1
		assert observed.reads.kinds['/stdlib/net'] == pass
		for path, count in observed.reads.counts {
			assert count == pass, path
		}
	}
}

fn test_each_discovery_owns_a_fresh_directory_snapshot() {
	mut memory := discovery_files()
	observed := CountedDirectories{memory, &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	first := Discovery.new(observed, config, ['/stdlib'])!
	workspace := first.discover(directories: ['/app'])!
	paths := workspace.groups[0].map(it.path.identity())
	assert paths == discovered_module_paths
	for path, count in observed.reads.counts {
		assert count == 1, path
	}
	memory.directories['/app'] << 'new.v'
	memory.contents['/app/new.v'] = 'fn added() {}'
	second := Discovery.new(&memory, config, ['/stdlib'])!
	updated := second.discover(directories: ['/app'])!
	assert 'file:///app/new.v' !in workspace.files
	assert updated.files['file:///app/new.v']!.disk? == 'fn added() {}'
}

fn test_directory_sources_resolve_only_aliases_below_canonical_parents() {
	directories := {
		'/root':   ['first.v', 'linked.v', 'folder.v']
		'/folder': []string{}
	}
	contents := {
		'/root/first.v': 'fn first() {}'
		'/second.v':     'fn second() {}'
	}
	aliases := {
		'/alias':         '/root'
		'/root/linked.v': '/second.v'
		'/root/folder.v': '/folder'
	}
	memory := Memory{
		directories: directories
		contents:    contents
		aliases:     aliases
	}
	fs := CountedDirectories{memory, &DirectoryReads{}}
	listing := DirectoryListing.read(fs, '/alias')!
	config := BuildConfig.from_platform('linux', 'amd64')!
	expected := ['file:///root/first.v', 'file:///second.v']
	assert listing.sources(config)! == expected
	assert listing.path == '/root'
	assert fs.reads.canonical == {
		'/alias':         1
		'/root/linked.v': 1
	}
}

fn test_discovery_routes_overlays_to_their_own_directory_once() {
	directories := {
		'/app':     ['v.mod', 'main.v', 'dep']
		'/app/dep': ['item.v']
	}
	contents := {
		'/app/v.mod':      'Module {}'
		'/app/main.v':     'fn main() {}'
		'/app/dep/item.v': 'pub fn item() {}'
	}
	overlays := {
		'file:///app/main.v':        'import dep\nfn main() {}'
		'file:///app/scratch.v':     'import dep\nfn scratch() {}'
		'file:///unrelated/other.v': 'import missing'
		'untitled:scratch':          'import missing'
	}
	fs := Memory{ directories: directories, contents: contents }
	config := BuildConfig.from_platform('linux', 'amd64')!
	mut store := &Store{}
	for uri, content in overlays { store.open(uri, 1, content)! }
	inputs := SourceInputs{ store: store, overlays: store.overlays() }
	env := Discovery{ fs: fs, config: config }
	loaded := env.discover(sources: inputs, directories: ['/app'])!
	expected := ['file:///app/main.v', 'file:///app/scratch.v']
	assert loaded.groups[0].len == 2
	assert loaded.groups[0][0].files.sorted() == expected
	assert loaded.groups[0][1].files == ['file:///app/dep/item.v']
	main := loaded.files[expected[0]]!
	assert main.disk? == contents['/app/main.v']
	assert loaded.files['file:///app/scratch.v']!.disk == none
}

fn module_imports(workspace Workspace, directory string) map[string]string {
	assert workspace.groups.len == 1
	modules := workspace.groups[0]
	for input in modules {
		if input.path.identity() != directory { continue }
		resolved := input.path as &ResolvedModule
		mut targets := map[string]string{}
		for target in resolved.targets {
			targets[target.module_path] = target.path
		}
		return targets
	}
	panic('missing module ${directory}')
}

fn test_alias_and_canonical_roots_share_one_module() {
	mut fs := discovery_files()
	fs.aliases['/alias'] = '/app'
	config := BuildConfig.from_platform('linux', 'amd64')!
	input := Discovery.new(&fs, config, ['/app'])!
	files := ['file:///alias/main.v', 'file:///app/main.v']
	loaded := input.discover(files: files)!.groups
	assert loaded.len == 1
	roots := loaded[0].map(it.path.identity())
	assert roots.count(it == '/app') == 1
}

fn test_manifest_subdirs_share_sources_across_entry_points() {
	directories := {
		'/app':                      ['v.mod', 'main.v', 'lib']
		'/app/lib':                  ['v.mod', 'src']
		'/app/lib/src':              ['v.mod', 'parts', 'base.v']
		'/app/lib/src/parts':        ['more', 'nested', 'link.v']
		'/app/lib/src/parts/more':   ['method.v']
		'/app/lib/src/parts/nested': ['v.mod', 'other.v']
	}
	manifest := "Module { subdirs: ['parts', 'parts/more'] }"
	contents := {
		'/app/v.mod':                        'Module {}'
		'/app/main.v':                       'import lib'
		'/app/lib/v.mod':                    "Module { base_url: 'src' }"
		'/app/lib/src/v.mod':                manifest
		'/app/lib/src/base.v':               'module lib'
		'/app/lib/src/parts/more/method.v':  'module lib'
		'/app/lib/src/parts/nested/v.mod':   'Module {}'
		'/app/lib/src/parts/nested/other.v': 'module nested'
	}
	aliases := {
		'/app/lib/src/parts/link.v': '/app/lib/src/base.v'
	}
	fs := Memory{
		directories: directories
		contents:    contents
		aliases:     aliases
	}
	config := BuildConfig.from_platform('linux', 'amd64')!
	root := 'file:///app/lib/src/'
	main := 'file:///app/main.v'
	method := root + 'parts/more/method.v'
	scratch := root + 'parts/more/scratch.v'
	mut store := &Store{}
	store.open(scratch, 1, 'module lib')!
	store.open(root + 'parts/nested/other.v', 1, 'module nested')!
	inputs := SourceInputs{ store: store, overlays: store.overlays() }
	discovery := Discovery.new(fs, config, ['/app'])!
	expected := [root + 'base.v', method, scratch]
	for entries in [[main], [method], [main, method], [method, main]] {
		both := discovery.discover(sources: inputs, files: entries)!
		loaded := both.groups[0].filter(it.path.identity() == '/app/lib/src')
		assert loaded.len == 1
		assert loaded[0].files == expected
	}
}

fn test_nested_manifest_resolves_imports_from_ancestor_directories() {
	listing := {
		'/app':     ['v.mod', 'main.v', 'lib', 'api']
		'/app/lib': ['v.mod', 'item.v']
		'/app/api': ['types.v']
	}
	files := {
		'/app/v.mod':       'Module {}'
		'/app/main.v':      'import lib'
		'/app/lib/v.mod':   'Module {}'
		'/app/lib/item.v':  'import api'
		'/app/api/types.v': 'module api'
	}
	fs := Memory{ directories: listing, contents: files }
	config := BuildConfig.from_platform('linux', 'amd64')!
	capture := Discovery{ fs: fs, config: config }
	uris := ['file:///app/lib/item.v', 'file:///app/main.v']
	group := capture.discover(files: uris)!
	assert module_imports(group, '/app/lib') == {
		'api': '/app/api'
	}
}

fn test_workspace_symbols_include_sources_of_redirected_entry_module() {
	listing := {
		'/project': ['v.mod']
		'/source':  ['v.mod', 'api.v']
	}
	contents := {
		'/project/v.mod': "Module { base_url: '../source' }"
		'/source/v.mod':  'Module {}'
		'/source/api.v':  'module api'
	}
	fs := Memory{ directories: listing, contents: contents }
	config := BuildConfig.from_platform('linux', 'amd64')!
	input := Discovery{ fs: fs, config: config }
	graph := input.discover(directories: ['/project'])!.graph()
	assert graph.local == ['file:///source/api.v']
}

fn test_manifest_members_use_their_own_volume_and_directory() {
	members := ["'D:/libs/*'", "'/C:/app'", "'/shared'", "'../local'"]
	manifest := 'Module { workspaces: [' + members.join(', ') + '] }'
	contents := {
		'/C:/app/v.mod':         manifest
		'/C:/app/main.v':        'module main'
		'/C:/local/item.v':      'module local'
		'/C:/shared/item.v':     'module shared'
		'/D:/libs/Mixed/item.v': 'module mixed'
		'/D:/libs/mixed/item.v': 'module other'
	}
	config := BuildConfig.from_platform('windows', 'amd64')!
	memory := Memory.from_files(contents)
	fs := CountedDirectories{memory, &DirectoryReads{}}
	env := Discovery{ fs: fs, config: config }
	work := env.discover(directories: ['/C:/app'])!
	assert fs.reads.canonical['/C:/app'] == 0
	expected := [
		'file:///C:/app/main.v',
		'file:///C:/local/item.v',
		'file:///C:/shared/item.v',
		'file:///D:/libs/Mixed/item.v',
		'file:///D:/libs/mixed/item.v',
	]
	assert work.graph().local == expected
	for name in ['Mixed', 'mixed'] {
		member := '/D:/libs/' + name
		assert fs.reads.kinds[member] == 1
		assert fs.reads.canonical[member] == 0
	}
}

fn test_manifest_entries_expand_relative_to_the_package_with_cycles() {
	directories := {
		'/app':            ['v.mod', 'src', 'packages', 'other']
		'/app/src':        ['main.v']
		'/app/packages':   ['a', 'alias', 'b', 'readme']
		'/app/packages/a': ['v.mod', 'item.v']
		'/app/packages/b': ['v.mod', 'b.v']
		'/app/other':      ['v.mod']
	}
	root := "Module { base_url: 'src' workspaces: ['packages/*', 'packages/b'] }"
	member := "Module { workspaces: ['../..'] }"
	contents := {
		'/app/v.mod':             root
		'/app/src/main.v':        'module main'
		'/app/packages/a/v.mod':  member
		'/app/packages/a/item.v': 'module a'
		'/app/packages/b/v.mod':  'Module {}'
		'/app/packages/b/b.v':    'module b'
		'/app/other/v.mod':       'invalid'
	}
	aliases := {
		'/app/packages/alias': '/app/packages/a'
	}
	fs := Memory{ directories: directories, contents: contents, aliases: aliases }
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery{ fs: fs, config: config }
	work := discovery.discover(directories: ['/app', '/app/packages/b'])!
	expected := [
		'file:///app/packages/a/item.v',
		'file:///app/packages/b/b.v',
		'file:///app/src/main.v',
	]
	graph := work.graph()
	assert graph.local == expected
	local := discovery.discover(files: ['file:///app/src/main.v'])!
	assert local.files.keys() == ['file:///app/src/main.v']
}

fn test_import_capture_matches_declaration_parse_across_section_boundaries() {
	inputs := SourceInputs{}
	cases := [
		'module m\r\nimport net.http as api { Header, Method }\nfn f() {}',
		'import /*outer /*inner*/ */ net .\n http\n@[inline] fn f() {}',
		'import os.\nfn f() {}',
		'import type\nimport a.fn\nstruct Foo {}',
		'import os\n.as\nfn f() {}',
		'import x {\n type, field }\nfn f() {}',
		'import x as\nstruct S {}',
		'fn f() { x := "import ghost" }\nimport actual',
		'fn f() {}\n$if linux { import a } $else { import b }',
		'import os\nfn f() { /* import another */ }',
		'pub import mod\nimport after',
		'import @type\nimport last.\nfn last() {}',
	]
	for source in cases {
		parsed := EntryPoint.declarations.source(source)!
		expected := ImportSummary.read(parsed.tree.root())
		file := inputs.capture('file:///m.v', source)!
		assert file.imports.paths == expected.paths, source
		if syntax := file.syntax {
			assert syntax.tree.source == source
		}
	}
}

fn test_virtual_modules_resolve_only_configured_import_roots() {
	dirs := {
		'/installed':     ['dep']
		'/installed/dep': ['api.v']
	}
	files := {
		'/installed/dep/api.v': 'module dep'
	}
	memory := Memory{ directories: dirs, contents: files }
	fs := CountedDirectories{memory, &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	mut store := &Store{}
	uri := 'untitled:scratch'
	local_uri := 'untitled:local'
	store.open(local_uri, 1, 'fn local() {}')!
	store.open(uri, 1, 'import dep')!
	inputs := SourceInputs{ store: store, overlays: store.overlays() }
	installed := Discovery.new(fs, config, ['/installed'])!
	local := installed.discover(sources: inputs, files: [local_uri])!
	assert local.local == [local_uri]
	assert fs.reads.counts.len == 0
	for roots in [[]string{}, ['/installed']] {
		env := Discovery.new(fs, config, roots)!
		graph := env.discover(sources: inputs, files: [uri])!
		imports := module_imports(graph, uri)
		assert graph.local == [uri]
		if roots.len == 0 {
			assert imports.len == 0
			continue
		}
		assert imports == {
			'dep': '/installed/dep'
		}
	}
}

fn test_rename_probes_a_shared_import_once_per_module() {
	config := BuildConfig.from_platform('linux', 'amd64')!
	mut moves := PathRenames{}
	dep := Path('/app/local/dep')
	moves.add(dep, Path('/app/local/next'))!
	mut probes := []int{}
	for count in [1, 32] {
		mut memory := discovery_files()
		memory.directories['/app/local'] << 'dep'
		memory.directories[dep] = ['item.v']
		memory.contents[dep + '/item.v'] = 'module dep'
		for i in 0 .. count {
			name := 'use_${i}.v'
			memory.directories['/app/local'] << name
			memory.contents['/app/local/' + name] = 'import dep'
		}
		fs := CountedDirectories{memory, &DirectoryReads{}}
		env := Discovery.new(fs, config, ['/stdlib'])!
		plan := env.rename_files(moves, directories: ['/app'])!
		assert plan.len == count + 2
		probes << fs.reads.kinds[dep]
	}
	assert probes[0] > 0
	assert probes[0] == probes[1]
}

fn test_rename_resolves_each_parent_once_and_preserves_leaf_symlinks() {
	mut memory := discovery_files()
	memory.aliases['/alias'] = '/app/local'
	memory.aliases['/app/local/link.v'] = '/lib/outside.v'
	fs := CountedDirectories{memory, &DirectoryReads{}}
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery.new(fs, config, [])!
	mut moves := PathRenames{}
	for name in ['link.v', 'nested'] {
		moves.add(Path('/alias/' + name), Path('/app/' + name))!
	}
	resolved := moves.resolved(env)!
	assert resolved.forward.project('/app/local/link.v') == '/app/link.v'
	assert fs.reads.canonical == {
		'/alias': 1
		'/app':   1
	}
	fs.reads.canonical.clear()
	identity := Path('/missing/unchanged.v')
	moves.add(identity, identity)!
	mut after := EntryPaths{ resolver: env }
	changed := after.renamed(moves)!
	assert fs.reads.canonical == {
		'/alias': 1
		'/app':   1
	}
	expected := [
		'file:///app/link.v',
		'file:///app/local/link.v',
		'file:///app/local/nested',
		'file:///app/nested',
	]
	assert changed.sorted() == expected
}

fn test_path_mapping_projects_the_nearest_root_and_preserves_the_suffix() {
	forward := PathMapping({
		'/a':        '/'
		'/a/nested': '/new'
	})
	assert forward.project('/a') == '/'
	assert forward.project('/a/child.v') == '/child.v'
	assert forward.project('/a/nested/child.v') == '/new/child.v'
	assert forward.project('/ab/child.v') == '/ab/child.v'
	reverse := PathMapping({
		'/': '/a'
	})
	assert reverse.project('/') == '/a'
	assert reverse.project('/child.v') == '/a/child.v'
	assert reverse.project('/literal\\name.v') == '/a/literal\\name.v'
}

fn test_conditional_sibling_globals_stay_with_their_compiled_program() {
	mut memory := discovery_files()
	memory.contents['/app/local/a.v'] = 'module local'
	memory.contents['/app/dep/local.v'] = 'module dep\n__global clock int'
	source := 'import local\n$if !(amd64) && linux { import dep as _ }'
	memory.contents['/app/main.v'] = source
	caller := 'file:///app/local/a.v'
	leaf := '/app/dep'
	for arch in ['arm64', 'amd64'] {
		config := BuildConfig.from_platform('linux', arch)!
		env := Discovery.new(&memory, config, [])!
		folder := env.discover(directories: ['/app'])!.graph()
		single := env.discover(files: [caller])!.graph()
		reach := Reachability.dependencies
		modules := folder.module_for(caller)?.select(reach)!
		paths := modules.map(it.path.identity())
		detached := single.module_for(caller)?.select(reach)!
		single_paths := detached.map(it.path.identity())
		assert single_paths.len == paths.len
		assert paths.all(it in single_paths)
		assert (leaf in paths) == (arch == 'arm64')
	}
}

fn test_focused_platform_file_selects_its_own_dependencies() {
	files := {
		'/app/v.mod':              "Module { name: 'app' }"
		'/app/main_linux.c.v':     'module main'
		'/app/main_default.v':     'module main'
		'/app/main_windows.c.v':   'module main\nimport child'
		'/app/child/io_linux.v':   'module child'
		'/app/child/io_windows.v': 'module child'
	}
	fs := Memory.from_files(files)
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery{ fs: fs, config: config }
	uri := 'file:///app/main_windows.c.v'
	focus := env.discover(files: [uri])!
	foreign := 'file:///app/child/io_windows.v'
	assert focus.files.len == 2
	assert foreign in focus.files
	assert uri in focus.files
	local := env.discover(directories: ['/app'])!
	assert uri !in local.files
	assert foreign !in local.files
	native := 'file:///app/main_linux.c.v'
	fallback := 'file:///app/main_default.v'
	assert native in local.files
	assert fallback !in local.files
	opened := [uri, fallback, native]
	graph := env.discover(files: opened)!.graph()
	assert graph.module_for(uri) == none
	assert graph.module_for(fallback) == none
	owner := graph.module_for(native)?
	program := owner.select(Reachability.dependencies)!
	assert program.len == 1
	assert program[0].files == [native]
	detached := env.discover(files: [fallback])!
	assert detached.groups[0][0].files == [fallback]
}

fn test_rename_shares_directory_and_file_reads_across_targets_and_tests() {
	client := 'module app\nimport lib\nfn run() { lib.read() }'
	test := 'module lib\nfn test_use() { read() }'
	files := {
		'/app/v.mod':                'Module {}'
		'/app/lib/api.v':            'module lib\npub fn read() {}'
		'/app/lib/io_test.v':        test
		'/app/client/run_linux.v':   client
		'/app/client/run_windows.v': client
		'/app/other/extra_arm64.v':  'module other'
	}
	dirs := [Path('lib'), 'client', 'other']
	mut reads := &DirectoryReads{ indexed_paths: dirs }
	fs := CountedDirectories{Memory.from_files(files), reads}
	config := BuildConfig.from_platform('linux', 'amd64')!
	source := Discovery{ fs: fs, config: config }
	query := RenameQuery{'file:///app/lib/api.v', 'read', 'load'}
	input := WorkspaceInputs{
		scope:       .consumers
		index:       &DirectoryCache{ watched: ['/app'] }
		directories: ['/app']
		files:       [query.owner]
	}
	for pass in 1 .. 3 {
		result := source.rename_contexts(query, input)!
		assert result.builds.len == 3
		assert result.coverage[query.owner] == 3
		assert reads.indexed == [Path('/app')]
		assert reads.files['/app/v.mod'] == pass
		assert reads.files['/app/lib/io_test.v'] == pass
		assert reads.counts.values().all(it == pass)
		assert reads.kinds['/app/client'] == 1
		assert reads.kinds['/app/lib/api.v'] == pass
		assert reads.kinds.values().all(it <= pass)
		assert reads.files.values().all(it == pass)
	}
	external := &DirectoryCache{ watched: ['/other'] }
	unwatched := WorkspaceInputs{ ...input, index: external }
	for _ in 0 .. 2 { source.rename_contexts(query, unwatched)! }
	assert reads.indexed == ['/app', '/app', '/app']
	local := RenameQuery{'file:///app/client/run_linux.v', 'run', 'start'}
	reads.files.clear()
	reads.kinds.clear()
	source.rename_contexts(local, files: [local.owner])!
	assert reads.files['/app/lib/api.v'] == 1
	assert '/app/lib/io_test.v' !in reads.kinds
	assert '/app/lib/io_test.v' !in reads.files
}

fn test_partial_discovery_is_limited_to_read_only_queries() {
	files := {
		'/app/v.mod':        'Module {}'
		'/app/lib/api.v':    'module lib\npub fn read() {}'
		'/app/missing/io.v': 'module missing'
	}
	mut memory := Memory.from_files(files)
	memory.failures['/app/missing'] = true
	config := BuildConfig.from_platform('linux', 'amd64')!
	env := Discovery{ fs: memory, config: config }
	owner := 'file:///app/lib/api.v'
	for scope in [WorkspaceScope.symbols, .consumers] {
		workspace := env.discover(directories: ['/app'], scope: scope)!
		assert owner in workspace.local
	}
	query := RenameQuery{owner, 'read', 'load'}
	if _ := env.rename_contexts(query, directories: ['/app']) {
		assert false
	}
}
