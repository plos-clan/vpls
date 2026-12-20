module project

import modules.testkit.io { Memory }
import modules.vfs { Path }

fn capture_search(fs FileSystem, dir Path, roots []Path) !&Loader {
	config := BuildConfig.from_platform('linux', 'amd64')!
	input := Discovery.new(fs, config, roots)!
	mut capture := Capture.open(input, WorkspaceInputs{}, .partial)!
	return capture.site(dir)!.loader
}

fn test_manifest_values_comments_and_layout() {
	source := "Module /* layout */ { name: 'app' base_url: 'source' " +
		"dependencies: ['one', 'two'] description: '中' tools: [] }"
	listing := {
		'/app':               ['v.mod', 'source']
		'/app/source':        ['nested']
		'/app/source/nested': []string{}
		'/standard':          []string{}
	}
	mut fs := Memory{ directories: listing }
	fs.contents['/app/v.mod'] = source
	search := capture_search(fs, '/app/source/nested', ['/standard'])!
	assert search.root == '/app'
	assert search.paths == ['/app/source', '/standard']
}

fn test_manifest_boundaries_missing_sources_and_canonical_roots() {
	listing := {
		'/':                 ['parent']
		'/parent':           ['v.mod', 'app']
		'/parent/app':       ['.v.mod.stop', 'entry']
		'/parent/app/entry': []string{}
		'/standard':         []string{}
	}
	mut fs := Memory{ directories: listing }
	fs.contents['/parent/v.mod'] = 'invalid'
	fs.aliases['/alias'] = '/standard'
	entry := Path('/parent/app/entry')
	search := capture_search(fs, entry, ['/standard', '/alias'])!
	assert search.root == entry
	assert search.paths == [entry, Path('/standard')]
	fs.directories['/parent/app'] = ['v.mod', 'entry']
	fs.contents['/parent/app/v.mod'] = "Module { base_url: 'missing' }"
	if _ := capture_search(fs, entry, []) {
		assert false
	}
	fs.contents['/parent/app/v.mod'] = "Module { base_url: 'entry' }"
	fs.failures['/parent/app/v.mod'] = true
	if _ := capture_search(fs, entry, []) {
		assert false
	}
}

fn test_search_recaptures_manifest_changes_and_checks_root_kinds() {
	listing := {
		'/app':        ['v.mod', 'first', 'second']
		'/app/first':  []string{}
		'/app/second': []string{}
	}
	mut fs := Memory{ directories: listing }
	fs.contents['/app/v.mod'] = "Module { base_url: 'first' }"
	first := capture_search(fs, '/app', [])!
	fs.contents['/app/v.mod'] = "Module { base_url: 'second' }"
	second := capture_search(fs, '/app', [])!
	assert first.paths == ['/app/first']
	assert second.paths == ['/app/second']
	fs.contents['/app/v.mod'] = "Module { base_url: 'v.mod' }"
	if _ := capture_search(fs, '/app', []) {
		assert false
	}
	fs.contents['/app/v.mod'] = 'Module {}'
	if _ := capture_search(fs, '/app', ['/app/v.mod']) {
		assert false
	}
}

fn test_empty_and_trivia_only_manifests_stop_parent_lookup() {
	listing := {
		'/':                  ['app']
		'/app':               ['v.mod', 'nested']
		'/app/nested':        ['v.mod', 'source']
		'/app/nested/source': []string{}
	}
	mut fs := Memory{ directories: listing }
	fs.contents['/app/v.mod'] = 'invalid parent'
	forms := ['', '\n\t ', '// project boundary\n', '/* boundary */']
	for content in forms {
		fs.contents['/app/nested/v.mod'] = content
		search := capture_search(fs, '/app/nested/source', [])!
		assert search.root == '/app/nested'
		assert search.paths == ['/app/nested']
	}
}

fn test_manifest_normalization_preserves_words_and_field_separators() {
	forms := [
		"Module { base_url : 'source' }",
		"Module /* gap */ { base_url /* gap */ : 'source' }",
		"Module { base_url:\n'source' }",
	]
	for source in forms {
		assert Package.parse_manifest(source)!.base_url == 'source'
	}
	if _ := Package.parse_manifest('Mod/* gap */ule {}') {
		assert false
	}
}

fn test_base_url_is_relative_even_with_a_leading_separator() {
	mut contents := {
		'/app/src/item.v':    'module app'
		'/app/src/lib/foo.v': 'module app'
		'/src/decoy.v':       'module decoy'
	}
	for base in ['/src', 'nested/../src', r'\src'] {
		manifest := "Module { base_url: '${base}' subdirs: ['/lib'] }"
		contents['/app/v.mod'] = manifest
		fs := Memory.from_files(contents)
		search := capture_search(fs, '/app', [])!
		assert search.layout.base == '/app/src'
		assert search.layout.subdirs == ['/app/src/lib']
	}
}
