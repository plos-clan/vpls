module server

import modules.testkit.io { Memory }
import modules.testkit.protocol { SymbolModel, DocumentMethod }
import modules.lsp { LinkSupport, NavigationCapabilities }
import modules.project { BuildConfig, Discovery, Module }
import modules.rpc { Payload, RemoteError }
import modules.text { Encoding, Position }
import modules.vfs { FileId, Store }

const references = DocumentMethod{
	name:    'references'
	context: '{"includeDeclaration":true}'
}
const highlight_method = DocumentMethod{ name: 'documentHighlight' }

fn test_reference_and_highlight_protocol_uses_snapshot_unicode_coordinates() {
	mut store := &Store{}
	library := '/* 中😀 */ pub struct Item {}'
	content := '/* 中😀 */ import lib as api\n' +
		'fn f(x api.Item) api.Item { return x }'
	lib := store.set_disk('file:///ref%20lib.v', library)!
	app := store.open('untitled:ref', 1, content)!
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	inputs := [Module[FileId]{'lib', [lib]}, Module[FileId]{'app', [app]}]
	session_workspace.groups = [inputs]
	session.documents.projects.structure++
	view := store.view(app)!
	for encoding in [Encoding.utf8, .utf16, .utf32] {
		session.documents.encoding = encoding
		point := view.text.position(content.index('Item')?, encoding)!
		response := references.at(mut session, view.uri, point)
		locations := (response.outcome as Payload).decode[[]lsp.Location]()!
		assert locations.len == 3
		assert locations[0].uri == 'file:///ref%20lib.v'
		decl := store.view(lib)!.text
		declaration := decl.position(library.index('Item')?, encoding)!
		assert locations[0].range.start == declaration
		assert locations[1].uri == view.uri
		assert locations[1].range.start == point
		highlight := highlight_method.at(mut session, view.uri, point)
		payload := highlight.outcome as Payload
		items := payload.decode[[]lsp.DocumentHighlight]()!
		assert items.len == 2
		assert items[0].range == locations[1].range
		assert items[1].range == locations[2].range
		assert items.all(it.kind == 2)
	}
	point := view.text.position(content.index('Item')?, .utf32)!
	uses := DocumentMethod{
		...references
		context: '{"includeDeclaration":false}'
	}
	response := uses.at(mut session, view.uri, point)
	assert (response.outcome as Payload).decode[[]lsp.Location]()!.len == 2
}

fn test_reference_requests_validate_context_positions_and_lifecycle() {
	mut store := &Store{}
	store.open('untitled:ref', 1, '/* 😀 */ fn f() { f() }')!
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	early := references.at(mut session, 'untitled:ref', Position{})
	assert (early.outcome as RemoteError).code == -32002
	session.state = .running
	invalid_contexts := [
		'',
		'{}',
		'{"includeDeclaration":1}',
	]
	for invalid in invalid_contexts {
		query := DocumentMethod{ ...references, context: invalid }
		response := query.at(mut session, 'untitled:ref', Position{})
		assert (response.outcome as RemoteError).code == -32602
	}
	for point in [Position{-1, 0}, Position{0, 4}] {
		response := references.at(mut session, 'untitled:ref', point)
		assert (response.outcome as RemoteError).code == -32602
	}
	empty := references.at(mut session, 'untitled:ref', Position{0, 0})
	assert (empty.outcome as Payload).decode[[]lsp.Location]()!.len == 0
	session.state = .shutdown
	late := highlight_method.at(mut session, 'untitled:ref', Position{})
	assert (late.outcome as RemoteError).code == -32600
}

fn test_references_reject_lost_dependency_synchronization_in_cached_project() {
	mut store := &Store{}
	lib := store.open('untitled:lib', 1, 'pub struct Item {}')!
	app := store.open('untitled:app', 1, 'import lib\nfn f(x lib.Item) {}')!
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	inputs := [Module[FileId]{'lib', [lib]}, Module[FileId]{'app', [app]}]
	session_workspace.groups = [inputs]
	session.documents.projects.structure++
	point := Position{1, 11}
	before := references.at(mut session, 'untitled:app', point)
	assert (before.outcome as Payload).decode[[]lsp.Location]()!.len == 2
	session.documents.lost[lib] = 2
	after := references.at(mut session, 'untitled:app', point)
	assert (after.outcome as RemoteError).code == -32801
	highlight := highlight_method.at(mut session, 'untitled:app', point)
	assert (highlight.outcome as RemoteError).code == -32801
}

fn test_reference_target_switch_rechecks_excluded_homonym_projects() {
	mut store := &Store{}
	content := 'import b\npub fn find() {}\nfn use() { b.find() }'
	a := store.set_disk('untitled:a', content)!
	b := store.set_disk('untitled:b', 'pub fn find() {}')!
	c := store.set_disk('untitled:c', 'import b\nfn use() { b.find() }')!
	first := Module[FileId]{'a', [a]}
	second := Module[FileId]{'b', [b]}
	caller := Module[FileId]{'c', [c]}
	mut workspace := &protocol.Workspace{ store: store }
	workspace.groups = [[first, second], [caller, second]]
	mut session := Session.new(store, workspace)
	mut documents := &session.documents
	snapshot := documents.project(store.view(a)!)!

	query := ProjectPosition{documents, snapshot, a, content.index('find')?}
	initial := query.references(.all)!
	assert initial.len == 1
	assert initial[0].uri == 'untitled:a'
	assert snapshot.source(c) == none
	changed := ProjectPosition{documents, snapshot, b, 'pub fn '.len}
	found := changed.references(.all)!
	assert found.map(it.uri) == ['untitled:a', 'untitled:b', 'untitled:c']
	mut primed := Session.new(store, workspace)
	WorkspaceRead.open(mut primed.documents, .consumers)!
	subset := primed.documents.project(store.view(a)!)!
	assert subset.source(b) != none
	assert subset.source(c) == none
}

fn test_peer_becomes_a_caller_through_a_new_alias() {
	dep := 'module dep\npub struct Image {}\npub fn (i Image) find() {}'
	caller := 'import dep\nfn use(x dep.Image) { x.find() }'
	other := 'module c\nfn use(x Item) { x.find() }'
	files := {
		'/app/v.mod':      'Module {}'
		'/app/c/v.mod':    "Module { base_url: '..' }"
		'/app/dep/item.v': dep
		'/app/a/item.v':   caller
		'/app/c/item.v':   other
	}
	uri := 'file:///app/a/item.v'
	fixture := RenameFixture.new(files, uri, '/app')!
	mut session := fixture.session
	view := session.documents.view(uri)!
	point := view.text.position(caller.index('find')?, .utf16)!
	other_uri := 'file:///app/c/item.v'
	other_id := session.documents.store.open(other_uri, 1, other)!
	first := references.at(mut session, uri, point)
	assert (first.outcome as Payload).decode[[]lsp.Location]()!.len == 2
	session.documents.lost[other_id] = 2
	invalid := references.at(mut session, uri, point)
	assert (invalid.outcome as Payload).decode[[]lsp.Location]()!.len == 2
	session.documents.lost.delete(other_id)

	alias := 'module c\nimport dep\npub type Item = dep.Image'
	session.documents.store.open('file:///app/c/alias.v', 1, alias)!
	warm := references.at(mut session, uri, point)
	session.documents.consumers = none
	cold := references.at(mut session, uri, point)
	expected := (cold.outcome as Payload).decode[[]lsp.Location]()!
	assert expected.len == 3
	assert other_uri in expected.map(it.uri)
	other_point := other.split_into_lines()[1].index('find')?
	from_peer := references.at(mut session, other_uri, Position{1, other_point})
	peer_hits := from_peer.outcome as Payload
	assert peer_hits.decode[[]lsp.Location]()! == expected
	assert (warm.outcome as Payload).decode[[]lsp.Location]()! == expected
}

fn test_multi_root_references_preserve_contextual_imports_in_a_shared_module() {
	shared := 'module shared\nimport dep\npub fn use(x dep.Item) {}'
	shared_uri := 'file:///shared/item.v'
	folders := ['/one', '/two']
	mut sources := {
		'/shared/item.v': shared
	}
	caller := 'import shared\nfn f() { shared.use() }'
	for path in folders {
		sources[path + '/v.mod'] = 'Module {}'
		sources[path + '/dep/item.v'] = 'module dep\npub struct Item {}'
		sources[path + '/main.v'] = caller
	}
	fixture := RenameFixture.new(sources, shared_uri, ...folders)!
	mut session := fixture.session
	assert SymbolModel.search(mut session, 'Item')!.len == 2
	for folder in folders {
		uri := 'file://' + folder + '/dep/item.v'
		point := Position{1, 12}
		result := references.at(mut session, uri, point)
		hits := (result.outcome as Payload).decode[[]lsp.Location]()!
		expected := [uri, shared_uri]
		assert hits.map(it.uri) == expected.sorted()
		response := rename_in_workspace(mut session, uri, point, 'Record')
		failure := response.outcome as RemoteError
		assert failure.code == -32803
		assert failure.message.contains('workspace contexts')
	}

	uri := 'file:///one/main.v'
	result := rename_in_workspace(mut session, uri, Position{1, 17}, 'visit')
	edit := (result.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	mut files := folders.map('file://' + it + '/main.v')
	files << shared_uri
	assert edit.changes?.keys().sorted() == files.sorted()
	for file in files {
		ranges := edit.changes?[file]
		assert ranges.len == 1
		assert ranges[0].new_text == 'visit'
	}
}

fn rename_in_workspace(mut session Session, uri string, point Position,
	name string) rpc.Response {
	document := Payload.from(lsp.DocumentIdentifier{uri}).to_json()
	position := Payload.from(point).to_json()
	value := Payload.from(name).to_json()
	params := Payload.fragments('{"textDocument":', document,
		',"position":', position, ',"newName":', value, '}')
	request := rpc.Request{i32(2), 'textDocument/rename', params}
	return session.handle(request) as rpc.Response
}

fn test_generic_member_navigation_collects_workspace_instantiations() {
	mut store := &Store{}
	uri := 'untitled:generic'
	body := 'pub fn apply[T](x T) { x.read() }'
	lib := store.open(uri, 1, body)!
	callers := [
		'pub struct Alpha {}\npub fn (x Alpha) read() {}',
		'pub struct Bravo {}\npub fn (x Bravo) read() {}',
	]
	names := ['alpha', 'bravo']
	mut workspace := &protocol.Workspace{ store: store }
	library := Module[FileId]{'lib', [lib]}
	for i, caller in callers {
		name := names[i]
		content := 'import lib\n' + caller +
			'\nfn use(x ${name.capitalize()}) { lib.apply(x) }'
		file := store.set_disk('untitled:' + name, content)!
		group := Module[FileId]{name, [file]}
		workspace.groups << [library, group]
	}
	mut session := Session.new(store, workspace)
	session.state = .running
	point := Position{0, body.index('read')?}
	method := DocumentMethod{ name: 'definition' }
	reply := method.at(mut session, uri, point)
	locations := (reply.outcome as Payload).decode[[]lsp.Location]()!
	expected := ['untitled:alpha', 'untitled:bravo']
	assert locations.map(it.uri) == expected
	session.navigation = NavigationCapabilities{
		definition: LinkSupport{ link_support: true }
	}
	linked := method.at(mut session, uri, point)
	links := (linked.outcome as Payload).decode[[]lsp.LocationLink]()!
	assert links.map(it.target_uri) == expected
	assert links.all(it.origin_selection_range.start == point)
	found := references.at(mut session, uri, point)
	hits := (found.outcome as Payload).decode[[]lsp.Location]()!
	assert hits.map(it.uri) == ['untitled:alpha', 'untitled:bravo', uri]
	hierarchy := DocumentMethod{ name: 'prepareCallHierarchy' }
	prepared := hierarchy.at(mut session, uri, point)
	roots := (prepared.outcome as Payload).decode[[]lsp.HierarchyItem]()!
	assert roots.map(it.uri).sorted() == expected
	highlight := DocumentMethod{ name: 'documentHighlight' }
	marked := highlight.at(mut session, uri, point)
	items := (marked.outcome as Payload).decode[[]lsp.DocumentHighlight]()!
	assert items.len == 1
	assert items[0].range.start == point
	rename := rename_in_workspace(mut session, uri, point, 'visit')
	assert (rename.outcome as RemoteError).code == -32803
}

fn test_private_method_in_a_template_instantiated_by_its_consumer() {
	mut store := &Store{}
	uri := 'untitled:library'
	template := 'fn invoke[T](x T) { x.read() }'
	entry := 'pub fn apply[T](x T) { invoke(x) }'
	method := 'fn (x Leaf) read() {}'
	contents := ['pub struct Leaf {}', method, template, entry].join('\n')
	lib := store.open(uri, 1, contents)!
	caller := 'import lib\nfn run(x lib.Leaf) { lib.apply(x) }'
	app := store.set_disk('untitled:caller', caller)!
	library := Module[FileId]{'lib', [lib]}
	client := Module[FileId]{'app', [app]}
	mut workspace := &protocol.Workspace{ store: store }
	workspace.groups << [library, client]
	mut session := Session.new(store, workspace)
	session.state = .running
	declaration := Position{1, method.index('read')?}
	call := Position{2, template.index('read')?}
	reply := references.at(mut session, uri, declaration)
	locations := (reply.outcome as Payload).decode[[]lsp.Location]()!
	assert locations.map(it.range.start) == [declaration, call]
	rename := rename_in_workspace(mut session, uri, call, 'visit')
	edit := (rename.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	changes := edit.changes?[uri]
	assert changes.map(it.range.start) == [declaration, call]
	assert changes.all(it.new_text == 'visit')
}

struct RenameFixture {
	fs      &Memory
	session &Session
	uri     string
}

fn RenameFixture.new(files map[string]string, uri string,
	roots ...string) !RenameFixture {
	fs := Memory.from_files(files)
	config := BuildConfig.from_platform('linux', 'amd64')!
	source := Discovery{ fs: fs, config: config }
	mut session := Session.new(&Store{}, source)
	session.state = .running
	folders := project.Folders{ added: roots.map(vfs.Path(it).uri()!) }
	mut d := &session.documents
	d.folders = d.folders.update(source, folders)!
	return RenameFixture{fs, session, uri}
}

fn (f RenameFixture) edits(point Position, name string) ![]string {
	mut session := f.session
	response := rename_in_workspace(mut session, f.uri, point, name)
	result := response.outcome
	if result is RemoteError {
		assert result.code == -32803
		return error(result.message)
	}
	edit := (result as Payload).decode[lsp.WorkspaceEdit]()!
	if changes := edit.changes { return changes.keys().sorted() }
	return error('expected workspace edits')
}

fn test_rename_resolves_each_test_in_its_own_module() {
	external := 'import dep\nfn test_use() { dep.read() }'
	internal := 'module dep\nfn test_use() { read() }'
	shadow := 'module dep_test\nfn read() {}\nfn test_use() { read() }'
	files := {
		'/app/v.mod':                  'Module {}'
		'/app/lib/dep/item.v':         'module dep\npub fn read() {}'
		'/app/lib/dep/empty_test.v':   ''
		'/app/lib/dep/public_test.v':  external
		'/app/lib/dep/private_test.v': internal
		'/app/lib/dep/shadow_test.v':  shadow
	}
	uri := 'file:///app/lib/dep/'
	caller := uri + 'public_test.v'
	source := uri + 'item.v'
	fixture := RenameFixture.new(files, source, '/app')!
	mut session := fixture.session
	expected := [source, uri + 'private_test.v', caller].sorted()
	point := Position{1, 7}
	closed := rename_in_workspace(mut session, source, point, 'load')
	edits := (closed.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	assert edits.changes?.keys().sorted() == expected
	mut store := session.documents.store
	store.open(caller, 1, external)!
	use := Position{1, external.all_after('\n').index('read')?}
	opened := rename_in_workspace(mut session, caller, use, 'load')
	reverse := (opened.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	assert reverse.changes? == edits.changes?
	store.open(uri + 'private_test.v', 1, 'module dep')!
	store.open(uri + 'unsaved_test.v', 1, internal)!
	reply := references.at(mut session, source, point)
	hits := (reply.outcome as Payload).decode[[]lsp.Location]()!
	assert hits.map(it.uri) == [source, caller, uri + 'unsaved_test.v']
}

fn test_external_workspace_member_includes_its_tests_in_references() {
	test := 'module library\nfn test_read() { read() }'
	files := {
		'/app/v.mod':           "Module { workspaces: ['../library'] }"
		'/library/v.mod':       'Module {}'
		'/library/item.v':      'module library\npub fn read() {}'
		'/library/item_test.v': test
	}
	uri := 'file:///library/item.v'
	fixture := RenameFixture.new(files, uri, '/app')!
	mut session := fixture.session
	targets := [uri, 'file:///library/item_test.v']
	point := Position{1, 7}
	reply := references.at(mut session, uri, point)
	hits := (reply.outcome as Payload).decode[[]lsp.Location]()!
	assert hits.map(it.uri) == targets
	assert fixture.edits(point, 'load')! == targets
}

fn test_platform_references_cover_the_caller_and_select_matching_tests() {
	caller := 'module lib\nfn use() { read() }'
	test := 'module lib\nfn test_use() { read() }'
	files := {
		'/lib/api.v':              'module lib\npub fn read() {}'
		'/lib/use_linux.v':        caller
		'/lib/use_windows.v':      caller
		'/lib/use_linux_test.v':   test
		'/lib/use_windows_test.v': test
	}
	config := BuildConfig.from_platform('windows', 'amd64')!
	source := Discovery{ fs: Memory.from_files(files), config: config }
	mut session := Session.new(&Store{}, source)
	session.state = .running
	base := 'file:///lib/'
	windows := base + 'use_windows.v'
	linux := base + 'use_linux.v'
	mut store := session.documents.store
	store.open(linux, 1, caller)!
	point := Position{1, 11}
	decl := base + 'api.v'
	test_uri := base + 'use_linux_test.v'
	peer_test := base + 'use_windows_test.v'
	all := [decl, linux, test_uri, windows, peer_test]
	WorkspaceRead.open(mut session.documents, .dependencies)!
	first := rename_in_workspace(mut session, linux, point, 'load')
	initial := (first.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	assert initial.changes?.keys().sorted() == all

	store.open(windows, 1, caller)!
	native := [decl, windows, peer_test]
	foreign := [decl, linux, test_uri, windows]
	expected := {
		windows: native
		linux:   foreign
	}
	for uri in [windows, linux, windows] {
		reply := references.at(mut session, uri, point)
		hits := (reply.outcome as Payload).decode[[]lsp.Location]()!
		assert hits.map(it.uri) == expected[uri]
	}
	rename := rename_in_workspace(mut session, linux, point, 'load')
	edits := (rename.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	assert edits.changes? == initial.changes?
}

fn test_rename_rejects_shared_calls_to_platform_specific_declarations() {
	decl := 'module lib\npub fn read() {}'
	files := {
		'/lib/use.v':         'module lib\nfn use() { read() }'
		'/lib/api_linux.v':   decl
		'/lib/api_windows.v': decl
	}
	fixture := RenameFixture.new(files, 'file:///lib/api_linux.v')!
	fixture.edits(Position{1, 7}, 'load') or {
		assert err.msg().contains('workspace contexts')
		return
	}
	assert false
}

fn test_rename_checks_platform_and_test_dependencies() {
	manifest := "Module { workspaces: ['member'] }"
	peer := 'module peer\nimport lib\n'
	caller := 'fn use() { lib.read() }'
	test := 'fn test_use() { lib.read() }'
	nested := 'module nested\nimport lib\n'
	leaf := 'module leaf\nimport lib\n' + caller
	files := {
		'/app/v.mod':                    manifest
		'/app/member/v.mod':             'Module {}'
		'/app/member/main.v':            'import peer'
		'/app/lib/api.v':                'module lib\npub fn read() {}'
		'/app/peer/base.v':              'module peer'
		'/app/peer/use_windows.v':       peer + 'import nested\n' + caller
		'/app/peer/use_test.v':          peer + test
		'/app/nested/base.v':            'module nested'
		'/app/nested/io_arm64.v':        nested + caller
		'/app/nested/io_linux.v':        nested + 'fn run() { lib.read() }'
		'/app/nested/io_windows_test.v': 'module nested\nimport leaf'
		'/app/leaf/use.v':               leaf
	}
	uri := 'file:///app/lib/api.v'
	fixture := RenameFixture.new(files, uri, '/app')!
	expected := [
		'file:///app/leaf/use.v',
		uri,
		'file:///app/nested/io_arm64.v',
		'file:///app/nested/io_linux.v',
		'file:///app/peer/use_test.v',
		'file:///app/peer/use_windows.v',
	]
	assert fixture.edits(Position{1, 7}, 'load')! == expected
}

fn test_rename_follows_manifest_subdirs_without_workspace_folders() {
	caller := 'module lib\nfn use() { read() }'
	test := 'module lib\nfn test_use() { read() }'
	manifest := "Module { subdirs: ['parts'] }"
	files := {
		'/lib/v.mod':                       manifest
		'/lib/api.v':                       'module lib\npub fn read() {}'
		'/lib/parts/io/use_windows.v':      caller
		'/lib/parts/io/use_windows_test.v': test
	}
	uri := 'file:///lib/api.v'
	fixture := RenameFixture.new(files, uri)!
	expected := [
		uri,
		'file:///lib/parts/io/use_windows.v',
		'file:///lib/parts/io/use_windows_test.v',
	]
	point := Position{1, 7}
	assert fixture.edits(point, 'load')! == expected
	mut fs := fixture.fs
	fs.failures['/lib/parts/io'] = true
	if _ := fixture.edits(point, 'load') {
		assert false
	}
}

fn test_rename_checks_architecture_tests_on_the_declaring_platform() {
	decl := 'module lib\npub fn read() {}'
	files := {
		'/lib/api_linux.v':     decl
		'/lib/api_windows.v':   decl
		'/lib/io_arm64_test.v': 'module lib\nfn load() {}'
	}
	fixture := RenameFixture.new(files, 'file:///lib/api_windows.v')!
	fixture.edits(Position{1, 7}, 'load') or {
		assert err.msg().contains('already declared')
		return
	}
	assert false
}

fn test_rename_requires_coverage_of_relevant_default_sources() {
	files := {
		'/lib/api.v':         'module lib\npub fn read() {}'
		'/lib/use_linux.v':   'module lib\nfn use() {}'
		'/lib/use_default.v': 'module lib\nfn use() { read() }'
	}
	uri := 'file:///lib/api.v'
	fixture := RenameFixture.new(files, uri)!
	point := Position{1, 7}
	if _ := fixture.edits(point, 'load') {
		assert false
	}
	mut store := fixture.session.documents.store
	store.open('file:///lib/io_windows.v', 1, 'module lib')!
	expected := [uri, 'file:///lib/use_default.v']
	assert fixture.edits(point, 'load')! == expected
}

fn test_rename_preserves_standalone_script_ownership() {
	content := 'fn read() {}\nfn use() { read() }'
	files := {
		'/app/other.v':   'module main\nfn read() {}'
		'/app/task.vsh':  content
		'/app/sample.vv': content
	}
	config := BuildConfig.from_platform('linux', 'amd64')!
	source := Discovery{ fs: Memory.from_files(files), config: config }
	mut session := Session.new(&Store{}, source)
	session.state = .running
	mut store := session.documents.store
	point := Position{0, 4}
	for uri in ['file:///app/task.vsh', 'file:///app/sample.vv'] {
		store.open(uri, 1, content)!
		reply := rename_in_workspace(mut session, uri, point, 'load')
		edits := (reply.outcome as Payload).decode[lsp.WorkspaceEdit]()!
		assert edits.changes?.keys() == [uri]
		assert edits.changes?[uri].len == 2
	}
}

fn test_rename_ignores_unrelated_modules_and_limits_private_search() {
	api := 'module lib\npub fn read() {}\nfn write() {}'
	other := 'module other\nfn read() {}'
	files := {
		'/app/v.mod':              'Module {}'
		'/app/lib/api.v':          api
		'/app/other/io_linux.v':   other
		'/app/other/io_default.v': other
	}
	uri := 'file:///app/lib/api.v'
	fixture := RenameFixture.new(files, uri, '/app')!
	point := Position{1, 7}
	assert fixture.edits(point, 'load')! == [uri]
	mut fs := fixture.fs
	caller := 'module other\nimport lib\nfn use() { lib.read() }'
	fs.contents['/app/other/io_default.v'] = caller
	if _ := fixture.edits(point, 'load') {
		assert false
	}
	fs.failures['/app/other'] = true
	assert fixture.edits(Position{2, 4}, 'save')! == [uri]
}

fn test_private_rename_only_checks_candidates_in_the_owner_module() {
	api := 'module lib\nimport dep\nfn write(x dep.Item) {}'
	test := 'module lib\nimport dep\nfn test_io() { write(dep.Item{}) }'
	caller := 'module lib\nimport dep\nfn run() { write(dep.Item{}) }'
	files := {
		'/app/v.mod':             'Module {}'
		'/app/root_test.v':       'module app'
		'/app/lib/api.v':         api
		'/app/lib/api_test.v':    test
		'/app/lib/run_windows.v': caller
		'/app/dep/item.v':        'module dep\npub struct Item {}'
		'/app/dep/item_test.v':   'module dep'
		'/app/dep/item_arm64.v':  'module dep'
	}
	uri := 'file:///app/lib/api.v'
	fixture := RenameFixture.new(files, uri)!
	mut fs := fixture.fs
	fs.failures['/app/root_test.v'] = true
	fs.failures['/app/dep/item_test.v'] = true
	fs.failures['/app/dep/item_arm64.v'] = true
	point := Position{2, 4}
	expected := [
		uri,
		'file:///app/lib/api_test.v',
		'file:///app/lib/run_windows.v',
	]
	assert fixture.edits(point, 'save')! == expected
	fs.failures['/app/dep/item.v'] = true
	if _ := fixture.edits(point, 'save') {
		assert false
	}
}

fn test_unwatched_rename_sees_new_directories_and_imports() {
	files := {
		'/app/v.mod':      'Module {}'
		'/app/lib/api.v':  'module lib\npub fn read() {}'
		'/app/peer/use.v': 'module peer'
	}
	uri := 'file:///app/lib/api.v'
	fixture := RenameFixture.new(files, uri, '/app')!
	point := Position{1, 7}
	assert fixture.edits(point, 'load')! == [uri]
	mut fs := fixture.fs
	header := 'module other\nimport lib\n'
	caller := header + 'fn use() { lib.read() }'
	test := header + 'fn test_use() { lib.read() }'
	fs.directories['/app'] << 'other'
	fs.directories['/app/other'] = ['use_windows.v', 'io_windows_test.v']
	fs.contents['/app/other/use_windows.v'] = caller
	fs.contents['/app/other/io_windows_test.v'] = test
	fs.contents['/app/peer/use.v'] = 'import lib\nfn use() { lib.read() }'
	expected := [
		uri,
		'file:///app/other/io_windows_test.v',
		'file:///app/other/use_windows.v',
		'file:///app/peer/use.v',
	]
	assert fixture.edits(point, 'load')! == expected
	fs.failures['/app/other'] = true
	if _ := fixture.edits(point, 'load') {
		assert false
	}
}
