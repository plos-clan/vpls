module server

import modules.testkit.io { TempDir }
import modules.testkit.protocol { SymbolModel, DocumentMethod }
import os
import modules.host { Toolchain }
import modules.lsp { LinkSupport, NavigationCapabilities }
import modules.project { LocalPath, Module }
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
	root := @VMODROOT + '/build/reference-roots-${os.getpid()}'
	for dir in ['a', 'dep', 'c'] {
		os.mkdir_all(root + '/' + dir)!
	}
	defer { os.rmdir_all(root) or { panic(err) } }
	os.write_file(root + '/v.mod', 'Module {}')!
	os.write_file(root + '/c/v.mod', "Module { base_url: '..' }")!
	definition := 'module dep\npub struct Image {}\npub fn (i Image) find() {}'
	caller := 'import dep\nfn use(x dep.Image) { x.find() }'
	other := 'module c\nfn use(x Item) { x.find() }'
	os.write_file(root + '/dep/item.v', definition)!
	os.write_file(root + '/a/item.v', caller)!
	os.write_file(root + '/c/item.v', other)!
	mut session := Session.new(&Store{}, Toolchain.system()!.workspace)
	session.state = .running
	session.documents.folders = [LocalPath(root).workspace_root()!]
	uri := 'file://' + root + '/a/item.v'
	view := session.documents.view(uri)!
	point := view.text.position(caller.index('find')?, .utf16)!
	other_uri := 'file://' + root + '/c/item.v'
	other_id := session.documents.store.open(other_uri, 1, other)!
	first := references.at(mut session, uri, point)
	assert (first.outcome as Payload).decode[[]lsp.Location]()!.len == 2
	session.documents.lost[other_id] = 2
	invalid := references.at(mut session, uri, point)
	assert (invalid.outcome as Payload).decode[[]lsp.Location]()!.len == 2
	session.documents.lost.delete(other_id)

	alias := 'module c\nimport dep\npub type Item = dep.Image'
	session.documents.store.open('file://' + root + '/c/alias.v', 1, alias)!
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
	root := TempDir.create('contexts')!
	defer { root.remove() }
	shared := root + '/shared'
	shared_uri := root.uri() + '/shared/item.v'
	os.mkdir_all(shared)!
	contract := 'module shared\nimport dep\npub fn use(x dep.Item) {}'
	os.write_file(shared + '/item.v', contract)!
	mut folders := []string{}
	for name in ['one', 'two'] {
		path := root + '/' + name
		os.mkdir_all(path + '/dep')!
		os.write_file(path + '/v.mod', 'Module {}')!
		os.write_file(path + '/dep/item.v', 'module dep\npub struct Item {}')!
		caller := 'import shared\nfn f() { shared.use() }'
		os.write_file(path + '/main.v', caller)!
		folders << path
	}
	mut session := Session.new(&Store{}, Toolchain.system()!.workspace)
	session.state = .running
	session.documents.folders = folders.map(LocalPath(it).workspace_root()!)
	assert SymbolModel.search(mut session, 'Item')!.len == 2
	for folder in folders {
		uri := LocalPath.uri(folder + '/dep/item.v')!
		result := references.at(mut session, uri, Position{1, 12})
		hits := (result.outcome as Payload).decode[[]lsp.Location]()!
		expected := [uri, shared_uri]
		assert hits.map(it.uri) == expected.sorted()
		response := rename_in_workspace(mut session, uri, Position{1, 12}, 'Record')
		failure := response.outcome as RemoteError
		assert failure.code == -32803
		assert failure.message.contains('workspace contexts')
	}

	uri := LocalPath.uri(folders[0] + '/main.v')!
	result := rename_in_workspace(mut session, uri, Position{1, 17}, 'visit')
	edit := (result.outcome as Payload).decode[lsp.WorkspaceEdit]()!
	mut files := folders.map(LocalPath.uri(it + '/main.v')!)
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

fn test_rename_resolves_each_test_in_its_own_module() {
	root := TempDir.create('tests')!
	defer { root.remove() }
	base := root + '/lib/dep/'
	os.mkdir_all(base)!
	os.write_file(root + '/v.mod', 'Module {}')!
	decl := 'module dep\npub fn read() {}'
	os.write_file(base + 'item.v', decl)!
	os.write_file(base + 'empty_test.v', '')!
	external := 'import dep\nfn test_use() { dep.read() }'
	internal := 'module dep\nfn test_use() { read() }'
	shadow := 'module dep_test\nfn read() {}\nfn test_use() { read() }'
	os.write_file(base + 'public_test.v', external)!
	os.write_file(base + 'private_test.v', internal)!
	os.write_file(base + 'shadow_test.v', shadow)!
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	session.state = .running
	session.documents.folders = [LocalPath(root).workspace_root()!]
	uri := LocalPath.uri(base)!
	caller := uri + 'public_test.v'
	source := uri + 'item.v'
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
