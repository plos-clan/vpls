module server

import json2
import modules.task
import modules.hir { Span }
import modules.testkit.io { Memory, TempDir }
import modules.testkit.protocol { SymbolModel }
import modules.host { Disk, Toolchain }
import modules.project {
	BuildConfig,
	Discovery,
	WorkspaceInputs,
	WorkspaceRoots,
}
import modules.lsp { DocumentIdentifier, InputPosition, PositionParams }
import modules.rpc { Codec, Id, Notification, Payload, Request, Response }
import modules.text { Edit }
import modules.vfs { FileId, Store }
import os

struct DemandFixture {
	root TempDir
	main string
	uri  string
}

fn DemandFixture.new() !DemandFixture {
	root := TempDir.create('demand')!
	os.mkdir_all(root + '/dep')!
	os.mkdir_all(root + '/other')!
	os.mkdir_all(root + '/caller')!
	os.write_file(root + '/v.mod', "Module { name: 'demand' }")!
	os.write_file(root + '/dep/item.v', 'module dep\npub struct Item {}')!
	os.write_file(root + '/other/item.v', 'module other\npub struct Other {}')!
	caller := 'module caller\nimport dep\nfn caller(x dep.Item) {}'
	os.write_file(root + '/caller/item.v', caller)!
	main := 'module main\nimport dep\nfn work(x dep.Item) { y := x\n use(y) }'
	os.write_file(root + '/main.v', main)!
	return DemandFixture{root, main, root.uri() + '/main.v'}
}

fn (f DemandFixture) folders(children ...string) !WorkspaceRoots {
	mut paths := [string(f.root)]
	for child in children { paths << f.root + '/' + child }
	return TempDir.folders(paths)
}

fn (f DemandFixture) session(extra ...string) !&Session {
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	session.documents.folders = f.folders(...extra)!
	session.state = .running
	return session
}

fn (f DemandFixture) query(mut session Session) !ProjectPosition {
	view := session.documents.view(f.uri)!
	snapshot := view.text
	offset := snapshot.content.index('Item') or { return error('missing Item') }
	position := snapshot.position(offset, .utf16)!
	document := DocumentIdentifier{f.uri}
	line := position.line.str()
	character := position.character.str()
	point := InputPosition{line, character}
	position_params := PositionParams{document, point}
	positioned := session.position(position_params)!
	return positioned.resolve()
}

fn test_listing_document_links_skips_project_discovery() {
	mut store := &Store{}
	provider := ObservedWorkspace.system()!
	mut session := Session.new(store, provider)
	session.state = .running
	uri := 'untitled:links'
	id := store.open(uri, 1, 'module main\nimport dep\nimport broken.')!
	method := protocol.DocumentMethod{ name: 'documentLink' }
	reply := method.at(mut session, uri, text.Position{})
	payload := reply.outcome as Payload
	items := payload.decode[[]lsp.DocumentLink[text.Range]]()!
	assert items.len == 1 && items[0].target == none
	bounds := text.Range{text.Position{1, 7}, text.Position{1, 10}}
	assert items[0].range == bounds
	assert items[0].data? == lsp.FileAnchor{id, store.visible_revision()}
	assert provider.reads.resolved.len == 0
	assert session.documents.projects.cached(id) == none
}

fn test_resolving_import_links_uses_only_the_module_graph() {
	body := 'module main\nimport dep as local\nimport absent'
	files := {
		'/app/v.mod':            "Module { name: 'app' }"
		'/app/main.v':           'module main'
		'/app/io_nix.c.v':       body
		'/app/io_windows.c.v':   'module main'
		'/app/dep/os_linux.v':   'module dep'
		'/app/dep/os_windows.v': 'module dep'
	}
	config := BuildConfig.from_platform('windows', 'amd64')!
	source := Discovery{ fs: Memory.from_files(files), config: config }
	mut session := Session.new(&Store{}, source)
	session.state = .running
	mut d := &session.documents
	uri := 'file:///app/io_nix.c.v'
	main_uri := 'file:///app/main.v'
	d.store.open(main_uri, 1, 'module main')!
	id := d.store.open(uri, 1, body)!
	read := WorkspaceRead.open(mut d, .dependencies)!
	assert uri in read.graph.files
	assert read.graph.module_for(uri) == none
	main := read.graph.module_for(main_uri)?
	assert main.import_uri('dep') == none
	program := main.select(project.Reachability.dependencies)!
	expected := ['file:///app/io_windows.c.v', main_uri]
	assert program.len == 1
	assert program[0].files == expected
	list := protocol.DocumentMethod{ name: 'documentLink' }
	reply := list.at(mut session, uri, text.Position{})
	payload := reply.outcome as Payload
	links := payload.decode[[]lsp.DocumentLink[text.Range]]()!
	assert links.len == 2
	method := 'documentLink/resolve'
	request := Request{Id(i32(1)), method, Payload.from(links[0])}
	response := session.handle(request) as Response
	found := response.outcome as Payload
	link := found.decode[lsp.DocumentLink[text.Range]]()!
	assert link.target? == 'file:///app/dep/os_linux.v'
	absent := Request{ ...request, params: Payload.from(links[1]) }
	missing := session.handle(absent) as Response
	assert (missing.outcome as rpc.RemoteError).code == -32803
	assert session.documents.projects.cached(id) == none
}

fn test_implementation_of_concrete_type_skips_unimported_modules() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	view := session.documents.view(fixture.uri)!
	point := view.text.position(fixture.main.index('Item')?, .utf16)!
	method := protocol.DocumentMethod{ name: 'implementation' }
	reply := method.at(mut session, fixture.uri, point)
	assert (reply.outcome as Payload).to_json() == '[]'
	other := fixture.root.uri() + '/other/item.v'
	assert session.documents.store.id(other) == none
}

fn test_completion_keeps_semantic_projects_and_needs_no_local_world() {
	mut store := &Store{}
	root := store.set_disk('untitled:first', 'fn first() {}')!
	content := 'fn second(value int) { use(va) }'
	id := store.open('untitled:second', 1, content)!
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	inputs := [project.Module[FileId]{'app', [root, id]}]
	session_workspace.groups = [inputs]
	session.documents.projects.structure++
	before := session.documents.project(store.view(id)!)!
	offset := content.index('va)')? + 2
	packet := '{"jsonrpc":"2.0","id":1,' +
		'"method":"textDocument/completion","params":{' +
		'"textDocument":{"uri":"untitled:second"},' +
		'"position":{"line":0,"character":${offset}}}}'
	response := session.handle(Codec{}.decode(packet)!) as Response
	report := (response.outcome as Payload).decode[lsp.CompletionList]()!
	assert report.items.map(it.label) == ['value']
	after := session.documents.projects.cached(root)?
	assert voidptr(after) == voidptr(before)
}

fn test_open_modules_keep_independent_discovery_and_project_queries() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	first := documents.store.open(fixture.uri, 1, fixture.main)!
	other_uri := fixture.root.uri() + '/other/item.v'
	other_text := os.read_file(fixture.root + '/other/item.v')!
	second := documents.store.open(other_uri, 1, other_text)!
	a := documents.project(documents.store.view(first)!)!
	b := documents.project(documents.store.view(second)!)!
	reads := provider.reads.resolved.len
	assert reads == 2
	for _ in 0 .. 4 {
		left := documents.store.view(first)!
		right := documents.store.view(second)!
		assert voidptr(documents.project(left)!) == voidptr(a)
		assert voidptr(documents.project(right)!) == voidptr(b)
	}
	assert provider.reads.resolved.len == reads
	detached := fixture.root.uri() + '/caller/scratch.v'
	documents.store.open(detached, 1, 'module caller')!
	left := documents.store.view(first)!
	assert voidptr(documents.project(left)!) == voidptr(a)
	assert provider.reads.resolved.len == reads
	documents.store.close(detached)!
	documents.store.change(other_uri, 2, [Edit{ text: other_text + '\n' }],
		.utf16)!
	current := documents.project(documents.store.view(first)!)!
	offset := fixture.main.index('Item')?
	assert current.definition(first, offset) == a.definition(first, offset)
	assert provider.reads.resolved.len == reads
	documents.close_file(other_uri)!
	assert documents.projects.cached(second) == none
	assert documents.projects.cached(first) != none
}

fn test_bound_calls_skip_export_discovery() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	body := 'fn ready() {}\nfn run() { ready() }'
	session.documents.store.open(fixture.uri, 1, body)!
	view := session.documents.view(fixture.uri)!
	start := body.last_index('ready')?
	selection := Span{start, start + 'ready'.len}
	edits := CodeActions{view, &session.documents, session.versioned_edits}
	assert edits.imports(selection)!.len == 0
	assert session.documents.imports.scopes.len == 0
}

fn test_imports_and_analysis_follow_the_focused_target() {
	files := {
		'/app/v.mod':            "Module { name: 'app' }"
		'/app/io_windows.v':     'module main'
		'/app/io_nix.c.v':       'module main'
		'/app/main.v':           'module main'
		'/app/io_linux.arm64.v': 'module main'
		'/app/dep/os_windows.v': 'module dep'
		'/app/dep/os_linux.v':   'module dep'
		'/app/dep/cpu_amd64.v':  'module dep'
		'/app/dep/cpu_arm64.v':  'module dep'
	}
	disk := Memory.from_files(files)
	config := BuildConfig.from_platform('windows', 'amd64')!
	source := Discovery{ fs: disk, config: config }
	mut session := Session.new(&Store{}, source)
	mut d := &session.documents
	names := ['io_windows.v', 'io_nix.c.v', 'io_linux.arm64.v', 'main.v']
	uris := names.map('file:///app/' + it)
	for uri in uris { d.store.open(uri, 1, 'module main\nimport dep')! }
	windows := ['cpu_amd64.v', 'os_windows.v']
	linux := ['cpu_amd64.v', 'os_linux.v']
	arm := ['cpu_arm64.v', 'os_linux.v']
	expected := [windows, linux, arm, windows, linux]
	for i, slot in [0, 1, 2, 3, 1] {
		uri := uris[slot]
		view := d.view(uri)!
		snapshot := d.project(view)!
		mut request := ExportRequest.open(mut d, uri)!
		group := request.resolve('dep')?
		paths := expected[i].map('file:///app/dep/' + it)
		assert group.files == paths
		assert request.paths.files.len == paths.len
		assert paths.all(it in request.paths.files)
		ids := d.store.loaded(paths)!
		assert ids.all(snapshot.source(it) != none)
	}
	assert d.imports.scopes.len == 3
}

fn test_auto_import_tracks_transitive_cycles_across_directories() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	base := fixture.root.uri()
	mut session := fixture.session()!
	session.completion_options = lsp.CompletionOptions{
		auto_import:   true
		label_details: true
	}
	mut store := session.documents.store
	main := 'module main\nfn probe(x ProbeResult) {}'
	store.open(fixture.uri, 1, main)!
	caller := base + '/caller/item.v'
	body := 'module caller\nfn probe(x ProbeResult) {}'
	store.open(caller, 1, body)!
	other := base + '/other/item.v'
	lib := 'module other\nimport dep\npub struct ProbeResult {}'
	store.open(other, 1, lib)!
	dep := base + '/dep/item.v'
	clean := 'module dep\nstruct Private {}'
	store.open(dep, 1, clean)!
	method := protocol.DocumentMethod{ name: 'completion' }
	point := text.Position{1, 'fn probe(x ProbeResult'.len}
	cycle := 'module dep\nimport caller\nstruct Private {}'
	headers := [clean, cycle, clean]
	name := 'ProbeResult'
	for i, header in headers {
		store.change(dep, i + 2, [Edit{ text: header }], .utf16)!
		for uri in [caller, fixture.uri] {
			reply := method.at(mut session, uri, point)
			payload := reply.outcome as Payload
			list := payload.decode[lsp.CompletionList]()!
			hits := list.items.filter(it.label == name)
			allowed := uri == fixture.uri || header == clean
			assert hits.len == int(allowed)
		}
	}
}

fn test_deferred_import_resolves_after_eviction_and_rechecks_the_file() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	path := fixture.root + '/other/item.v'
	lib := 'module other\npub struct DeferredImport {}'
	os.write_file(path, lib)!
	mut session := fixture.session()!
	session.completion_options = lsp.CompletionOptions{
		auto_import:   true
		label_details: true
		detail:        .resolve
		docs:          .resolve
	}
	mut d := &session.documents
	source := 'module main\nfn probe(x DeferredImport) {}'
	d.store.open(fixture.uri, 1, source)!
	session.prime_workspace()!
	uri := TempDir.file_uri(path)!
	assert d.imports.includes(uri)
	method := protocol.DocumentMethod{ name: 'completion' }
	point := text.Position{1, 'fn probe(x DeferredImport'.len}
	reply := method.at(mut session, fixture.uri, point)
	list := (reply.outcome as Payload).decode[lsp.CompletionList]()!
	offers := list.items.filter(it.label == 'DeferredImport')
	assert offers.len == 1
	assert d.store.find(uri, .loaded) == none
	params := Payload.from(offers[0])
	method_name := 'completionItem/resolve'
	resolve := rpc.Request{rpc.Id(i32(1)), method_name, params}
	d.files.budget(0)
	for _ in 0 .. 2 {
		response := session.handle(resolve) as Response
		payload := response.outcome as Payload
		item := payload.decode[lsp.CompletionItem]()!
		assert item.detail?.contains('struct DeferredImport')
		assert item.extra_edits?.len == 1
		assert d.store.find(uri, .loaded) == none
	}
	os.write_file(path, lib.replace('{}', '{ value int }'))!
	stale := session.handle(resolve) as Response
	assert (stale.outcome as rpc.RemoteError).code == -32801
}

fn test_import_edits_refresh_closure_and_close_restores_disk() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	before := documents.project(documents.store.view(id)!)!
	offset := fixture.main.index('Item')?
	assert before.definition(id, offset) != none
	changed := 'import other\nfn work(x other.Other) {}'
	edit := Edit{ text: changed }
	documents.store.change(fixture.uri, 2, [edit], .utf16)!
	after := documents.project(documents.store.view(id)!)!
	other_uri := fixture.root.uri() + '/other/item.v'
	other := documents.store.id(other_uri)?
	assert after.source(other) != none
	assert after.definition(id, changed.index('Other')?) != none
	documents.close_file(fixture.uri)!
	closed := documents.view(fixture.uri)!
	assert closed.text.content == fixture.main
	restored := documents.project(closed)!
	assert restored.definition(closed.id, offset) != none
	assert restored.source(other) == none
}

fn test_global_references_load_callers_without_expanding_interactive_project() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	query := fixture.query(mut session)!
	locations := query.references(.all)!
	assert locations.len == 3
	caller_uri := fixture.root.uri() + '/caller/item.v'
	assert locations.any(it.uri == caller_uri)
	assert documents.files.cached(documents.store.id(caller_uri)?) != none
	current := documents.project(documents.store.view(id)!)!
	assert current.source(id)?.view.text == query.project.source(id)?.view.text
}

fn test_loose_document_loads_real_dependencies_without_workspace_inventory() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	current := documents.project(documents.store.view(id)!)!
	offset := fixture.main.index('Item')?
	link := current.definition(id, offset)?
	target := current.source(link.target.symbol.owner.file)?
	assert target.view.uri == fixture.root.uri() + '/dep/item.v'
	assert documents.graph == none
}

fn test_unrelated_unsynchronized_document_does_not_block_dependency_query() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	unrelated := 'untitled:unrelated'
	documents.store.open(unrelated, 1, 'fn unfinished(')!
	documents.lost[documents.store.id(unrelated)?] = 2
	current := documents.project(documents.store.view(id)!)!
	assert current.definition(id, fixture.main.index('Item')?) != none
	other := documents.store.id(unrelated)?
	assert documents.files.cached(other) == none
}

fn test_private_callers_survive_cache_release_and_an_unsynchronized_importer() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	path := fixture.root + '/dep/item.v'
	code := 'module dep\nfn leaf() {}\npub fn entry() { leaf() }'
	os.write_file(path, code)!
	mut client := protocol.Client.workspace(fixture.root.uri())!
	importer := client.store.open(fixture.uri, 1, fixture.main)!
	client.session.documents.lost[importer] = 2
	prepare := protocol.DocumentMethod{ name: 'prepareCallHierarchy' }
	uri := TempDir.file_uri(path)!
	reply := prepare.at(mut client.session, uri, text.Position{1, 3})
	nodes := (reply.outcome as Payload).decode[[]lsp.HierarchyItem]()!
	assert nodes.len == 1
	client.session.documents.files.release(client.store.id(uri)?)
	item := Payload.from(nodes[0]).to_json()
	calls := client.request('callHierarchy/incomingCalls', '{"item":${item}}')!
	groups := (calls.outcome as Payload).decode[[]lsp.IncomingCall]()!
	assert groups.map(it.from.name) == ['entry']
}

fn test_querying_dependency_discards_importers_from_interactive_closure() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	before := documents.project(documents.store.view(id)!)!
	dep_uri := fixture.root.uri() + '/dep/item.v'
	dependency := documents.store.id(dep_uri)?
	assert before.source(dependency) != none
	current := documents.project(documents.store.view(dependency)!)!
	assert current.source(id) == none
	assert current.source(dependency) != none
	assert before.source(id) != none
}

fn test_symbols_remain_available_after_switching_dependency_roots() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	fixture.query(mut session)!
	mut documents := &session.documents
	main := documents.store.id(fixture.uri)?
	previous := documents.files.cached(main)?
	dep_uri := fixture.root.uri() + '/dep/item.v'
	dependency := documents.store.id(dep_uri)?
	current := documents.project(documents.store.view(dependency)!)!
	assert current.source(main) == none
	assert voidptr(documents.files.cached(main)?) == voidptr(previous)
	documents.files.budget(0)
	documents.trim()
	assert documents.files.cached(main) == none
	rows := SymbolModel.search(mut session, 'work')!
	assert rows.len == 1
	assert rows[0].location.uri == fixture.uri
}

fn test_reference_candidates_skip_unrelated_files_and_reject_homonyms() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	documents.store.open(fixture.uri, 1, fixture.main)!
	os.rm(fixture.root + '/other/item.v')!
	query := fixture.query(mut session)!
	assert query.references(.all)!.len == 3
	uri := fixture.root.uri() + '/other/item.v'
	content := 'module other\nstruct Item {}\nfn use(x Item) {}'
	documents.store.open(uri, 1, content)!
	updated := fixture.query(mut session)!
	found := updated.references(.all)!
	assert found.len == 3
	assert found.all(it.uri != uri)
}

fn test_references_include_declaration_without_index_candidates() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	mut documents := &session.documents
	uri := fixture.root.uri() + '/other/item.v'
	view := documents.view(uri)!
	position := view.text.position(view.text.content.index('Other')?, .utf16)!
	document := DocumentIdentifier{uri}
	line := position.line.str()
	character := position.character.str()
	point := InputPosition{line, character}
	params := PositionParams{document, point}
	requested := session.position(params)!
	query := requested.resolve()!
	found := query.references(.all)!
	assert found.len == 1
	assert found[0].uri == uri
	assert query.references(.uses)!.len == 0
}

fn test_reference_sync_validation_is_limited_to_candidate_dependencies() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	documents.store.open(fixture.uri, 1, fixture.main)!
	uri := fixture.root.uri() + '/other/item.v'
	documents.store.open(uri, 1, 'struct Other {}')!
	documents.lost[documents.store.id(uri)?] = 2
	query := fixture.query(mut session)!
	assert query.references(.all)!.len == 3
	caller := fixture.root.uri() + '/caller/item.v'
	content := 'import dep\nfn call(x dep.Item) {}'
	documents.store.open(caller, 1, content)!
	updated := fixture.query(mut session)!
	assert updated.references(.all)!.len == 3
	documents.lost[documents.store.id(caller)?] = 2
	if _ := updated.references(.all) {
		assert false
	} else {
		assert err.code() == int(rpc.Code.content_modified)
	}
}

fn test_watched_files_refresh_symbols_references_and_keep_old_snapshots() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller', 'other')!
	mut documents := &session.documents
	session.documents.store.open(fixture.uri, 1, fixture.main)!
	before := fixture.query(mut session)!
	assert before.references(.all)!.len == 3
	path := fixture.root + '/other/item.v'
	uri := TempDir.file_uri(path)!
	os.write_file(path, 'import dep\nfn added(x dep.Item) {}')!
	packet := '{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles",' +
		'"params":{"changes":[{"uri":"' + uri + '","type":2}]}}'
	note := Codec{}.decode(packet)! as Notification
	session.documents.synchronize(note)!
	rows := SymbolModel.search(mut session, 'added')!
	assert rows.len == 1
	assert rows[0].location.uri == uri
	updated := fixture.query(mut session)!
	assert updated.references(.all)!.len == 4
	references := before.project.references(before.file, before.offset)
	assert references.items.len == 2
	os.rm(path)!
	deleted := packet.replace('"type":2', '"type":3')
	session.documents.synchronize(Codec{}.decode(deleted)! as Notification)!
	assert SymbolModel.search(mut session, 'added')!.len == 0
	after := fixture.query(mut session)!
	assert after.references(.all)!.len == 3
}

fn test_watch_registration_follows_client_capability_and_reports_failure() {
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	packet := '{"jsonrpc":"2.0","id":1,"method":"initialize",' +
		'"params":{"capabilities":{"workspace":{"didChangeWatchedFiles":' +
		'{"dynamicRegistration":true}}}}}'
	session.handle(Codec{}.decode(packet)!)
	note := Notification{'initialized', none}
	action := session.handle(note) as rpc.Request
	assert session.documents.directories == none
	assert action.method == 'client/registerCapability'
	encoded := Codec{}.decode(action.encode())! as rpc.Request
	params := encoded.params?.decode[lsp.RegistrationParams]()!
	assert params.registrations.len == 1
	registration := params.registrations[0]
	assert registration.method == 'workspace/didChangeWatchedFiles'
	watchers := registration.register_options.watchers
	assert watchers.any(it.glob_pattern.contains('.gitignore'))
	rejected := '{"jsonrpc":"2.0","id":"workspace-files",' +
		'"error":{"code":-32601,"message":"unavailable"}}'
	failure := session.handle(Codec{}.decode(rejected)!) as Notification
	assert failure.method == 'window/logMessage'
	assert session.documents.directories == none
}

fn test_watched_creation_and_disk_changes_preserve_open_overlays() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('other')!
	path := fixture.root + '/extra.v'
	uri := TempDir.file_uri(path)!
	os.write_file(path, 'struct Added {}')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	assert SymbolModel.search(mut session, 'Added')!.len == 1
	session.documents.store.open(uri, 12, 'struct Overlay {}')!
	os.write_file(path, 'struct Changed {}')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .changed}])!
	assert SymbolModel.search(mut session, 'Changed')!.len == 0
	assert SymbolModel.search(mut session, 'Overlay')!.len == 1
	id := session.documents.store.id(uri)?
	assert session.documents.store.view(id)!.version? == 12
	session.documents.close_file(uri)!
	assert SymbolModel.search(mut session, 'Changed')!.len == 1
}

struct WorkspaceReads {
mut:
	files    []string
	resolved [][]string
}

struct ObservedWorkspace {
	Discovery
	reads &WorkspaceReads
}

fn ObservedWorkspace.system() !ObservedWorkspace {
	workspace := Toolchain.system()!.workspace
	return ObservedWorkspace{
		Discovery: Discovery{ ...workspace, workers: 1 }
		reads:     &WorkspaceReads{}
	}
}

fn (w ObservedWorkspace) read(uri string) !string {
	mut reads := w.reads
	reads.files << uri
	return w.Discovery.read(uri)
}

fn (w ObservedWorkspace) discover(entries WorkspaceInputs) !project.Workspace {
	mut reads := w.reads
	reads.resolved << entries.files
	return w.Discovery.discover(entries)
}

fn test_workspace_discovery_leaves_open_outlines_on_demand() {
	mut store := &Store{}
	uri := 'untitled:active'
	id := store.open(uri, 1, 'module main\nstruct Row { value int }')!
	mut session := Session.new(store, protocol.Workspace{ store: store })
	session.state = .running
	WorkspaceRead.open(mut session.documents, .symbols)!
	assert session.documents.files.cached(id) == none
	items := SymbolModel.search(mut session, 'value')!
	assert items.len == 1 && items[0].container_name? == 'Row'
	assert session.documents.files.cached(id) != none
}

fn test_symbol_search_reuses_dependencies_when_opening_a_peer() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	session.documents.folders = fixture.folders()!
	session.state = .running
	SymbolModel.search(mut session, '')!
	graph := session.documents.graph?
	assert fixture.uri in session.documents.symbols.entries

	uri := fixture.root.uri() + '/other/item.v'
	session.documents.store.open(uri, 1, 'fn detached_marker() {}')!
	query := fixture.query(mut session)!
	assert query.project.definition(query.file, query.offset) != none
	items := SymbolModel.search(mut session, 'detached_marker')!
	assert items.map(it.location.uri) == [uri]
	assert session.documents.graph?.local.data == graph.local.data
	assert provider.reads.resolved.len == 1
}

fn test_consumer_graph_reads_open_imports_without_disk_access() {
	files := {
		'/app/main.v':     'module main'
		'/app/dep/item.v': 'module dep'
	}
	mut fs := Memory.from_files(files)
	fs.failures['/app/main.v'] = true
	config := BuildConfig.from_platform('linux', 'amd64')!
	source := Discovery{ fs: fs, config: config }
	mut session := Session.new(&Store{}, source)
	mut d := &session.documents
	d.folders = WorkspaceRoots.new({
		'file:///app': vfs.Path('/app')
	})
	uri := 'file:///app/main.v'
	d.store.open(uri, 1, 'module main\nimport dep')!
	read := WorkspaceRead.open(mut d, .consumers)!
	assert read.import_uri(uri, 'dep')! == 'file:///app/dep/item.v'
	assert read.files[uri]!.disk == none
}

fn test_idle_index_reuses_sources_and_rechecks_dirty_imports() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	session.state = .running
	mut docs := &session.documents
	docs.folders = fixture.folders()!
	uri := fixture.uri
	session.prime_workspace()!
	initial := docs.consumers?
	assert initial.warmed
	assert uri in docs.symbols.entries
	docs.store.open(uri, 1, fixture.main)!
	session.prime_workspace()!
	current := docs.consumers?
	assert voidptr(current) == voidptr(initial)
	edit := Edit{ text: 'module main\nimport other' }
	docs.store.change(uri, 2, [edit], .utf16)!
	read := WorkspaceRead.open(mut docs, .consumers)!
	assert read.graph.files[uri]!.imports.paths[0].path == 'other'
	assert SymbolModel.search(mut session, 'Other')!.len == 1
}

fn test_cross_module_search_limits_test_inputs_to_consumers() {
	api := 'module api\npub struct Item {}\npub fn (x Item) touch() {}'
	foreign := 'import other.api\nfn test_wrong() { api.Item{}.touch() }'
	caller := 'import api\nfn test_call() { api.Item{}.touch() }'
	make := 'pub fn make() api.Item { return api.Item{} }'
	bridge := 'module bridge\nimport api\n' + make
	indirect := 'import bridge\nfn test_call() { bridge.make().touch() }'
	globals := 'module globals\nimport api\n__global g int'
	mut fs := Memory.from_files({
		'/app/v.mod':              'Module {}'
		'/app/api/item.v':         api
		'/app/globals/state.v':    globals
		'/app/spec/run_test.v':    caller
		'/app/spec/use_test.v':    indirect
		'/app/spec/broken_test.v': ''
		'/app/other/api/item.v':   api
		'/app/client/run_test.v':  foreign
		'/lib/bridge/make.v':      bridge
	})
	fs.failures['/app/spec/broken_test.v'] = true
	config := BuildConfig.from_platform('linux', 'amd64')!
	roots := [vfs.Path('/app'), vfs.Path('/lib')]
	source := Discovery.new(fs, config, roots)!
	provider := ObservedWorkspace{source, &WorkspaceReads{}}
	mut session := Session.new(&Store{}, provider)
	mut d := &session.documents
	d.folders = WorkspaceRoots.new({
		'file:///app': vfs.Path('/app')
	})
	uri := 'file:///app/api/item.v'
	id := d.store.open(uri, 1, api)!
	base := d.project(d.store.view(id)!)!
	q := ProjectPosition{d, base, id, api.index('touch')?}
	test := 'file:///app/spec/run_test.v'
	via := 'file:///app/spec/use_test.v'
	unrelated := 'file:///app/client/run_test.v'
	expected := [uri, test, via]
	for _ in 0 .. 2 {
		hits := q.references(.all)!
		assert hits.map(it.uri) == expected
		assert d.store.id(unrelated) == none
	}
	assert provider.reads.resolved.last() == [test, via]
	missing := 'file:///app/client/missing_test.v'
	content := 'import unknown\nfn test_none() {}'
	d.store.open(missing, 1, content)!
	d.reject_change(lsp.VersionedDocument{ uri: missing })
	assert q.references(.all)!.map(it.uri) == expected
	d.close_file(missing)!
	edit := Edit{ text: api + '\nfn other() {}' }
	d.store.change(uri, 2, [edit], .utf16)!
	updated := d.project(d.store.view(id)!)!
	after := ProjectPosition{ ...q, project: updated }
	assert after.references(.all)!.len == expected.len
	assert provider.reads.files.count(it == unrelated) == 1
	fs.contents['/app/client/run_test.v'] = caller
	d.refresh_workspace([lsp.FileEvent{unrelated, .changed}])!
	hits := after.references(.all)!
	assert hits.map(it.uri) == [uri, unrelated, test, via]
}

fn test_reference_filter_rechecks_changed_and_unsaved_tests() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	path := fixture.root + '/dep/extra_test.v'
	uri := TempDir.file_uri(path)!
	decls := 'module dep\npub struct Item {}\npub fn other() {}'
	os.write_file(fixture.root + '/dep/item.v', decls)!
	os.write_file(path, 'module dep')!
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut d := &session.documents
	d.folders = fixture.folders()!
	d.store.open(fixture.uri, 1, fixture.main)!
	query := fixture.query(mut session)!
	for _ in 0 .. 2 {
		assert query.references(.all)!.len == 3
	}
	source := d.view(fixture.root.uri() + '/dep/item.v')!
	offset := decls.index('other')?
	second := ProjectPosition{d, d.project(source)!, source.id, offset}
	assert second.references(.all)!.len == 1
	assert provider.reads.files.count(it == uri) == 1
	assert d.store.id(uri) == none
	d.store.open(uri, 1, 'module dep')!
	assert query.references(.all)!.len == 3
	assert !provider.reads.resolved.any(uri in it)
	body := 'module dep\nfn test_use(x Item) {}'
	d.store.change(uri, 2, [Edit{ text: body }], .utf16)!
	assert query.references(.all)!.len == 4
	d.reject_change(lsp.VersionedDocument{ uri: uri })
	if _ := query.references(.all) {
		assert false
	} else {
		assert err.msg() == lost_document.msg()
	}
	d.close_file(uri)!
	d.store.open(uri, 1, body)!
	assert query.references(.all)!.len == 4
	d.close_file(uri)!
	assert query.references(.all)!.len == 3
	os.write_file(path, body)!
	d.refresh_workspace([lsp.FileEvent{uri, .changed}])!
	assert query.references(.all)!.len == 4
}

fn test_implicit_toolchain_dependency_resolves_without_explicit_import() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	os.mkdir(fixture.root + '/builtin')!
	shadow := 'module builtin\npub fn unbuffer_stdout() {}'
	os.write_file(fixture.root + '/builtin/shadow.v', shadow)!
	mut session := fixture.session()!
	content := 'fn main() { unbuffer_stdout()\nexit(0) }'
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, content)!
	current := documents.project(documents.store.view(id)!)!
	expected := {
		'unbuffer_stdout': '/builtin/printing.c.v'
		'exit':            '/builtin/builtin.c.v'
	}
	for name, path in expected {
		link := current.definition(id, content.index(name)?)?
		target := current.source(link.target.symbol.owner.file)?
		assert target.view.uri.ends_with(path)
		selection := link.target.selection
		body := target.view.text.content
		assert body[selection.start..selection.end] == name
	}
	assert documents.symbols.entries.len == 0
}

fn test_import_spelling_changes_keep_the_same_dependency_closure() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	forms := [
		'import dep\nfn work(x dep.Item) {}',
		'import /* changed */ dep\nfn work(x dep.Item) {}',
		'import dep as api\nfn work(x api.Item) {}',
		'import dep { Item }\nfn work(x Item) {}',
	]
	id := documents.store.open(fixture.uri, 1, forms[0])!
	for index, content in forms {
		edit := Edit{ text: content }
		documents.store.change(fixture.uri, index + 2, [edit], .utf16)!
		snapshot := documents.project(documents.store.view(id)!)!
		point := content.last_index('Item')?
		assert snapshot.definition(id, point) != none
		assert provider.reads.resolved == [[fixture.uri]]
	}
	content := 'import other\nfn work(x other.Other) {}'
	edit := Edit{ text: content }
	documents.store.change(fixture.uri, 10, [edit], .utf16)!
	snapshot := documents.project(documents.store.view(id)!)!
	assert snapshot.definition(id, content.last_index('Other')?) != none
	assert provider.reads.resolved == [[fixture.uri], [fixture.uri]]
}

fn test_local_selection_preserves_platform_default_replacement() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	path := fixture.root + '/other/target_default.v'
	os.write_file(path, 'struct Default {}')!
	mut session := fixture.session('other')!
	assert SymbolModel.search(mut session, 'Default')!.len == 1
	native := fixture.root + '/other/target_' + os.user_os() + '.v'
	uri := TempDir.file_uri(native)!
	mut store := session.documents.store
	store.open(uri, 1, 'struct Unsaved {}')!
	test_uri := fixture.root.uri() + '/other/target_test.v'
	store.open(test_uri, 1, 'struct TestOnly {}')!
	assert SymbolModel.search(mut session, 'Default')!.len == 0
	assert SymbolModel.search(mut session, 'Unsaved')!.len == 1
	assert SymbolModel.search(mut session, 'TestOnly')!.len == 0
	view := session.documents.view(test_uri)!
	focused := session.documents.project(view)!
	assert focused.source(view.id) != none
	assert SymbolModel.search(mut session, 'TestOnly')!.len == 0
	store.close(uri)!
	store.close(test_uri)!
	assert SymbolModel.search(mut session, 'Default')!.len == 1
	os.write_file(native, 'struct Native {}')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	assert SymbolModel.search(mut session, 'Default')!.len == 0
	assert SymbolModel.search(mut session, 'Native')!.len == 1
	os.rm(native)!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .deleted}])!
	assert SymbolModel.search(mut session, 'Default')!.len == 1
	assert SymbolModel.search(mut session, 'Native')!.len == 0
}

fn test_failed_summary_refresh_keeps_previous_catalog_and_disk_snapshot() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	before := session.documents.view(fixture.uri)!
	previous := SymbolModel.search(mut session, '')!
	os.write_file(fixture.root + '/main.v', [u8(0xff)].bytestr())!
	event := lsp.FileEvent{fixture.uri, .changed}
	if _ := session.documents.refresh_workspace([event]) {
		assert false
	}
	assert session.documents.store.view(before.id)!.text == before.text
	assert SymbolModel.search(mut session, '')! == previous
}

fn test_local_selection_keeps_initial_hidden_directory_policy() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	path := fixture.root + '/.hidden'
	os.mkdir_all(path)!
	os.write_file(path + '/item.v', 'struct Hidden {}')!
	uri := TempDir.file_uri(path + '/item.v')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	assert SymbolModel.search(mut session, 'Hidden')!.len == 0
	os.write_file(fixture.root + '/.visible.v', 'struct Visible {}')!
	visible := fixture.root.uri() + '/.visible.v'
	session.documents.refresh_workspace([lsp.FileEvent{visible, .created}])!
	assert SymbolModel.search(mut session, 'Visible')!.len == 1
}

fn test_compact_catalog_matches_open_symbols_with_unicode_and_containers() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	content := '/* 中😀 */ struct Container { value int\nother string }\n' +
		'fn (c Container) method() {}'
	os.write_file(fixture.root + '/main.v', content)!
	for encoding in [text.Encoding.utf8, .utf16, .utf32] {
		mut session := fixture.session()!
		session.documents.encoding = encoding
		before := SymbolModel.search(mut session, '')!
		session.documents.store.open(fixture.uri, 1, content)!
		after := SymbolModel.search(mut session, '')!
		assert after == before
	}
}

fn test_unrelated_disk_events_preserve_interactive_project() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	session.documents.store.open(fixture.uri, 1, fixture.main)!
	before := fixture.query(mut session)!
	path := fixture.root + '/other/extra.v'
	uri := TempDir.file_uri(path)!
	os.write_file(path, 'struct Unrelated {}')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	after := fixture.query(mut session)!
	assert voidptr(before.project) == voidptr(after.project)
	items := SymbolModel.search(mut session, 'Unrelated')!
	assert items.map(it.location.uri) == [uri]
}

fn test_disk_creation_updates_previously_missing_import() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	content := 'import missing\nfn f(x missing.Item) {}'
	session.documents.store.open(fixture.uri, 1, content)!
	before := fixture.query(mut session)!
	assert before.project.definition(before.file, before.offset) == none
	os.mkdir_all(fixture.root + '/missing')!
	path := fixture.root + '/missing/item.v'
	uri := TempDir.file_uri(path)!
	os.write_file(path, 'module missing\npub struct Item {}')!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	after := fixture.query(mut session)!
	assert after.project.definition(after.file, after.offset) != none
}

fn test_catalog_updates_merge_batch_and_preserve_query_results() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('other')!
	before := SymbolModel.search(mut session, '')!
	mut events := []lsp.FileEvent{}
	mut added := []string{}
	count := session.documents.workspace_source.workers * 2 + 1
	for index in 0 .. count {
		path := fixture.root + '/other/added_${index}.v'
		os.write_file(path, 'struct Added${index} {}')!
		uri := TempDir.file_uri(path)!
		events << lsp.FileEvent{uri, .created}
		added << path
	}
	session.documents.refresh_workspace(events)!
	expected := events.map(it.uri).sorted()
	cold := SymbolModel.search(mut session, 'Added')!
	assert cold.map(it.location.uri) == expected
	assert SymbolModel.search(mut session, 'Added')! == cold
	for slot, path in added {
		os.rm(path)!
		events[slot] = lsp.FileEvent{events[slot].uri, .deleted}
	}
	session.documents.refresh_workspace(events)!
	assert SymbolModel.search(mut session, '')! == before
}

fn test_notifications_normalize_localhost_and_escaped_uri() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('other')!
	path := fixture.root + '/other/with space.v'
	os.write_file(path, 'struct Canonical {}')!
	expected := fixture.root.uri() + '/other/with%20space.v'
	uri := expected.replace_once('file://', 'file://localhost')
	session.documents.refresh_workspace([lsp.FileEvent{uri, .created}])!
	rows := SymbolModel.search(mut session, 'Canonical')!
	assert rows.len == 1
	assert rows[0].location.uri == expected
	os.rm(path)!
	session.documents.refresh_workspace([lsp.FileEvent{uri, .deleted}])!
	assert SymbolModel.search(mut session, 'Canonical')!.len == 0
}

fn test_local_queries_do_not_load_dependencies_and_semantic_queries_upgrade() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	view := documents.store.view(id)!
	point := fixture.main.last_index('y)')?
	source := documents.files.source(view)!
	control := documents.files.Control
	query := source.local(point, none, control)?
	link := query.link
	assert link.target.selection.start == fixture.main.index('y :=')?
	assert provider.reads.resolved.len == 0
	assert documents.projects.cached(id) == none
	assert query.hover().signature == 'variable y'
	assert query.site.occurrences(documents.files.Control)!.items.len == 2
	completion := source.completions(point + 1, 128, documents.files.Control)!
	assert completion.candidates.len == 1
	item := fixture.main.index('Item')?
	imported := DocumentPosition{source, item, documents}
	resolved := imported.resolve()!
	assert resolved.project.definition(id, imported.offset) != none
	assert provider.reads.resolved == [[fixture.uri]]
	assert documents.files.len() == documents.projects.modules().owners.len
	assert source.local(point, none, control)?.link == link
	second_uri := 'untitled:other-open'
	second := documents.store.open(second_uri, 1, 'fn spare() {}')!
	before_close := provider.reads.resolved.len
	documents.close_file(fixture.uri)!
	assert provider.reads.resolved.len == before_close
	assert documents.projects.cached(id) == none
	assert documents.projects.modules().owners.len > 0
	documents.close_file(second_uri)!
	assert documents.projects.modules().owners.len == 0
	assert source.local(point, none, control)?.link == link
}

fn test_untitled_document_resolves_builtin_without_inventing_a_directory() {
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	content := 'fn main() { unbuffer_stdout() }'
	id := documents.store.open('untitled:virtual.v', 1, content)!
	view := documents.store.view(id)!
	point := content.index('unbuffer_stdout')?
	input := documents.files.source(view)!
	position := DocumentPosition{input, point, documents}
	query := position.resolve()!
	link := query.project.definition(id, point)?
	source := query.project.source(link.target.symbol.owner.file)?
	assert source.view.uri.ends_with('/builtin/printing.c.v')
	assert documents.graph == none
}

fn test_local_edits_reuse_declarations_without_reloading_dependencies() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	before := fixture.query(mut session)!
	dep_uri := fixture.root.uri() + '/dep/item.v'
	dep := documents.store.id(dep_uri)?
	declaration := documents.files.source(documents.store.view(dep)!)!
	content := fixture.main + '\n'
	documents.store.change(fixture.uri, 2, [Edit{ text: content }], .utf16)!
	view := documents.store.view(id)!
	point := content.last_index('y)')?
	local := documents.files.source(view)!
	control := documents.files.Control
	local.local(point, none, control)?
	cached := documents.projects.cached(id) or {
		assert false
		return
	}
	assert voidptr(cached) == voidptr(before.project)
	after := fixture.query(mut session)!
	assert after.project.definition(id, after.offset) != none
	assert provider.reads.resolved == [[fixture.uri]]
	current := documents.files.source(documents.store.view(dep)!)!
	assert current.view.text == declaration.view.text
	assert before.project.definition(id, before.offset) != none
}

fn test_closing_last_unrelated_document_releases_disk_project() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	query := fixture.query(mut session)!
	assert query.project.definition(query.file, query.offset) != none
	mut documents := &session.documents
	uri := 'untitled:unrelated'
	id := documents.store.open(uri, 1, 'fn spare() {}')!
	documents.close_file(uri)!
	assert documents.projects.cached(FileId(0)) == none
	assert documents.projects.modules().owners.len == 0
	assert query.project.definition(query.file, query.offset) != none
	restored := fixture.query(mut session)!
	assert restored.project.definition(restored.file, restored.offset) != none
}

fn test_rootless_references_include_virtual_documents() {
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	content := 'fn main() { unbuffer_stdout() }'
	uri := 'untitled:references.v'
	id := documents.store.open(uri, 1, content)!
	view := documents.store.view(id)!
	point := content.index('unbuffer_stdout')?
	input := documents.files.source(view)!
	position := DocumentPosition{input, point, documents}
	query := position.resolve()!
	origin_range := view.text.position(point, .utf16)!
	end := view.text.position(point + 'unbuffer_stdout'.len, .utf16)!
	call := lsp.Location{uri, text.Range{origin_range, end}}
	expected := [call]
	actual := query.references(.uses)!
	assert actual.filter(it.uri == uri) == expected
}

fn test_discovery_never_promotes_unsaved_import_text_to_disk() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session()!
	mut documents := &session.documents
	id := documents.store.open(fixture.uri, 1, fixture.main)!
	fixture.query(mut session)!
	changed := 'import other\nfn work(x other.Other) {}'
	documents.store.change(fixture.uri, 2, [Edit{ text: changed }], .utf16)!
	current := documents.project(documents.store.view(id)!)!
	assert current.definition(id, changed.index('Other')?) != none
	documents.close_file(fixture.uri)!
	reopened := documents.view(fixture.uri)!
	assert reopened.text.content == fixture.main
	assert os.read_file(fixture.root + '/main.v')! == fixture.main
	original := fixture.query(mut session)!
	link := original.project.definition(original.file, original.offset)?
	target := original.project.source(link.target.symbol.owner.file)?
	assert target.view.uri.ends_with('/dep/item.v')
}

fn test_rootless_references_keep_the_closed_requesting_module() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := Session.new(&Store{}, Toolchain.system()!.workspace)
	mut documents := &session.documents
	id := session.documents.store.open(fixture.uri, 1, fixture.main)!
	fixture.query(mut session)!
	session.documents.close_file(fixture.uri)!
	query := fixture.query(mut session)!
	actual := query.references(.all)!
	uris := actual.map(it.uri).sorted()
	expected := [fixture.root.uri() + '/dep/item.v', fixture.uri]
	assert uris == expected.sorted()
}

fn test_unreachable_manifest_does_not_block_references() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	other := fixture.root + '/other'
	content := 'module other\nfn unrelated(item int) {}'
	os.write_file(other + '/item.v', content)!
	os.write_file(other + '/v.mod', 'not a manifest')!
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	query := fixture.query(mut session)!
	found := query.references(.all)!
	expected := [
		fixture.root.uri() + '/caller/item.v',
		fixture.root.uri() + '/dep/item.v',
		fixture.uri,
	]
	assert found.map(it.uri) == expected
	assert found.len == 3
	uri := TempDir.file_uri(other + '/item.v')!
	assert documents.store.id(uri) == none
}

fn test_empty_manifest_is_a_project_boundary_for_reference_candidates() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	other := fixture.root + '/other'
	os.write_file(other + '/item.v', 'module other\nstruct Item {}')!
	os.write_file(other + '/v.mod', '')!
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	query := fixture.query(mut session)!
	found := query.references(.all)!
	assert found.len == 3
	uri := TempDir.file_uri(other + '/item.v')!
	assert !found.any(it.uri == uri)
}

fn test_reference_body_edits_reuse_discovery_but_new_members_revalidate() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	session.documents.folders = fixture.folders('caller')!
	mut store := session.documents.store
	store.open(fixture.uri, 1, fixture.main)!
	before := fixture.query(mut session)!
	expected := before.references(.all)!
	assert expected.len == 3
	resolved := provider.reads.resolved.len
	edited := fixture.main + '\n// 中😀'
	store.change(fixture.uri, 2, [Edit{ text: edited }], .utf16)!
	after := fixture.query(mut session)!
	assert after.references(.all)! == expected
	assert provider.reads.resolved.len == resolved
	uri := fixture.root.uri() + '/new.v'
	store.open(uri, 1, 'module main\nfn extra() {}')!
	added := fixture.query(mut session)!
	assert added.references(.all)! == expected
	assert provider.reads.resolved.len > resolved
	changed := fixture.main.replace('import dep', 'import other as dep')
	store.change(fixture.uri, 3, [Edit{ text: changed }], .utf16)!
	retargeted := fixture.query(mut session)!
	assert retargeted.references(.all)!.len == 0
}

fn test_import_added_on_disk_or_in_overlay_adds_a_caller() {
	for overlay in [false, true] {
		fixture := DemandFixture.new()!
		defer { fixture.root.remove() }
		path := fixture.root + '/other/item.v'
		uri := TempDir.file_uri(path)!
		os.write_file(path, 'fn unrelated(item int) {}')!
		mut session := fixture.session('caller', 'other')!
		mut documents := &session.documents
		before := fixture.query(mut session)!
		assert before.references(.all)!.len == 3
		content := 'module other\nimport dep\nfn added(x dep.Item) {}'
		packet := '{"jsonrpc":"2.0","method":' +
			'"workspace/didChangeWatchedFiles","params":' +
			'{"changes":[{"uri":"' + uri + '","type":2}]}}'
		if overlay {
			session.documents.store.open(uri, 1, content)!
		} else {
			os.write_file(path, content)!
			note := Codec{}.decode(packet)! as Notification
			session.documents.synchronize(note)!
		}
		after := fixture.query(mut session)!
		found := after.references(.all)!
		base := fixture.root.uri()
		caller := base + '/caller/item.v'
		dep := base + '/dep/item.v'
		expected := [caller, dep, fixture.uri, uri]
		assert found.map(it.uri) == expected
	}
}

fn test_reference_target_positions_and_options_preserve_the_import_closure() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	session.documents.folders = fixture.folders('caller')!
	mut store := session.documents.store
	uri := fixture.root.uri() + '/dep/item.v'
	content := os.read_file(fixture.root + '/dep/item.v')!
	store.open(uri, 1, content)!
	store.open(fixture.uri, 1, fixture.main)!
	before := fixture.query(mut session)!
	expected := before.references(.all)!
	resolved := provider.reads.resolved.len
	store.change(uri, 2, [Edit{ text: '// 中😀\n' + content }], .utf16)!
	after := fixture.query(mut session)!
	shifted := after.references(.all)!
	assert shifted.map(it.uri) == expected.map(it.uri)
	assert shifted[1].range.start.line == expected[1].range.start.line + 1
	assert provider.reads.resolved.len == resolved
	uses := after.references(.uses)!
	assert uses.len == expected.len - 1
	assert provider.reads.resolved.len == resolved
}

fn test_reference_body_changes_replace_only_the_edited_files_sites() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	documents.folders = fixture.folders()!
	mut store := session.documents.store
	store.open(fixture.uri, 1, fixture.main)!
	query := fixture.query(mut session)!
	before := query.references(.all)!
	unchanged := before.filter(it.uri != fixture.uri)
	resolved := provider.reads.resolved.len
	content := fixture.main.replace('use(y)', 'use(dep.Item{})')
	store.change(fixture.uri, 2, [Edit{ text: content }], .utf16)!
	changed := fixture.query(mut session)!
	after := changed.references(.all)!
	assert after.len == before.len + 1
	assert after.filter(it.uri != fixture.uri) == unchanged
	uses := after.filter(it.uri == fixture.uri)
	starts := [text.Position{2, 14}, text.Position{3, 9}]
	ends := [text.Position{2, 18}, text.Position{3, 13}]
	assert uses.map(it.range.start) == starts
	assert uses.map(it.range.end) == ends
	assert provider.reads.resolved.len == resolved
	store.change(fixture.uri, 3, [Edit{ text: fixture.main }], .utf16)!
	returned := fixture.query(mut session)!
	assert returned.references(.all)! == before
	assert provider.reads.resolved.len == resolved
}

fn test_reference_visibility_changes_rebind_unchanged_consumers() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	mut store := session.documents.store
	uri := fixture.root.uri() + '/dep/item.v'
	content := 'module dep\npub struct Item {}'
	id := store.open(uri, 1, content)!
	before := session.documents.project(store.view(id)!)!
	point := content.index('Item')?
	query := ProjectPosition{documents, before, id, point}
	assert query.references(.all)!.len == 3
	private_text := content.replace('pub struct', 'struct')
	store.change(uri, 2, [Edit{ text: private_text }], .utf16)!
	after := session.documents.project(store.view(id)!)!
	offset := private_text.index('Item')?
	changed := ProjectPosition{documents, after, id, offset}
	found := changed.references(.all)!
	assert found.map(it.uri) == [uri]
	assert found[0].range.start.line == 1
	assert found[0].range.start.character == 7
	assert found[0].range.end.character == 11
}

fn test_reference_scope_is_reused_when_switching_targets_within_its_inputs() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	dep := 'module dep\npub struct Item {}\npub struct Next {}'
	consumer := '\nfn use_next(x dep.Next) {}'
	main := fixture.main + consumer
	caller_path := fixture.root + '/caller/item.v'
	caller := os.read_file(caller_path)! + consumer
	os.write_file(fixture.root + '/dep/item.v', dep)!
	os.write_file(fixture.root + '/main.v', main)!
	os.write_file(caller_path, caller)!
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut documents := &session.documents
	session.documents.folders = fixture.folders('caller')!
	query := fixture.query(mut session)!
	assert query.references(.all)!.len == 3
	resolved := provider.reads.resolved.len
	next := ProjectPosition{ ...query, offset: main.index('Next')? }
	found := next.references(.all)!
	uris := [
		TempDir.file_uri(caller_path)!,
		fixture.root.uri() + '/dep/item.v',
		fixture.uri,
	]
	starts := [text.Position{3, 18}, text.Position{2, 11}, text.Position{4, 18}]
	ends := [text.Position{3, 22}, text.Position{2, 15}, text.Position{4, 22}]
	assert found.map(it.uri) == uris
	assert found.map(it.range.start) == starts
	assert found.map(it.range.end) == ends
	assert provider.reads.resolved.len == resolved
	assert query.references(.all)!.len == 3
	assert provider.reads.resolved.len == resolved
	shadow_uri := fixture.root.uri() + '/caller/shadow.v'
	documents.store.open(shadow_uri, 1, 'module caller\nconst dep = 1')!
	shadowed := next.references(.all)!
	assert shadowed.map(it.uri) == uris[1..]
	assert provider.reads.resolved.len > resolved
}

fn test_symbol_search_preserves_qualified_names_with_trivia() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	content := 'struct Thing {}\nfn Thing /* gap */ . method() {}'
	os.write_file(fixture.root + '/main.v', content)!
	mut session := fixture.session()!
	query := 'Thing.method'
	cold := SymbolModel.search(mut session, query)!
	assert cold.len == 1
	assert cold[0].name == 'Thing.method'
	session.documents.store.open(fixture.uri, 1, content)!
	assert SymbolModel.search(mut session, query)! == cold
}

fn test_bounded_workspace_symbol_search_reuses_resident_files() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	session.documents.folders = fixture.folders()!
	session.state = .running
	expected := SymbolModel.search(mut session, '')!
	mut index := &session.documents.symbols
	budget := index.bytes - 1
	session.documents.symbols = SymbolCatalog{ budget: budget }
	assert SymbolModel.search(mut session, '')! == expected
	for _ in 0 .. 2 {
		provider.reads.files.clear()
		assert SymbolModel.search(mut session, '')! == expected
		assert provider.reads.files.len == 1
	}
	old := lsp.WorkspaceFolder{fixture.root.uri(), 'repo'}
	sub := lsp.WorkspaceFolder{old.uri + '/other', 'other'}
	uri := sub.uri + '/item.v'
	mut docs := &session.documents
	cached := docs.view(uri)!
	event := lsp.WorkspaceFoldersChangeEvent{[sub], [old]}
	params := lsp.DidChangeWorkspaceFoldersParams{event}
	docs.change_folders(Payload.from(params))!
	assert docs.store.find(uri, .loaded)? == cached.id
	other := SymbolModel.search(mut session, '')!
	assert other.map(it.name) == ['Other']
	assert index.entries.len == 1
	assert other[0].location.uri in index.entries
	session.documents.symbols = SymbolCatalog{ budget: 0 }
	assert SymbolModel.search(mut session, '')! == other
	assert index.entries.len == 0
}

fn test_symbol_summaries_reuse_all_positions_across_queries() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	content := '// commentOnly\nstruct Present {}\nfn next() { absent() }'
	os.write_file(fixture.root + '/main.v', content)!
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	session.state = .running
	session.documents.folders = fixture.folders()!
	mut index := &session.documents.symbols
	rejected := 'absent'
	assert SymbolModel.search(mut session, rejected)!.len == 0
	summary := index.entries[fixture.uri]!
	table := (summary.data as &FileSymbols[SymbolTable[u8]]).data
	assert table.rows.len == 2
	assert table.name(0) == 'Present'
	assert table.name(1) == 'next'
	base := fixture.root.uri()
	dirs := ['caller', 'dep', 'other']
	assert provider.reads.files == dirs.map('${base}/${it}/item.v')
	provider.reads.files.clear()
	assert SymbolModel.search(mut session, rejected)!.len == 0
	assert provider.reads.files.len == 0
	query := 'Present'
	found := SymbolModel.search(mut session, query)!
	assert found.len == 1
	assert found[0].name == 'Present'
	assert found[0].location.range.start.line == 1
	complete := index.entries[fixture.uri]!
	again := (complete.data as &FileSymbols[SymbolTable[u8]]).data
	assert again.rows.data == table.rows.data
	assert provider.reads.files.len == 0
	assert session.documents.store.id(fixture.uri) == none
	assert SymbolModel.search(mut session, query)! == found
	assert index.bytes <= index.budget
}

fn test_closed_symbol_coordinates_match_open_files_across_integer_widths() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	for width in [255, 256, 65535, 65536] {
		padding := ' '.repeat(width)
		line := 'struct Outer { /*😀*/ ' + padding + 'value string }'
		content := '\n'.repeat(width) + line
		os.write_file(fixture.root + '/main.v', content)!
		mut session := fixture.session()!
		closed := SymbolModel.search(mut session, 'value')!
		assert closed.len == 1
		field := closed[0]
		assert field.container_name? == 'Outer'
		assert field.location.range.start.line == width
		assert field.location.range.start.character > width
		session.documents.store.open(fixture.uri, 1, content)!
		assert SymbolModel.search(mut session, 'value')! == closed
	}
}

fn test_new_module_input_invalidates_references_without_target_spelling() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	mut session := fixture.session('caller')!
	mut documents := &session.documents
	query := fixture.query(mut session)!
	assert query.references(.all)!.len == 3
	uri := fixture.root.uri() + '/caller/shadow.v'
	documents.store.open(uri, 1, 'module caller\nconst dep = 1')!
	assert query.references(.all)!.len == 2
	documents.close_file(uri)!
	reopened := fixture.query(mut session)!
	assert reopened.references(.all)!.len == 3
}

fn test_method_visibility_limits_reference_search_to_eligible_modules() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	dir := fixture.root + '/dep'
	uri := TempDir.file_uri(dir + '/item.v')!
	peer := TempDir.file_uri(dir + '/peer.v')!
	caller := fixture.root.uri() + '/caller/item.v'
	declaration := 'module dep\npub struct Item {}\nfn (x Item) hidden() {}' +
		'\npub fn keep[T](x T) T { return x }'
	os.write_file(dir + '/item.v', declaration)!
	peer_code := 'module dep\nfn invoke[T](x T) { x.hidden() }\n' +
		'fn peer(x Item) { x.hidden()\ninvoke(x) }'
	os.write_file(dir + '/peer.v', peer_code)!
	external := 'module caller\nimport dep\nfn use(x dep.Item) { x.hidden() }'
	os.write_file(fixture.root + '/caller/item.v', external)!
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	session.documents.folders = fixture.folders('caller')!
	mut documents := &session.documents
	id := documents.store.open(uri, 1, declaration)!
	view := documents.store.view(id)!
	snapshot := documents.project(view)!
	point := declaration.index('hidden')?
	query := ProjectPosition{documents, snapshot, id, point}
	loads := provider.reads.resolved.len
	private := query.references(.all)!
	assert private.map(it.uri) == [uri, peer, peer]
	assert provider.reads.resolved.len == loads
	exported := declaration.replace('fn (x', 'pub fn (x')
	documents.store.change(uri, 2, [Edit{ text: exported }], .utf16)!
	updated := documents.project(documents.store.view(id)!)!
	offset := exported.index('hidden')?
	target := ProjectPosition{documents, updated, id, offset}
	public := target.references(.all)!
	assert public.map(it.uri) == [caller, uri, peer, peer]
}

fn test_global_receiver_follows_the_active_program_after_entry_edits() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	dep := 'module dep\npub fn read() int { return clock.tick() }'
	provider := [
		'module other',
		'import dep',
		'__global clock Clock',
		'struct Clock {}',
		'pub fn (value Clock) tick() int { return 7 }',
	].join('\n')
	main := 'module main\nimport dep\n'
	os.write_file(fixture.root + '/dep/item.v', dep)!
	os.write_file(fixture.root + '/other/item.v', provider)!
	os.write_file(fixture.root + '/main.v', main)!
	config := project.BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery.new(Disk{}, config, [])!
	mut session := Session.new(&Store{}, discovery)
	mut documents := &session.documents
	documents.folders = fixture.folders()!
	documents.store.open(fixture.uri, 1, main)!
	uri := TempDir.file_uri(fixture.root + '/dep/item.v')!
	at := dep.index('tick()')?
	cases := ['amd64', 'arm64', 'linux && !arm64', '!(linux || amd64)']
	for index, flag in cases {
		header := main + '$if ' + flag + ' { import other as _ }'
		edits := [Edit{ text: header }]
		documents.store.change(fixture.uri, index + 2, edits, .utf16)!
		view := documents.view(uri)!
		snapshot := documents.project(view)!
		found := snapshot.definition(view.id, at)
		active := index % 2 == 0
		assert (found != none) == active, flag
		if !active { continue }
		target := found?.target
		assert target.selection.start == provider.index('tick()')?
		uses := snapshot.references(view.id, at)
		assert uses.in_file(view.id).items.len == 1
	}
}

fn test_visible_lenses_isolate_errors_and_preserve_document_validity() {
	source := [
		'module main',
		'pub fn exported() {}',
		'fn helper() {}',
		'fn main() { helper() }',
	].join('\n')
	caller := 'import app\nfn run() { app.exported() }'
	files := {
		'/app/v.mod':        'Module {}'
		'/app/main.v':       source
		'/app/client/use.v': caller
	}
	cfg := BuildConfig.from_platform('linux', 'amd64')!
	fs := Memory.from_files(files)
	provider := Discovery{ fs: fs, config: cfg }
	lenses := lsp.LensOptions{ locations: 'show', run: 'run' }
	options := protocol.ClientOptions{
		source: provider
		root:   'file:///app'
		lenses: lenses
	}
	mut client := protocol.Client.start('utf-16', options)!
	uri := 'file:///app/main.v'
	other := 'file:///app/client/use.v'
	client.open(uri, 1, source)!
	client.open(other, 1, caller)!
	mut d := &client.session.documents
	d.reject_change(lsp.VersionedDocument{ uri: other })
	doc := lsp.DocumentParams{DocumentIdentifier{uri}}
	area := text.Range{ end: text.Position{4, 0} }
	request := lsp.LensParams[text.Range]{doc, [area]}
	params := json2.encode(request)
	method := 'textDocument/codeLens'
	rows := client.result[[]lsp.CodeLens[json2.Any]](method, params)!
	titles := rows.map(it.command.title)
	assert titles == ['1 reference', 'Run']
	mut token := &task.Cancellation{}
	token.cancel()
	stopped := client.request(method, params, token: token)!
	assert (stopped.outcome as rpc.RemoteError).code == -32800
	d.reject_change(lsp.VersionedDocument{ uri: uri })
	expired := client.request(method, params)!
	assert (expired.outcome as rpc.RemoteError).code == -32801
}

fn test_search_tracks_relevant_edits_after_cancellation() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	test := 'module dep\nfn test_use(x Item) {}'
	os.write_file(fixture.root + '/dep/extra_test.v', test)!
	provider := ObservedWorkspace.system()!
	mut session := Session.new(&Store{}, provider)
	mut d := &session.documents
	d.folders = fixture.folders()!
	d.store.open(fixture.uri, 1, fixture.main)!
	other := fixture.root.uri() + '/other/item.v'
	d.store.open(other, 1, 'module other\nstruct Other {}')!
	q := fixture.query(mut session)!
	target := q.target(q.site(.symbol)?)?
	search := target.search(.uses)!
	mut token := &task.Cancellation{}
	token.cancel()
	d.files.cancel_with(token)
	if _ := search.watch(q.file, .uses) {
		assert false
	}
	d.files.cancel_with(none)
	initial := q.references(.all)!
	assert initial.len == 4
	provider.reads.resolved.clear()
	change := Edit{ text: 'module other\nstruct Different {}' }
	d.store.change(other, 2, [change], .utf16)!
	assert q.references(.all)! == initial
	assert provider.reads.resolved.len == 0
	d.refresh_workspace([lsp.FileEvent{other, .changed}])!
	assert q.references(.all)! == initial
	assert provider.reads.resolved.len == 0
	cold := fixture.root.uri() + '/cold_test.v'
	d.store.set_disk(cold, 'module main')!
	d.store.remove_disk(cold)
	assert q.references(.all)! == initial
	assert provider.reads.resolved.len == 0
	add := Edit{ text: fixture.main + '\nfn more(x dep.Item) {}' }
	d.store.change(fixture.uri, 2, [add], .utf16)!
	updated := fixture.query(mut session)!
	assert updated.references(.all)!.len == initial.len + 1
	assert provider.reads.resolved.len == 0
}

fn test_search_evicts_test_inputs_and_rebuilds_references() {
	fixture := DemandFixture.new()!
	defer { fixture.root.remove() }
	client := 'import dep\nfn test_use(x dep.Item) {}'
	os.write_file(fixture.root + '/use_test.v', client)!
	mut session := fixture.session()!
	mut docs := &session.documents
	docs.store.open(fixture.uri, 1, fixture.main)!
	for limit in [u32(1), 0, 0] {
		point := fixture.query(mut session)!
		hits := point.references(.all)!
		assert hits.len == 4
		assert docs.search.builds.len > 0
		docs.files.budget(limit)
		docs.trim()
		assert docs.search.files.len == 0
		assert docs.search.builds.len == 0
		assert docs.search.cache.cost == 0
		uri := fixture.root.uri() + '/use_test.v'
		assert docs.store.find(uri, .loaded) == none
	}
}
