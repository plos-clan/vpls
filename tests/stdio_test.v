module stdio_test

import json2
import modules.stdio { Batch, Child, ExitCode, Pending }
import os
import strconv
import time
import modules.text { EditBuffer, Edit, Position, Range, Snapshot }
import modules.rpc { Codec, Id, Notification, Payload, Request }
import modules.testkit.io { TempDir }
import modules.testkit.tokens { SemanticTokens }
import modules.lsp {
	CodeAction,
	CodeActionOptions,
	CompletionList,
	DocumentLink,
	DiagnosticReport,
	HierarchyItem,
	InitializeResult,
	LinkedHint,
	Location,
	PublishDiagnosticsParams,
	SignatureHelp,
	SymbolInformation,
	WorkspaceEdit,
	WorkspaceFolder,
	WorkspaceFoldersChangeEvent,
}

type ListedLens = lsp.DeferredLens[text.Range]

type RunnableLens = lsp.CodeLens[lsp.RunnableAnchor]

struct Client {
mut:
	child   &Child
	pending string
	timeout time.Duration = 3 * time.second
}

fn Client.start() Client {
	os.signal_ignore(.pipe)
	binary := os.getenv_opt('VPLS_TEST_BINARY') or {
		name := os.join_path(@VMODROOT, 'build', 'vpls')
		os.find_abs_path_of_executable(name) or { panic(err) }
	}
	command := stdio.Command{ program: binary, stdin_path: none }
	child := command.start() or { panic(err) }
	return Client{ child: child }
}

fn (mut c Client) send(body string) {
	header := 'Content-Length: ${body.len}\r\n\r\n'
	c.child.write(header[..7], header[7..], body) or { panic(err) }
}

fn (mut c Client) response() !map[string]json2.Any {
	mut message := c.message()!
	for {
		method := message['method'] or { break }
		if method.str() != lsp.publish_diagnostics { break }
		message = c.message()!
	}
	return message
}

fn (mut c Client) publication() !PublishDiagnosticsParams {
	note := Codec{}.decode(c.frame()!)! as Notification
	assert note.method == lsp.publish_diagnostics
	params := note.params or { return error('missing published diagnostics') }
	return params.decode[PublishDiagnosticsParams]()
}

fn (mut c Client) message() !map[string]json2.Any {
	return json2.decode[map[string]json2.Any](c.frame()!)
}

fn (mut c Client) frame() !string {
	watch := time.new_stopwatch()
	for !c.pending.contains('\r\n\r\n') {
		c.read(watch)!
	}
	header := c.pending.all_before('\r\n\r\n')
	length := strconv.atoi(header.all_after(':').trim_space())!
	start := header.len + 4
	end := start + length
	for c.pending.len < end {
		c.read(watch)!
	}
	body := c.pending[start..end]
	c.pending = c.pending[end..]
	return body
}

fn (mut c Client) output(watch time.StopWatch) !stdio.Event {
	for watch.elapsed() < c.timeout {
		item := c.child.read()!
		if item is Pending { continue }
		if item is Batch && item.stderr != '' { return error(item.stderr) }
		return item
	}
	return error('server timed out')
}

fn (mut c Client) read(watch time.StopWatch) ! {
	event := c.output(watch)!
	if event !is Batch { return error('premature server exit') }
	c.pending += (event as Batch).stdout
}

fn (mut c Client) expect_exit(code int) ! {
	event := c.output(time.new_stopwatch())!
	assert event is ExitCode
	assert int(event as ExitCode) == code
}

fn (mut c Client) shutdown() ! {
	result := c.call('shutdown', '')!
	assert result is json2.Null
	c.send('{"jsonrpc":"2.0","method":"exit"}')
	c.expect_exit(0)!
}

fn (mut c Client) initialize(params string) !map[string]json2.Any {
	reply := c.call('initialize', params)! as map[string]json2.Any
	capabilities := reply['capabilities']! as map[string]json2.Any
	c.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
	return capabilities
}

fn (mut c Client) actions(kinds []string, deferred bool) !CodeActionOptions {
	values := '{"valueSet":${json2.encode(kinds)}}'
	literals := '"codeActionLiteralSupport":{"codeActionKind":${values}}'
	resolve := '"resolveSupport":{"properties":["edit"]}'
	options := '{${literals},${resolve},"dataSupport":${deferred}}'
	document := '"textDocument":{"diagnostic":{},"codeAction":${options}}'
	workspace := '"workspace":{"workspaceEdit":{"documentChanges":true}}'
	caps := c.initialize('{"capabilities":{${document},${workspace}}}')!
	provider := caps['codeActionProvider']!
	return json2.decode[CodeActionOptions](provider.json_str())
}

fn (mut c Client) initialize_repository(root string) ! {
	semantic := '"semanticTokens":{"requests":{"full":true,' +
		'"range":true},"tokenTypes":["keyword","function","variable",' +
		'"parameter","comment","string"],"tokenModifiers":[],' +
		'"formats":["relative"]}'
	symbols := '"documentSymbol":{"hierarchicalDocumentSymbolSupport":true}'
	capabilities := '{"general":{"positionEncodings":["utf-16"]},' +
		'"textDocument":{${semantic},${symbols}}}'
	mut params := '{"capabilities":${capabilities}'
	if root != '' {
		params += ',"rootUri":${json2.encode(root)}'
	}
	c.initialize(params + '}')!
}

fn (mut c Client) request(method string, params string) {
	body := if params == '' { none } else { Payload.fragments(params) }
	c.send(Request{Id(i32(42)), method, body}.encode())
}

fn (mut c Client) call(method string, params string) !json2.Any {
	c.request(method, params)
	response := c.response()!
	assert 'error' !in response, response.str()
	return response['result'] or { return error(response.str()) }
}

fn (mut c Client) expect_fault(method string, params string, code i32) ! {
	c.request(method, params)
	reply := c.response()!
	fault := reply['error']! as map[string]json2.Any
	assert fault['code']!.int() == code
}

fn (mut c Client) symbols(query string) ![]SymbolInformation {
	params := json2.encode(lsp.WorkspaceSymbolParams{query})
	reply := c.call('workspace/symbol', params)!
	return json2.decode[[]SymbolInformation](reply.json_str())
}

fn (mut c Client) document[T](method string, params string) !T {
	reply := c.call('textDocument/' + method, params)!
	return json2.decode[T](reply.json_str())
}

fn (mut c Client) complete(uri string, point Position) !CompletionList {
	document := json2.encode(lsp.DocumentIdentifier{uri})
	position := json2.encode(point)
	params := '{"textDocument":${document},"position":${position}}'
	return c.document[CompletionList]('completion', params)
}

fn (mut client Client) initialize_workspace(folders []WorkspaceFolder,
	encoding string) ! {
	general := '"general":{"positionEncodings":["${encoding}"]}'
	capabilities := '{${general},"workspace":{"workspaceFolders":true}}'
	params := '{"capabilities":${capabilities},"rootUri":"file:///absent",' +
		'"workspaceFolders":${json2.encode(folders)}}'
	reply := client.call('initialize', params)!
	result := json2.decode[InitializeResult](reply.json_str())!
	workspace := result.capabilities.workspace or {
		return error('missing workspace folders capability')
	}
	support := workspace.workspace_folders
	assert support.supported
	assert support.change_notifications
	client.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
}

fn (mut c Client) notify[T](method string, data T) {
	c.send(Notification.packet(method, data))
}

fn (mut c Client) close_document(uri string) {
	document := lsp.DocumentParams{lsp.DocumentIdentifier{uri}}
	c.notify('textDocument/didClose', document)
}

fn (mut c Client) folders(added []WorkspaceFolder, removed []WorkspaceFolder) {
	event := WorkspaceFoldersChangeEvent{added, removed}
	params := lsp.DidChangeWorkspaceFoldersParams{event}
	c.notify('workspace/didChangeWorkspaceFolders', params)
}

fn (mut c Client) lens_locations(lens ListedLens, title string,
	uri string) ![]Location {
	method := 'codeLens/resolve'
	reply := c.call(method, json2.encode(lens))!
	raw := reply.json_str()
	action := json2.decode[lsp.CodeLens[lsp.LensLocations]](raw)!
	assert action.range == lens.range
	assert action.command.command == 'client.locations'
	assert action.command.title == title
	targets := action.command.arguments[0]
	assert targets.uri == uri && targets.position == lens.range.start
	return targets.locations
}

fn (mut client Client) navigation_transcript(method string) ! {
	support := '{"${method}":{"linkSupport":true}}'
	caps := client.initialize('{"capabilities":{"textDocument":${support}}}')!
	assert caps['${method}Provider']!.bool()
	content := 'struct Item {}\nfn f(x Item) { use(x) }'
	mut doc := RepositoryDocument{ uri: 'untitled:x', content: content }
	doc.open(mut client)
	character := if method == 'typeDefinition' { 19 } else { 7 }
	query := '{"jsonrpc":"2.0","id":"中😀","method":' +
		'"textDocument/${method}","params":{"textDocument":' +
		'{"uri":"untitled:x"},"position":{"line":1,"character":${character}}}}'
	client.send(query)
	before := client.response()!
	assert before['id']!.str() == '中😀'
	links := before['result']! as []json2.Any
	link := links[0] as map[string]json2.Any
	assert link['targetUri']!.str() == 'untitled:x'
	selected := json2.decode[Range](link['targetSelectionRange']!.json_str())!
	assert selected == Range{Position{0, 7}, Position{0, 11}}
	changed := '// 中😀\n' + content
	doc.change([Edit{ text: changed }], mut client)!
	client.send(query.replace('"line":1', '"line":2'))
	after := client.response()!
	updated := (after['result']! as []json2.Any)[0] as map[string]json2.Any
	shifted := json2.decode[Range](updated['targetSelectionRange']!.json_str())!
	assert shifted == Range{Position{1, 7}, Position{1, 11}}
	client.close_document('untitled:x')
	client.send(query)
	missing := client.response()!
	assert 'error' in missing, missing.str()
	fault := missing['error']! as map[string]json2.Any
	assert fault['code']!.int() == -32602
	client.shutdown()!
}

struct RepositoryDocument {
	uri string
mut:
	content string
	version int = 1
}

fn (d RepositoryDocument) open(mut client Client) {
	uri := json2.encode(d.uri)
	encoded := json2.encode(d.content)
	params := '{"textDocument":{"uri":${uri},"languageId":"v",' +
		'"version":${d.version},"text":${encoded}}}'
	note := Notification{'textDocument/didOpen', Payload.fragments(params)}
	client.send(note.encode())
}

fn (d RepositoryDocument) references(mut client Client) ! {
	snapshot := Snapshot.new(d.content)!
	declaration := d.content.last_index('repository_value :=') or {
		return error('missing repository declaration')
	}
	statement := d.content.last_index('return repository_value') or {
		return error('missing repository reference')
	}
	usage := statement + 7
	declared := snapshot.position(declaration, .utf16)!
	used := snapshot.position(usage, .utf16)!
	uri := json2.encode(d.uri)
	position := json2.encode(used)
	params := '{"textDocument":{"uri":${uri}},"position":${position},' +
		'"context":{"includeDeclaration":true}}'
	locations := client.document[[]Location]('references', params)!
	assert locations.len == 2
	assert locations.all(it.uri == d.uri)
	assert locations.map(it.range.start) == [declared, used]
}

fn (d RepositoryDocument) tokens(mut client Client) ! {
	uri := json2.encode(d.uri)
	document := '{"textDocument":{"uri":${uri}}'
	params := document + '}'
	full := client.document[SemanticTokens]('semanticTokens/full', params)!
	assert full.data.len > 0
	snapshot := Snapshot.new(d.content)!
	end := snapshot.position(d.content.len, .utf16)!
	range := Range{Position{}, end}
	area := document + ',"range":${json2.encode(range)}}'
	ranged := client.document[SemanticTokens]('semanticTokens/range', area)!
	assert ranged.result_id == none
	assert ranged.data == full.data
}

fn (mut d RepositoryDocument) burst(mut client Client) ! {
	addition := '\n// repository burst\n'
	for _ in 0 .. 20 {
		snapshot := Snapshot.new(d.content)!
		end := snapshot.position(d.content.len, .utf16)!
		range := Range{end, end}
		d.change([Edit{range, addition}], mut client)!
	}
	d.references(mut client)!
	d.tokens(mut client)!
}

fn (mut d RepositoryDocument) change(edits []Edit, mut client Client) ! {
	snapshot := Snapshot.new(d.content)!
	mut buffer := EditBuffer(snapshot).apply(edits, .utf16)!
	updated := buffer.snapshot()
	uri := json2.encode(d.uri)
	d.version++
	params := '{"textDocument":{"uri":${uri},"version":${d.version}},' +
		'"contentChanges":${json2.encode(edits)}}'
	client.send('{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":${params}}')
	d.content = updated.content
}

fn (mut d RepositoryDocument) buffered(mut client Client) ! {
	original := d.content
	start := Range{Position{}, Position{}}
	line := Range{Position{}, Position{1, 0}}
	insert := Edit{start, '// 中😀\r\n'}
	replace := Edit{line, '// 文é\n'}
	for _ in 0 .. 96 {
		d.change([insert, replace], mut client)!
	}
	d.compare_cold(mut client)!
	snapshot := Snapshot.new(d.content)!
	end := snapshot.position(d.content.len, .utf16)!
	range := Range{Position{}, end}
	probe := original.last_index('\nfn repository_sequence_probe') or {
		return error('missing repository probe')
	}
	minimal := original[probe..]
	d.change([Edit{range, minimal}], mut client)!
	for _ in 0 .. 32 {
		d.change([insert, replace], mut client)!
	}
	d.compare_cold(mut client)!
	d.change([insert, replace], mut client)!
	d.change([Edit{ text: original }], mut client)!
	d.references(mut client)!
	d.tokens(mut client)!
}

fn (mut d RepositoryDocument) replacements(mut client Client) ! {
	original := d.content
	unicode := original.replace('中😀', '丯😁')
	normalized := original.replace('\r\n', '\n')
	crlf := normalized.replace('\n', '\r\n')
	versions := [
		unicode,
		'// shifted αβ\r\n' + unicode,
		normalized,
		crlf,
		crlf,
		original,
	]
	for content in versions {
		d.change([Edit{ text: content }], mut client)!
		d.references(mut client)!
		d.tokens(mut client)!
	}
	d.compare_cold(mut client)!
}

fn (d RepositoryDocument) compare_cold(mut client Client) ! {
	mut cold := Client.start()
	defer { cold.child.close() }
	cold.initialize_repository('')!
	d.open(mut cold)
	uri := json2.encode(d.uri)
	params := '{"textDocument":{"uri":${uri}}}'
	methods := ['textDocument/documentSymbol', 'textDocument/foldingRange']
	for method in methods {
		actual := client.call(method, params)!
		expected := cold.call(method, params)!
		assert actual == expected, method
	}
	actual := client.call('textDocument/semanticTokens/full', params)!
	expected := cold.call('textDocument/semanticTokens/full', params)!
	a := json2.decode[SemanticTokens](actual.json_str())!
	b := json2.decode[SemanticTokens](expected.json_str())!
	assert a.data == b.data
	d.references(mut client)!
	d.references(mut cold)!
	cold.shutdown()!
}

fn test_stdio_spaced_envelopes_apply_notifications_and_requests() {
	mut client := Client.start()
	defer { client.child.close() }
	client.call('initialize', '{ "capabilities": {} }')!
	client.send('{ "jsonrpc": "2.0", "method": "initialized" }')
	uri := 'untitled:spaced-protocol.v'
	content := json2.encode('fn first() {}\n')
	document := '{ "uri": "${uri}", "languageId": "v",' +
		' "version": 1, "text": ${content} }'
	opened := '{ "jsonrpc": "2.0",\n "method": "textDocument/didOpen",' +
		' "params": { "textDocument": ${document} } }'
	client.send(opened)
	params := '{ "textDocument": { "uri": "${uri}" } }'
	first := client.document[[]SymbolInformation]('documentSymbol', params)!
	assert first.len == 1 && first[0].name == 'first'
	changed := '{ "jsonrpc": "2.0",\t "method": "textDocument/didChange",' +
		' "params": { "textDocument": { "uri": "${uri}", "version": 2 },' +
		' "contentChanges": [ { "text": "fn second() {}" } ] } }'
	client.send(changed)
	second := client.document[[]SymbolInformation]('documentSymbol', params)!
	assert second.len == 1 && second[0].name == 'second'
	client.call('shutdown', '')!
	client.send('{ "jsonrpc": "2.0", "method": "exit" }')
	client.expect_exit(0)!
}

fn test_repository_sources_have_no_syntax_diagnostics() {
	mut client := Client.start()
	defer { client.child.close() }
	capabilities := '{"textDocument":{"diagnostic":{}}}'
	client.initialize('{"capabilities":${capabilities}}')!
	mut paths := [os.join_path(@VMODROOT, 'main.v')]
	for directory in ['modules', 'tests', 'fuzz', 'bench'] {
		paths << os.walk_ext(os.join_path(@VMODROOT, directory), '.v')
	}
	for path in paths {
		doc := lsp.DocumentIdentifier{TempDir.file_uri(path)!}
		request := json2.encode(lsp.DocumentParams{doc})
		report := client.document[DiagnosticReport]('diagnostic', request)!
		assert report.kind == .full, path
		items := report.items?
		assert items.len == 0, '${path}: ${items}'
	}
	client.shutdown()!
}

fn test_stdio_complete_repository_query_sequence() {
	directory := TempDir.create('repository')!
	defer { directory.remove() }
	os.cp(@VMODROOT + '/v.mod', directory + '/v.mod')!
	os.cp(@VMODROOT + '/main.v', directory + '/main.v')!
	modules := os.join_path_single(@VMODROOT, 'modules')
	sources := os.walk_ext(modules, '.v')
	for path in sources.filter(!it.ends_with('_test.v')) {
		relative := os.path_rel(@VMODROOT, path)!
		target := os.join_path_single(directory, relative)
		os.mkdir_all(os.dir(target))!
		os.cp(path, target)!
	}
	mut client := Client.start()
	defer { client.child.close() }
	root := directory.uri()
	client.initialize_repository(root)!
	paths := [
		'modules/text/snapshot.v',
		'modules/syntax/tree.v',
		'modules/parser/parse.v',
		'modules/analysis/query.v',
		'modules/resolve/source_binding.v',
		'modules/hir/body.v',
	]
	probe := '\nfn repository_sequence_probe(seed int) int {\n/* 中😀 */\n' +
		'repository_value := seed\nreturn repository_value\n}\n'
	mut documents := []RepositoryDocument{}
	for path in paths {
		content := os.read_file(directory + '/' + path)! + probe
		uri := root + '/' + path
		document := RepositoryDocument{ uri: uri, content: content }
		document.open(mut client)
		documents << document
	}
	for document in documents {
		document.references(mut client)!
		document.tokens(mut client)!
	}
	for query in ['repository_sequence_probe', 'new', ''] {
		rows := client.symbols(query)!
		assert rows.len >= documents.len
	}
	for mut document in documents {
		document.burst(mut client)!
		document.buffered(mut client)!
		document.replacements(mut client)!
		client.close_document(document.uri)
	}
	client.shutdown()!
}

fn test_stdio_symlink_overlay_keeps_one_file_identity() {
	directory := TempDir.create('alias')!
	defer { directory.remove() }
	real := directory + '/real'
	alias := directory + '/linked'
	os.mkdir(real)!
	os.write_file(real + '/v.mod', "Module { name: 'alias' }")!
	os.write_file(real + '/main.v', 'fn disk() {}')!
	os.symlink('main.v', real + '/alias.v')!
	os.symlink(real, alias)!
	canonical := TempDir.file_uri(real + '/main.v')!
	base := TempDir.file_uri(alias)!
	uri := base + '/alias.v'
	folder := WorkspaceFolder{base, 'alias'}
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([folder], 'utf-16')!
	closed := DiagnosticFiles{}.pull(none, mut client)!
	assert closed.keys() == [canonical]
	content := 'fn unsaved() {}\nfn use() { unsaved() }'
	opened := RepositoryDocument{ uri: uri, content: content }
	opened.open(mut client)
	overlay := DiagnosticFiles{}.pull(none, mut client)!
	assert overlay.keys() == [uri]
	params := '{"textDocument":{"uri":${json2.encode(uri)}},' +
		'"position":{"line":1,"character":11},' +
		'"context":{"includeDeclaration":true}}'
	locations := client.document[[]Location]('references', params)!
	assert locations.len == 2
	assert locations.all(it.uri == canonical)
	rows := client.symbols('unsaved')!
	assert rows.len == 1
	assert rows[0].location.uri == canonical
	reversed := Range{Position{1, 0}, Position{0, 0}}
	invalid := '{"range":${json2.encode(reversed)},"text":""}'
	identity := '"textDocument":{"uri":${json2.encode(uri)},"version":2}'
	client.send('{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":{${identity},"contentChanges":[${invalid}]}}')
	rejected := client.response()!
	assert rejected['method']!.str() == 'window/logMessage'
	canonical_params := params.replace(json2.encode(uri),
		json2.encode(canonical))
	client.send('{"jsonrpc":"2.0","id":901,' +
		'"method":"textDocument/references","params":${canonical_params}}')
	lost := client.response()!
	fault := lost['error']! as map[string]json2.Any
	assert fault['code']!.int() == -32801
	restored_identity := identity.replace('"version":2', '"version":3')
	replacement := '{"text":${json2.encode(content)}}'
	client.send('{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":{${restored_identity},"contentChanges":[${replacement}]}}')
	recovered := client.call('textDocument/references', canonical_params)!
	assert json2.decode[[]Location](recovered.json_str())! == locations
	client.close_document(uri)
	disk := client.symbols('disk')!
	assert disk.len == 1
	assert disk[0].location.uri == canonical
	client.shutdown()!
}

fn test_stdio_interactive_lifecycle() {
	mut client := Client.start()
	defer { client.child.close() }
	client.send('{"jsonrpc":"2.0","id":0,"method":"before"}')
	early := client.response()!
	assert 'error' in early, early.str()
	error := early['error']! as map[string]json2.Any
	assert error['code']!.int() == -32002
	init := '{"jsonrpc":"2.0","id":"你好","method":"initialize",' +
		'"params":{"capabilities":{}}}'
	client.send(init)
	initialized := client.response()!
	assert initialized['id']! as string == '你好'
	result := initialized['result']! as map[string]json2.Any
	capabilities := result['capabilities']! as map[string]json2.Any
	assert capabilities['positionEncoding']! as string == 'utf-16'
	assert capabilities['selectionRangeProvider']!.bool()
	assert capabilities['foldingRangeProvider']!.bool()
	sync := capabilities['textDocumentSync']! as map[string]json2.Any
	assert sync['openClose']!.bool()
	assert sync['change']!.int() == 2
	client.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
	document := '{"textDocument":{"uri":"untitled:save"},"reason":1}'
	client.expect_fault('textDocument/willSaveWaitUntil', document, -32601)!
	client.send('{"jsonrpc":"2.0","method":"unknown"}')
	client.send('{"jsonrpc":"2.0","id":"","method":"shutdown"}')
	shutdown := client.response()!
	assert shutdown['id']! as string == ''
	assert shutdown['result']! is json2.Null
	client.send('{"jsonrpc":"2.0","method":"exit"}')
	client.expect_exit(0)!
	assert client.pending == ''
}

fn test_stdio_formats_the_open_snapshot_and_returns_applicable_edits() {
	mut client := Client.start()
	client.timeout = time.minute
	defer { client.child.close() }
	support := '"synchronization":{"willSaveWaitUntil":true}'
	options := '"initializationOptions":{"formatOnSave":true}'
	params := '{"capabilities":{"textDocument":{${support}}},${options}}'
	caps := client.initialize(params)!
	sync := caps['textDocumentSync']!.as_map()
	assert sync['willSaveWaitUntil']!.bool()
	assert caps['documentFormattingProvider']!.bool()
	provider := caps['documentRangeFormattingProvider']!.as_map()
	assert !provider['rangesSupport']!.bool()

	root := TempDir.create('formatting')!
	defer { root.remove() }
	path := root + '/main.v'
	disk := 'module disk\n'
	os.write_file(path, disk)!
	uri := root.uri() + '/main.v'
	content := "module main\r\n\r\nconst greeting = '🌍'  + 'V'\r\n"
	mut doc := RepositoryDocument{ uri: uri, content: content }
	document := json2.encode(lsp.DocumentIdentifier{uri})
	save := '{"textDocument":${document},"reason":1}'
	method := 'textDocument/willSaveWaitUntil'
	client.expect_fault(method, save, -32602)!
	doc.open(mut client)
	format := '{"textDocument":${document},' +
		'"options":{"tabSize":4,"insertSpaces":false}}'
	edits := client.document[[]lsp.TextEdit]('formatting', format)!
	range := Range{Position{2, 22}, Position{2, 23}}
	expected := [lsp.TextEdit{range, ''}]
	assert edits == expected
	for reason in [1, 2, 3] {
		body := '{"textDocument":${document},"reason":${reason}}'
		response := client.call(method, body)!
		assert json2.decode[[]lsp.TextEdit](response.json_str())! == expected
	}
	doc.change([Edit{edits[0].range, edits[0].new_text}], mut client)!
	empty := client.call('textDocument/formatting', format)!
	assert empty.json_str() == '[]'
	assert client.call(method, save)!.json_str() == '[]'
	doc.change([Edit{ text: 'fn broken( }' }], mut client)!
	client.expect_fault('textDocument/formatting', format, -32803)!
	client.expect_fault(method, save, -32803)!
	assert os.read_file(path)! == disk
	client.shutdown()!
}

fn test_stdio_range_formatting_is_local_to_the_open_snapshot() {
	mut client := Client.start()
	client.timeout = time.minute
	defer { client.child.close() }
	client.initialize('{"capabilities":{}}')!
	prefix := 'module   main\r\nfn f(){\r\n a:=1\r\n'
	selected := ' s:="🌍"  +  "V"\r\n'
	suffix := ' b:=2\r\n}\r\n'
	mut doc := RepositoryDocument{
		uri:     'untitled:selection.v'
		content: prefix + selected + suffix
	}
	doc.open(mut client)
	document := json2.encode(lsp.DocumentIdentifier{doc.uri})
	options := '"options":{"tabSize":4,"insertSpaces":false}'
	params := '{"textDocument":${document},${options}'
	range := Range{Position{3, 0}, Position{4, 0}}
	area := params + ',"range":${json2.encode(range)}}'
	edits := client.document[[]lsp.TextEdit]('rangeFormatting', area)!
	assert edits.len > 0
	mut changes := []Edit{}
	for edit in edits.reverse() {
		assert edit.range.start >= range.start && edit.range.end <= range.end
		changes << Edit{edit.range, edit.new_text}
	}
	doc.change(changes, mut client)!
	assert doc.content == prefix + "\ts := '🌍' + 'V'\r\n" + suffix
	method := 'textDocument/rangeFormatting'
	empty := client.call(method, area)!
	assert empty.json_str() == '[]'
	client.expect_fault(method, params + '}', -32602)!
	reversed := Range{range.end, range.start}
	invalid := params + ',"range":${json2.encode(reversed)}}'
	client.expect_fault(method, invalid, -32602)!
	client.shutdown()!
}

fn test_stdio_ranges_formatting_preserves_the_gap_and_validates_the_batch() {
	mut client := Client.start()
	client.timeout = time.minute
	defer { client.child.close() }
	support := '"rangeFormatting":{"rangesSupport":true}'
	options := '{"textDocument":{${support}}}'
	caps := client.initialize('{"capabilities":${options}}')!
	provider := caps['documentRangeFormattingProvider']!.as_map()
	assert provider == {
		'rangesSupport': json2.Any(true)
	}

	first := "\ta := '🌍'  + 'V'\r\n"
	gap := '\tgap:=2\r\n'
	head := 'fn f() {\r\n'
	tail := '}\r\n'
	source := head + first + gap + '\tb:=3\r\n' + tail
	mut doc := RepositoryDocument{'untitled:multi.v', source, 1}
	doc.open(mut client)
	name := 'rangesFormatting'
	method := 'textDocument/' + name
	style := '"options":{"tabSize":4,"insertSpaces":false}'
	params := '{"textDocument":{"uri":"${doc.uri}"},${style}'
	batch := fn [params] (ranges []Range) string {
		return params + ',"ranges":${json2.encode(ranges)}}'
	}
	left := Range{Position{1, 9}, Position{2, 0}}
	right := Range{Position{3, 0}, Position{4, 0}}
	overlap := Range{Position{3, 2}, right.end}
	query := batch([right, left, overlap, left])
	split := Range{Position{1, 8}, left.end}
	client.expect_fault(method, batch([right, split]), -32602)!
	client.expect_fault(method, params + '}', -32602)!
	edits := client.document[[]lsp.TextEdit](name, query)!
	changes := edits.reverse().map(Edit{it.range, it.new_text})
	doc.change(changes, mut client)!
	formatted := first.replace('  +', ' +')
	expected := head + formatted + gap + '\tb := 3\r\n' + tail
	assert doc.content == expected
	assert client.call(method, query)!.json_str() == '[]'
	doc.change([Edit{ text: 'fn broken( }' }], mut client)!
	assert client.call(method, batch([]))!.json_str() == '[]'
	client.shutdown()!
}

fn test_stdio_on_type_formatting_uses_the_synchronized_line() {
	mut client := Client.start()
	defer { client.child.close() }
	caps := client.initialize('{"capabilities":{}}')!
	provider := caps['documentOnTypeFormattingProvider']!.as_map()
	assert provider['firstTriggerCharacter']!.str() == '\n'
	triggers := provider['moreTriggerCharacter']!.as_array()
	assert triggers.map(it.str()) == ['}', ']', ')']
	mut doc := RepositoryDocument{
		uri:     'untitled:typing'
		content: "fn f() {\r\n  println('🌍')\r\n"
	}
	doc.open(mut client)
	name := 'onTypeFormatting'
	method := 'textDocument/' + name
	document := json2.encode(lsp.DocumentIdentifier{doc.uri})
	params := fn [document] (at Position, width int, ch string) string {
		point := json2.encode(at)
		style := '{"tabSize":${width},"insertSpaces":true}'
		return '{"textDocument":${document},"position":${point},' +
			'"options":${style},"ch":${ch}}'
	}
	at := Position{2, 0}
	empty := Range{at, at}
	enter := params(at, 2, r'"\n"')
	edits := client.document[[]lsp.TextEdit](name, enter)!
	assert edits == [lsp.TextEdit{empty, '  '}]
	doc.change([Edit{empty, '  }'}], mut client)!
	closing := params(Position{2, 3}, 2, '"}"')
	aligned := client.document[[]lsp.TextEdit](name, closing)!
	range := Range{at, Position{2, 2}}
	assert aligned == [lsp.TextEdit{range, ''}]
	doc.change([Edit{range, ''}], mut client)!
	assert client.call(method, closing)! is json2.Null
	client.expect_fault(method, params(at, -1, r'"\n"'), -32602)!
	for ch in ['""', '"}}"', 'null', '42'] {
		client.expect_fault(method, params(at, 2, ch), -32602)!
	}
	assert client.call(method, params(at, 2, '"x"'))! is json2.Null
	client.shutdown()!
}

fn test_stdio_signature_help_edits_close_and_reopen() {
	mut client := Client.start()
	defer { client.child.close() }
	signature := '{"signatureInformation":{"parameterInformation":' +
		'{"labelOffsetSupport":true}}}'
	caps := '{"textDocument":{"signatureHelp":${signature}}}'
	client.initialize('{"capabilities":${caps}}')!
	uri := 'untitled:signature'
	content := 'fn target(a int, b int) {}\nfn f() { target(1, 2) }'
	mut doc := RepositoryDocument{ uri: uri, content: content }
	doc.open(mut client)
	query := '{"textDocument":{"uri":"${uri}"},' +
		'"position":{"line":1,"character":19}}'
	initial := client.document[SignatureHelp]('signatureHelp', query)!
	assert initial.signatures[0].label == 'fn target(a int, b int)'
	assert initial.active_parameter? == 1
	changed := content.replace('a int, b int', 'rest ...int')
	doc.change([Edit{ text: changed }], mut client)!
	updated := client.document[SignatureHelp]('signatureHelp', query)!
	assert updated.signatures[0].label == 'fn target(rest ...int)'
	assert updated.active_parameter? == 0
	client.close_document(uri)
	client.expect_fault('textDocument/signatureHelp', query, -32602)!
	doc = RepositoryDocument{ uri: uri, content: content }
	doc.open(mut client)
	assert client.document[SignatureHelp]('signatureHelp', query)! == initial
	client.shutdown()!
}

fn test_stdio_document_sync_errors_are_notifications() {
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize('{"capabilities":{}}')!
	mut doc := RepositoryDocument{ uri: 'untitled:x', content: '😀' }
	doc.open(mut client)
	first := client.publication()!
	assert first.uri == 'untitled:x' && first.version == none
	assert first.diagnostics.len > 0
	invalid := '{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":{"textDocument":{"uri":"untitled:x","version":2},' +
		'"contentChanges":[{}]}}'
	client.send(invalid)
	notification := client.response()!
	assert notification['method']! as string == 'window/logMessage'
	assert 'id' !in notification
	params := notification['params']! as map[string]json2.Any
	assert params['type']!.int() == 1
	clear := client.publication()!
	assert clear.uri == first.uri && clear.diagnostics.len == 0
	doc.version = 2
	doc.change([Edit{ text: 'fn f() {' }], mut client)!
	recovered := client.publication()!
	assert recovered.uri == first.uri && recovered.version == none
	assert recovered.diagnostics.map(it.code) == ['parser.expected_token']
	client.shutdown()!
}

fn test_exit_without_shutdown_is_unsuccessful() {
	mut client := Client.start()
	defer { client.child.close() }
	client.send('{"jsonrpc":"2.0","method":"exit"}')
	client.expect_exit(1)!
	assert client.pending == ''
}

fn test_stdio_hierarchical_symbols_and_edits() {
	mut client := Client.start()
	defer { client.child.close() }
	options := '{"documentSymbol":{"hierarchicalDocumentSymbolSupport":true}}'
	caps := client.initialize('{"capabilities":{"textDocument":${options}}}')!
	assert caps['documentSymbolProvider']!.bool()
	mut doc := RepositoryDocument{
		uri:     'untitled:x'
		content: 'struct Item { field int }'
	}
	doc.open(mut client)
	query := '{"textDocument":{"uri":"untitled:x"}}'
	roots := client.document[[]json2.Any]('documentSymbol', query)!
	root := roots[0] as map[string]json2.Any
	assert root['name']! as string == 'Item'
	children := root['children']! as []json2.Any
	child := children[0] as map[string]json2.Any
	assert child['name']! as string == 'field'
	assert 'selectionRange' in child
	doc.change([Edit{ text: 'fn fresh() {}' }], mut client)!
	items := client.document[[]json2.Any]('documentSymbol', query)!
	updated := items[0] as map[string]json2.Any
	assert updated['name']! as string == 'fresh'
	client.shutdown()!
}

fn test_stdio_diagnostics_full_and_unchanged() {
	mut client := Client.start()
	defer { client.child.close() }
	support := '{"diagnostic":{},"publishDiagnostics":{"versionSupport":true}}'
	caps := client.initialize('{"capabilities":{"textDocument":${support}}}')!
	provider := caps['diagnosticProvider']! as map[string]json2.Any
	assert provider['identifier']!.str() == 'vpls'
	assert provider['interFileDependencies']!.bool()
	assert provider['workspaceDiagnostics']!.bool()
	doc := RepositoryDocument{ uri: 'untitled:x', content: 'fn f() {' }
	doc.open(mut client)
	pull := '{"jsonrpc":"2.0","id":2,"method":"textDocument/diagnostic",' +
		'"params":{"textDocument":{"uri":"untitled:x"}}}'
	client.send(pull)
	first := client.message()!
	full := first['result']! as map[string]json2.Any
	assert full['kind']! as string == 'full'
	assert (full['items']! as []json2.Any).len == 1
	id := json2.encode(full['resultId']! as string)
	repeat := '{"jsonrpc":"2.0","id":3,"method":"textDocument/diagnostic",' +
		'"params":{"textDocument":{"uri":"untitled:x"},' +
		'"previousResultId":${id}}}'
	client.send(repeat)
	second := client.message()!
	unchanged := second['result']! as map[string]json2.Any
	assert unchanged['kind']! as string == 'unchanged'
	assert 'items' !in unchanged
	client.shutdown()!
}

struct WorkspaceReport {
	items []lsp.WorkspaceDocumentReport
}

struct DiagnosticProgress {
	token Id
	value WorkspaceReport
}

type DiagnosticFiles = map[string]lsp.WorkspaceDocumentReport

fn (prior DiagnosticFiles) pull(token ?Id, mut client Client) !DiagnosticFiles {
	mut ids := []lsp.PreviousResultId{cap: prior.len}
	for uri, item in prior {
		if item.result_id == '' { continue }
		ids << lsp.PreviousResultId{uri, item.result_id}
	}
	params := lsp.WorkspaceDiagnosticParams{ previous: ids, partial: token }
	client.request('workspace/diagnostic', json2.encode(params))
	mut files := DiagnosticFiles{}
	mut reply := client.response()!
	for 'method' in reply {
		assert reply['method']!.str() == '$/progress' && 'id' !in reply
		raw := reply['params']!.json_str()
		partial := json2.decode[DiagnosticProgress](raw)!
		assert partial.token == token?
		assert partial.value.items.len > 0
		files.collect(partial.value)
		reply = client.response()!
	}
	assert reply['id']!.int() == 42
	raw := reply['result']!.json_str()
	report := json2.decode[WorkspaceReport](raw)!
	assert token == none || report.items.len == 0
	files.collect(report)
	return files
}

fn (mut files DiagnosticFiles) collect(report WorkspaceReport) {
	for item in report.items {
		assert item.uri !in files
		files[item.uri] = item
	}
}

fn test_stdio_workspace_pull_tracks_disk_overlays_and_removed_folders() {
	root := TempDir.create('diagnostic')!
	defer { root.remove() }
	os.mkdir_all(root + '/app/dep')!
	os.mkdir_all(root + '/extra')!
	program := "module main\nimport dep\nfn main() { dep.take('bad') }"
	lib := 'module dep\npub fn take(arg int) int { return 1 }'
	os.write_file(root + '/app/main.v', program)!
	os.write_file(root + '/app/dep/lib.v', lib)!
	os.write_file(root + '/extra/item.v', 'module extra\nfn unfinished() {')!
	base := root.uri()
	app := WorkspaceFolder{base + '/app', 'app'}
	extra := WorkspaceFolder{base + '/extra', 'extra'}
	caller := app.uri + '/main.v'
	retired := extra.uri + '/item.v'
	mut doc := RepositoryDocument{ uri: app.uri + '/dep/lib.v', content: lib }
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([app, extra], 'utf-16')!
	first := DiagnosticFiles{}.pull(none, mut client)!
	token := Id('workspace "中"')
	streamed := DiagnosticFiles{}.pull(token, mut client)!
	assert streamed == first
	expected := [caller, doc.uri, retired]
	assert first.len == expected.len
	for uri in expected {
		assert uri in first, uri
	}
	assert first[doc.uri].version == none
	issues := first[caller].items?
	assert issues.map(it.code) == ['semantic.type_mismatch']
	assert issues[0].range == Range{Position{2, 21}, Position{2, 26}}
	assert first[retired].items?[0].code == 'parser.expected_token'
	second := first.pull(Id(i32(0)), mut client)!
	for _, item in second {
		assert item.kind == .unchanged && item.items == none
	}
	doc.open(mut client)
	doc.change([Edit{ text: lib.replace('return 1', 'return 2') }], mut client)!
	body := second.pull(none, mut client)!
	assert body[doc.uri].version? == 2
	assert body[caller].kind == .unchanged
	signature := lib.replace('arg int', 'arg string')
	doc.change([Edit{ text: signature }], mut client)!
	updated := body.pull(none, mut client)!
	assert updated[caller].kind == .full
	assert updated[caller].items?.len == 0
	client.close_document(doc.uri)
	restored := updated.pull(none, mut client)!
	assert restored[caller].items? == issues
	client.folders([], [extra])
	removed := restored.pull(token, mut client)!
	clear := removed[retired]
	assert clear.kind == .full && clear.items?.len == 0
	assert clear.result_id == '' && clear.version == none
	assert retired !in removed.pull(none, mut client)!
	client.expect_fault('workspace/diagnostic', '{}', -32602)!
	for invalid in ['true', '{}', '1.5', '2147483648'] {
		params := '{"previousResultIds":[],"partialResultToken":${invalid}}'
		client.expect_fault('workspace/diagnostic', params, -32602)!
	}
	client.shutdown()!
}

fn test_stdio_push_rechecks_open_callers_after_dependency_changes() {
	root := TempDir.create('publish')!
	defer { root.remove() }
	os.mkdir_all(root + '/dep')!
	base := root.uri()
	source := "module main\nimport dep\nfn main() { dep.take('bad') }"
	library := 'module dep\npub fn take(arg int) {}'
	path := root + '/dep/lib.v'
	os.write_file(path, library)!
	os.write_file(root + '/main.v', source)!
	mut client := Client.start()
	defer { client.child.close() }
	support := '{"publishDiagnostics":{"versionSupport":true}}'
	params := '{"rootUri":${json2.encode(base)},' +
		'"capabilities":{"textDocument":${support}}}'
	client.initialize(params)!
	uri := base + '/m%61in.v'
	mut doc := RepositoryDocument{ uri: uri, content: source }
	doc.open(mut client)
	initial := client.publication()!
	assert initial.uri == uri && initial.version? == 1
	assert initial.diagnostics.map(it.code) == ['semantic.type_mismatch']
	os.write_file(path, library.replace('arg int', 'arg string'))!
	event := '{"uri":${json2.encode(base + '/dep/lib.v')},"type":2}'
	client.send('{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles",' +
		'"params":{"changes":[${event}]}}')
	fixed := client.publication()!
	assert fixed.uri == uri && fixed.version? == 1
	assert fixed.diagnostics.len == 0
	doc.change([Edit{ text: source.replace("'bad'", '42') }], mut client)!
	changed := client.publication()!
	assert changed.uri == uri && changed.version? == 2
	assert changed.diagnostics.map(it.code) == ['semantic.type_mismatch']
	doc.change([], mut client)!
	current := client.publication()!
	assert current.version? == 3 && current.diagnostics == changed.diagnostics
	client.close_document(uri)
	closed := client.publication()!
	assert closed.uri == uri && closed.version == none
	assert closed.diagnostics.len == 0
	client.shutdown()!
}

fn create_shared_workspace(root TempDir) !WorkspaceFolder {
	os.mkdir_all(root + '/shared')!
	base := root.uri()
	shared := 'module shared\nimport dep\npub fn use() { dep.take(1) }'
	os.write_file(root + '/shared/api.v', shared)!
	manifest := "Module { name: 'all' workspaces: ['int', 'string'] }"
	os.write_file(root + '/v.mod', manifest)!
	for typ in ['int', 'string'] {
		path := os.join_path(root, typ)
		os.mkdir_all(path + '/dep')!
		os.write_file(path + '/v.mod', 'Module {}')!
		signature := 'module dep\npub fn take(arg ${typ}) {}'
		os.write_file(path + '/dep/api.v', signature)!
		caller := 'module main\nimport shared\nfn main() { shared.use() }'
		os.write_file(path + '/main.v', caller)!
	}
	return WorkspaceFolder{base, 'all'}
}

fn test_stdio_failed_workspace_pull_reloads_all_contexts_on_retry() {
	root := TempDir.create('diagnostic-retry')!
	defer { root.remove() }
	folder := create_shared_workspace(root)!
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([folder], 'utf-16')!
	assert client.symbols('use')!.len > 0
	dep := root + '/string/dep/api.v'
	saved := os.read_file(dep)!
	os.rm(dep)!
	params := '{"previousResultIds":[],"partialResultToken":0}'
	client.expect_fault('workspace/diagnostic', params, -32603)!
	source := "module main\nfn broken() int { return 'bad' }"
	os.write_file(root + '/int/main.v', source)!
	os.write_file(dep, saved)!
	files := DiagnosticFiles{}.pull(Id(i32(0)), mut client)!
	issues := files[folder.uri + '/int/main.v'].items?
	assert issues.map(it.code) == ['semantic.type_mismatch']
	client.shutdown()!
}

fn test_stdio_shared_dependency_diagnostics_respect_build_contexts() {
	root := TempDir.create('shared-diagnostic')!
	defer { root.remove() }
	all := create_shared_workspace(root)!
	base := all.uri
	shared := os.read_file(root + '/shared/api.v')!
	mut client := Client.start()
	defer { client.child.close() }
	member := WorkspaceFolder{base + '/string', 'string'}
	client.initialize_workspace([member], 'utf-16')!
	uri := base + '/shared/api.v'
	document := json2.encode(lsp.DocumentIdentifier{uri})
	params := '{"textDocument":${document}}'
	point := json2.encode(Position{2, 20})
	hover := '{"textDocument":${document},"position":${point}}'
	signature := client.document[lsp.Hover]('hover', hover)!
	assert signature.contents.value.contains('pub fn take(arg string)')
	unique := client.document[DiagnosticReport]('diagnostic', params)!
	assert unique.items?.map(it.code) == ['semantic.type_mismatch']
	client.folders([all], [member])
	cold := client.document[DiagnosticReport]('diagnostic', params)!
	assert cold.items?.len == 0
	doc := RepositoryDocument{ uri: uri, content: shared + '\nfn broken() {' }
	doc.open(mut client)
	first := client.document[DiagnosticReport]('diagnostic', params)!
	assert first.items?.map(it.code) == ['parser.expected_token']
	workspace := DiagnosticFiles{}.pull(none, mut client)!
	assert workspace.len == 5
	assert workspace[uri].items? == first.items?
	repeat := workspace.pull(none, mut client)!
	for _, file in repeat {
		assert file.kind == .unchanged
	}
	client.shutdown()!
}

struct SelectedRange {
	range Range @[required]
}

fn test_stdio_selection_ranges_follow_incremental_edits() {
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize('{"capabilities":{}}')!
	mut doc := RepositoryDocument{ uri: 'untitled:x', content: 'fn f(){foo}' }
	doc.open(mut client)
	query := '{"textDocument":{"uri":"untitled:x"},' +
		'"positions":[{"line":0,"character":8}]}'
	first := client.document[[]SelectedRange]('selectionRange', query)!
	range := Range{Position{0, 7}, Position{0, 10}}
	assert first[0].range == range
	doc.change([Edit{range, 'bar_baz'}], mut client)!
	next := client.document[[]SelectedRange]('selectionRange', query)!
	assert next[0].range == Range{range.start, Position{0, 14}}
	client.shutdown()!
}

fn test_stdio_folding_ranges_follow_incremental_edits() {
	mut client := Client.start()
	defer { client.child.close() }
	fold := '{"foldingRange":{"lineFoldingOnly":true}}'
	client.initialize('{"capabilities":{"textDocument":${fold}}}')!
	source := 'fn f(){\nwork()\n}\n'
	mut doc := RepositoryDocument{ uri: 'untitled:x', content: source }
	doc.open(mut client)
	query := '{"textDocument":{"uri":"untitled:x"}}'
	items := client.document[[]map[string]json2.Any]('foldingRange', query)!
	assert items[0]['startLine']!.int() == 0
	assert items[0]['endLine']!.int() == 1
	assert 'startCharacter' !in items[0]
	lines := Range{Position{1, 0}, Position{2, 0}}
	doc.change([Edit{lines, ''}], mut client)!
	empty := client.call('textDocument/foldingRange', query)!
	assert empty.json_str() == '[]'
	client.shutdown()!
}

fn test_stdio_navigation_links_follow_edits_and_close() {
	for method in ['declaration', 'definition', 'typeDefinition'] {
		mut client := Client.start()
		defer { client.child.close() }
		client.navigation_transcript(method)!
	}
}

fn test_stdio_workspace_symbol_search_spans_open_documents() {
	mut client := Client.start()
	defer { client.child.close() }
	caps := client.initialize('{"capabilities":{}}')!
	provider := caps['workspaceSymbolProvider']! as map[string]json2.Any
	assert !provider['resolveProvider']!.bool()
	for name in ['Second', 'First'] {
		uri := 'untitled:${name}'
		doc := RepositoryDocument{ uri: uri, content: 'struct ${name} {}' }
		doc.open(mut client)
	}
	first := client.symbols('')!
	assert first.len == 2 && first[0].name == 'First'
	client.close_document('untitled:First')
	assert client.symbols('')!.map(it.name) == ['Second']
	client.shutdown()!
}

fn test_stdio_local_rename_returns_versioned_edits() {
	mut client := Client.start()
	defer { client.child.close() }
	capabilities := '{"textDocument":{"rename":{"prepareSupport":true}},' +
		'"workspace":{"workspaceEdit":{"documentChanges":true}}}'
	caps := client.initialize('{"capabilities":${capabilities}}')!
	rename := caps['renameProvider']! as map[string]json2.Any
	assert rename['prepareProvider']!.bool()
	content := 'fn f(x int) { use(x) }'
	mut doc := RepositoryDocument{'untitled:rename', content, 4}
	doc.open(mut client)
	params := '{"textDocument":{"uri":"untitled:rename"},' +
		'"position":{"line":0,"character":5},"newName":"value"}'
	report := client.document[WorkspaceEdit]('rename', params)!
	assert report.documents.len == 1
	change := report.documents[0]
	assert change.text_document.version == ?i32(4)
	assert change.edits.len == 2
	assert change.edits[0].new_text == 'value'
	doc.change([Edit{ text: doc.content }], mut client)!
	latest := client.document[WorkspaceEdit]('rename', params)!
	assert latest.documents[0].text_document.version == ?i32(5)
	assert latest.documents[0].edits == change.edits
	client.shutdown()!
}

fn test_stdio_completion_projects_local_edits() {
	mut client := Client.start()
	defer { client.child.close() }
	caps := client.initialize('{"capabilities":{}}')!
	completion := caps['completionProvider']! as map[string]json2.Any
	assert completion['resolveProvider']!.bool()
	doc := RepositoryDocument{
		uri:     'untitled:completion'
		content: 'fn f(value int) { use(va) }'
	}
	doc.open(mut client)
	report := client.complete(doc.uri, Position{0, 24})!
	assert report.items.len == 1
	assert report.items[0].label == 'value'
	assert report.items[0].text_edit.range.start.character == 22
	assert report.items[0].text_edit.range.end.character == 24
	client.shutdown()!
}

fn test_stdio_initialization_loads_disk_modules_and_isolates_roots() {
	for encoding in ['utf-8', 'utf-16', 'utf-32'] {
		check_stdio_workspace(encoding)!
	}
}

fn check_stdio_workspace(encoding string) ! {
	root := TempDir.create('workspace 中 space')!
	defer { root.remove() }
	declarations := {
		'one': 'First'
		'two': 'Second'
	}
	mut fixtures := []WorkspaceFixture{cap: declarations.len}
	for name, type_name in declarations {
		directory := os.join_path_single(root, name)
		fixtures << WorkspaceFixture.create(directory, type_name)!
	}
	mut client := Client.start()
	defer { client.child.close() }
	folders := fixtures.map(it.folder)
	client.initialize_workspace(folders, encoding)!
	for fixture in fixtures {
		fixture.verify(mut client)!
	}
	client.shutdown()!
}

type FixtureFiles = map[string]string

fn (files FixtureFiles) write(root string) ! {
	for name, content in files {
		path := os.join_path_single(root, name)
		os.mkdir_all(os.dir(path))!
		os.write_file(path, content)!
	}
}

struct WorkspaceFixture {
	folder    lsp.WorkspaceFolder
	type_name string
}

fn WorkspaceFixture.create(path string, type_name string) !WorkspaceFixture {
	os.mkdir_all(path)!
	os.write_file(path + '/v.mod', 'Module {}')!
	source := 'module main\nstruct ${type_name} {}\n' +
		'fn target(value ${type_name}) {}'
	os.write_file(path + '/types.v', source)!
	content := 'module main\nfn f(index int, data []int) {\n' +
		' target(data[])\n}'
	os.write_file(path + '/main.v', content)!
	uri := TempDir.file_uri(path)!
	folder := WorkspaceFolder{uri, os.file_name(path)}
	return WorkspaceFixture{folder, type_name}
}

fn (f WorkspaceFixture) verify(mut client Client) ! {
	root := f.folder.uri
	uri := root + '/main.v'
	type_name := f.type_name
	params := '{"textDocument":{"uri":"${uri}"},' +
		'"position":{"line":2,"character":8}}'
	signature := client.call('textDocument/signatureHelp', params)!
	help := json2.decode[SignatureHelp](signature.json_str())!
	assert help.signatures[0].label == 'fn target(value ${type_name})'
	items := client.complete(uri, Position{2, 13})!.items
	expected := [type_name, 'data', 'f', 'index', 'target']
	assert items.map(it.label) == expected
	assert items[1].text_edit.range == Range{Position{2, 13}, Position{2, 13}}
	content := 'module main\nstruct Overlay {}'
	opened := '{"jsonrpc":"2.0","method":"textDocument/didOpen",' +
		'"params":{"textDocument":{"uri":"${root}/types.v",' +
		'"languageId":"v","version":1,"text":${json2.encode(content)}}}}'
	client.send(opened)
	symbols := client.call('workspace/symbol', '{"query":"Overlay"}')!
	assert (symbols as []json2.Any).len == 1
	client.close_document('${root}/types.v')
	restored := client.call('textDocument/signatureHelp', params)!
	assert restored.json_str() == signature.json_str()
	found := client.call('workspace/symbol', '{"query":"${type_name}"}')!
	assert (found as []json2.Any).len == 1
}

fn test_stdio_folder_changes_preserve_overlays_and_reread_returning_files() {
	root := TempDir.create('folders #')!
	defer { root.remove() }
	one := WorkspaceFixture.create(root + '/one', 'First')!.folder
	two := WorkspaceFixture.create(root + '/two', 'Second')!.folder
	old_files := []string{len: 96, init: root + '/one/item_${index}.v'}
	for i, path in old_files {
		os.write_file(path, 'module main\nstruct FirstMember${i} {}')!
	}
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([one], 'utf-16')!
	uri := one.uri + '/main.v'
	overlay := 'module main\nstruct Overlay {}'
	doc := RepositoryDocument{ uri: uri, content: overlay }
	doc.open(mut client)
	assert client.symbols('Overlay')!.len == 1
	assert client.symbols('FirstMember')!.len == old_files.len
	types := one.uri + '/types.v'
	params := json2.encode(lsp.DocumentParams{lsp.DocumentIdentifier{types}})
	client.document[[]SymbolInformation]('documentSymbol', params)!
	invalid := WorkspaceFolder{'untitled:invalid', 'invalid'}
	client.folders([two, invalid], [one])
	assert client.response()!['method']!.str() == 'window/logMessage'
	assert client.symbols('Overlay')!.len == 1
	assert client.symbols('Second')!.len == 0
	client.folders([two], [one])
	assert client.symbols('Overlay')!.len == 0
	assert client.symbols('Second')!.len == 1
	os.write_file(root + '/one/types.v', 'module main\nstruct Revised {}')!
	for path in old_files { os.write_file(path, 'module main')! }
	client.folders([one], [])
	assert client.symbols('Revised')!.len == 1
	assert client.symbols('First')!.len == 0
	saved := 'module main\nstruct Saved {}'
	target := RepositoryDocument{ uri: types, content: saved }
	target.open(mut client)
	assert client.symbols('Saved')!.len == 1
	os.write_file(root + '/one/types.v', saved)!
	client.close_document(types)
	assert client.symbols('Saved')!.len == 1
	assert client.symbols('Revised')!.len == 0
	client.folders([], [one, two])
	assert client.symbols('Second')!.len == 0
	assert client.symbols('Overlay')!.len == 1
	client.shutdown()!
}

fn test_stdio_workspace_recovers_when_the_root_appears_after_initialize() {
	folder := TempDir.create('retry')!
	defer { folder.remove() }
	root := os.join_path_single(folder, 'missing')
	base := TempDir.file_uri(root)!
	mut client := Client.start()
	defer { client.child.close() }
	params := '{"capabilities":{},"rootUri":"${base}"}'
	client.initialize(params)!
	failure := client.response()!
	assert failure['method']!.str() == 'window/logMessage'
	detail := failure['params']! as map[string]json2.Any
	assert detail['message']!.str().contains(root)
	os.mkdir(root)!
	os.write_file(root + '/types.v', 'module main\nstruct Disk {}')!
	os.symlink('missing.v', root + '/dangling.v')!
	os.symlink('cycle.v', root + '/cycle.v')!
	corrupt := root + '/invalid.v'
	os.write_file(corrupt, [u8(0xff)].bytestr())!
	method := 'workspace/didChangeWatchedFiles'
	created := '{"uri":"${base}/types.v","type":1}'
	client.send('{"jsonrpc":"2.0","method":"${method}",' +
		'"params":{"changes":[${created}]}}')
	rows := client.symbols('')!
	assert rows.map(it.name) == ['Disk']
	os.write_file(corrupt, 'module main\nstruct Recovered {}')!
	uri := json2.encode(TempDir.file_uri(corrupt)!)
	event := '{"uri":${uri},"type":2}'
	client.send('{"jsonrpc":"2.0","method":"${method}",' +
		'"params":{"changes":[${event}]}}')
	recovered := client.symbols('')!
	assert recovered.map(it.name) == ['Recovered', 'Disk']
	client.shutdown()!
}

fn test_stdio_imports_are_resolved_in_their_own_module() {
	root := TempDir.create('imports')!
	defer { root.remove() }
	header := 'import dep as api { }'
	one := header + '\nfn f(value api.One) {}'
	two := header + '\nfn f(value api.Two) {}'
	clash := header + '\nimport other as api\nfn f(value api.One) {}'
	exported := 'pub struct One {}\npub struct Taken {}\nstruct Hidden {}'
	files := FixtureFiles({
		'v.mod':             'Module {}'
		'one/main.v':        one + '\nstruct Taken {}'
		'one/dep/types.v':   exported
		'two/main.v':        two
		'two/dep/types.v':   'pub struct Two {}\nstruct Hidden {}'
		'lost/main.v':       one
		'clash/main.v':      clash
		'clash/dep/lib.v':   'pub struct One {}'
		'clash/other/lib.v': 'pub struct Other {}'
	})
	files.write(root)!
	mut client := Client.start()
	defer { client.child.close() }
	folder := WorkspaceFolder{root.uri(), 'imports'}
	client.initialize_workspace([folder], 'utf-16')!
	partial := RepositoryDocument{
		uri:     folder.uri + '/one/main.v'
		content: 'import dep { '
	}
	partial.open(mut client)
	eof := Position{0, partial.content.len}
	options := client.complete(partial.uri, eof)!
	assert options.items.map(it.label) == ['One', 'Taken']
	client.close_document(partial.uri)
	inside := Position{0, header.index('}')?}
	expected := {
		'one':   ['One']
		'two':   ['Two']
		'lost':  []string{}
		'clash': ['One']
	}
	for name, names in expected {
		path := name + '/main.v'
		source := files[path]
		uri := folder.uri + '/' + path
		doc := '{"textDocument":{"uri":"${uri}"}'
		report := client.complete(uri, inside)!
		assert report.items.map(it.label) == names, name
		snapshot := Snapshot.new(source)!
		member := source.index('api.')? + 'api.'.len + 1
		point := snapshot.position(member, .utf16)!
		params := doc + ',"position":${json2.encode(point)}}'
		members := client.document[CompletionList]('completion', params)!
		targets := if name == 'clash' { []string{} } else { names }
		assert members.items.map(it.label) == targets, name
		reply := client.call('textDocument/definition', params)!
		assert (reply is json2.Null) == (targets.len == 0), name
		if targets.len == 0 { continue }
		locations := json2.decode[[]Location](reply.json_str())!
		assert locations.len == 1
		assert locations[0].uri == folder.uri + '/${name}/dep/types.v'
		assert locations[0].range.start == Position{0, 11}
	}
	client.shutdown()!
}

fn test_stdio_nested_document_keeps_navigation_and_workspace_scope() {
	root := TempDir.create('nested')!
	defer { root.remove() }
	child := root + '/tools-bin/lib'
	os.mkdir_all(child)!
	os.write_file(root + '/v.mod', 'Module {}')!
	os.write_file(root + '/main.v', 'module main\nfn main() {}')!
	os.write_file(child + '/types.v', 'module lib\npub struct Nested {}')!
	content := 'module lib\nfn use(value Nested) Nested {\n return value\n}'
	os.write_file(child + '/main.v', content)!
	mut client := Client.start()
	defer { client.child.close() }
	folder := WorkspaceFolder{root.uri(), 'nested'}
	base := TempDir.file_uri(child)!
	target := base + '/types.v'
	client.initialize_workspace([folder], 'utf-16')!
	symbols := client.symbols('Nested')!
	assert symbols.map(it.location.uri) == [target]
	uri := base + '/main.v'
	params := '{"textDocument":{"uri":"${uri}"},' +
		'"position":{"line":1,"character":14}}'
	definition := client.call('textDocument/definition', params)!
	locations := json2.decode[[]Location](definition.json_str())!
	assert locations.len == 1
	assert locations[0].uri == target
	assert locations[0].range == Range{Position{1, 11}, Position{1, 17}}
	opened := '{"jsonrpc":"2.0","method":"textDocument/didOpen",' +
		'"params":{"textDocument":{"uri":"${uri}","languageId":"v",' +
		'"version":1,"text":${json2.encode(content)}}}}'
	client.send(opened)
	completion := params.replace('"line":1', '"line":2')
	result := client.call('textDocument/completion',
		completion.replace('"character":14', '"character":10'))!
	items := json2.decode[CompletionList](result.json_str())!.items
	assert items.map(it.label) == ['value']
	overlay_text := json2.encode('module lib\nfn overlay() {}')
	changed := '{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":{"textDocument":{"uri":"${uri}","version":2},' +
		'"contentChanges":[{"text":${overlay_text}}]}}'
	client.send(changed)
	assert client.symbols('overlay')!.map(it.location.uri) == [uri]
	client.close_document(uri)
	gone := client.call('workspace/symbol', '{"query":"overlay"}')!
	assert (gone as []json2.Any).len == 0
	assert client.symbols('Nested')! == symbols
	assert client.call('textDocument/definition', params)!.json_str() ==
		definition.json_str()
	client.send(opened)
	assert client.symbols('Nested')! == symbols
	client.shutdown()!
}

fn test_stdio_registers_watcher_and_refreshes_disk_symbols() {
	root := TempDir.create('watch')!
	defer { root.remove() }
	path := root + '/main.v'
	os.write_file(path, 'struct Before {}')!
	uri := json2.encode(root.uri())
	init := '{"jsonrpc":"2.0","id":1,"method":"initialize",' +
		'"params":{"rootUri":${uri},"capabilities":{"workspace":' +
		'{"didChangeWatchedFiles":{"dynamicRegistration":true}}}}}'
	mut client := Client.start()
	defer { client.child.close() }
	client.send(init)
	assert client.response()!['id']!.int() == 1
	client.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
	registration := client.response()!
	assert registration['method']!.str() == 'client/registerCapability'
	id := registration['id']!.json_str()
	client.send('{"jsonrpc":"2.0","id":${id},"result":null}')
	os.write_file(path, 'struct After {}')!
	file_uri := json2.encode(TempDir.file_uri(path)!)
	note := '{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles",' +
		'"params":{"changes":[{"uri":${file_uri},"type":2}]}}'
	client.send(note)
	rows := client.symbols('After')!
	assert rows.len == 1
	assert rows[0].name == 'After'
	client.shutdown()!
}

fn test_stdio_unsaved_file_preserves_references_after_saving_and_closing() {
	root := TempDir.create('unsaved 中')!
	defer { root.remove() }
	os.mkdir_all(root + '/left')!
	os.mkdir_all(root + '/right')!
	os.write_file(root + '/v.mod', "Module { name: 'unsaved' }")!
	library := 'module left\npub fn shared() int { return 1 }\n'
	main_text := 'module main\nimport left as api\n' +
		'fn main() { println(api.shared()) }\n'
	unsaved := 'module unindexed\nimport left as api\n' +
		'fn unsaved_consumer() { println(api.shared()) }\n'
	os.write_file(root + '/left/library.v', library)!
	os.write_file(root + '/right/library.v',
		library.replace('module left', 'module right'))!
	os.write_file(root + '/main.v', main_text)!
	uri := root.uri()
	folder := lsp.WorkspaceFolder{uri, 'unsaved'}
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([folder], 'utf-16')!
	os.mkdir_all(root + '/unindexed')!
	texts := {
		'main.v':              main_text
		'unindexed/unsaved.v': unsaved
	}
	for name, content in texts {
		encoded := json2.encode(content)
		params := '{"textDocument":{"uri":"${uri}/${name}",' +
			'"languageId":"v","version":1,"text":${encoded}}}'
		client.send('{"jsonrpc":"2.0","method":"textDocument/didOpen",' +
			'"params":${params}}')
	}
	assert !os.exists(root + '/unindexed/unsaved.v')
	definition := Range{Position{1, 7}, Position{1, 13}}
	main_range := Range{Position{2, 24}, Position{2, 30}}
	unsaved_range := Range{Position{2, 36}, Position{2, 42}}
	target := Location{'${uri}/left/library.v', definition}
	expected := [target, Location{'${uri}/main.v', main_range},
		Location{'${uri}/unindexed/unsaved.v', unsaved_range}]
	params := '{"textDocument":{"uri":"${uri}/unindexed/unsaved.v"},' +
		'"position":{"line":2,"character":36}}'
	found := client.call('textDocument/definition', params)!
	assert json2.decode[[]Location](found.json_str())! == [target]
	references := '{"textDocument":{"uri":"${uri}/main.v"},' +
		'"position":{"line":2,"character":24},' +
		'"context":{"includeDeclaration":true}}'
	locations := client.document[[]Location]('references', references)!
	assert locations == expected
	assert !os.exists(root + '/unindexed/unsaved.v')
	changed := unsaved.replace('import left', 'import right')
	change := '{"jsonrpc":"2.0","method":"textDocument/didChange",' +
		'"params":{"textDocument":{"uri":"${uri}/unindexed/unsaved.v",' +
		'"version":2},"contentChanges":[{"text":${json2.encode(changed)}}]}}'
	client.send(change)
	os.write_file(root + '/unindexed/unsaved.v', changed)!
	saved_uri := json2.encode(uri + '/unindexed/unsaved.v')
	changes := '[{"uri":${saved_uri},"type":1}]'
	client.send('{"jsonrpc":"2.0","method":' +
		'"workspace/didChangeWatchedFiles","params":{"changes":${changes}}}')
	for name in ['unindexed/unsaved.v', 'main.v'] {
		client.close_document('${uri}/${name}')
	}
	left := client.call('textDocument/references', references)!
	assert json2.decode[[]Location](left.json_str())! == expected[..2]
	right_target := Location{uri + '/right/library.v', target.range}
	right := client.call('textDocument/definition', params)!
	assert json2.decode[[]Location](right.json_str())! == [right_target]
	main_query := '{"textDocument":{"uri":"${uri}/main.v"},' +
		'"position":{"line":2,"character":24}}'
	restored := client.call('textDocument/definition', main_query)!
	assert json2.decode[[]Location](restored.json_str())! == [target]
	again := client.call('textDocument/references', references)!
	assert json2.decode[[]Location](again.json_str())! == expected[..2]
	right_query := '{"textDocument":{"uri":"${uri}/unindexed/unsaved.v"},' +
		'"position":{"line":2,"character":36},' +
		'"context":{"includeDeclaration":true}}'
	right_refs := client.call('textDocument/references', right_query)!
	right_expected := [right_target, expected[2]]
	right_locations := json2.decode[[]Location](right_refs.json_str())!
	assert right_locations == right_expected
	client.shutdown()!
}

fn test_stdio_cancels_large_parse_through_queued_requests() {
	mut client := Client.start()
	defer { client.child.close() }
	client.send('{"jsonrpc":"2.0","id":0,"method":"initialize",' +
		'"params":{"capabilities":{}}}')
	client.response()!
	client.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
	body := ' value += 1\n'.repeat(500000)
	content := 'fn huge() {\n mut value := 0\n' + body + '}\n'
	open := '{"jsonrpc":"2.0","method":"textDocument/didOpen",' +
		'"params":{"textDocument":{"uri":"untitled:cancel-large",' +
		'"languageId":"v","version":1,"text":${json2.encode(content)}}}}'
	client.send(open)
	query := '{"jsonrpc":"2.0","id":1,"method":' +
		'"textDocument/documentSymbol","params":{"textDocument":' +
		'{"uri":"untitled:cancel-large"}}}'
	client.send(query)
	for id in 2 .. 102 {
		request := '{"jsonrpc":"2.0","id":${id},"method":' +
			'"workspace/symbol","params":{"query":"never_declared"}}'
		client.send(request)
	}
	client.send('{"jsonrpc":"2.0","method":"$/cancelRequest",' +
		'"params":{"id":1}}')
	cancelled := client.response()!
	assert 'error' in cancelled, cancelled.str()
	fault := cancelled['error']! as map[string]json2.Any
	assert cancelled['id']!.int() == 1
	assert fault['code']!.int() == -32800
	for id in 2 .. 102 {
		response := client.response()!
		assert response['id']!.int() == id
		assert (response['result']! as []json2.Any).len == 0
	}
	client.close_document('untitled:cancel-large')
	client.shutdown()!
}

fn test_stdio_reference_search_crosses_empty_manifest_without_false_candidates() {
	root := TempDir.create('manifest')!
	defer { root.remove() }
	os.mkdir_all(root + '/other')!
	os.mkdir_all(root + '/invalid')!
	os.write_file(root + '/v.mod', "Module { name: 'manifest' }")!
	os.write_file(root + '/other/v.mod', '')!
	os.write_file(root + '/other/item.v', 'module other\nfn target() {}')!
	os.write_file(root + '/invalid/v.mod', 'invalid manifest')!
	decoy := 'module invalid\n' +
		'fn unrelated(tar int, arg int, rge int, get int) {}'
	os.write_file(root + '/invalid/item.v', decoy)!
	content := 'fn target() {}\nfn main() { target() }'
	os.write_file(root + '/main.v', content)!
	uri := root.uri()
	folder := lsp.WorkspaceFolder{uri, 'manifest'}
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_workspace([folder], 'utf-16')!
	params := '{"textDocument":{"uri":"${uri}/main.v",' +
		'"languageId":"v","version":1,"text":${json2.encode(content)}}}'
	client.send('{"jsonrpc":"2.0","method":"textDocument/didOpen",' +
		'"params":${params}}')
	query := '{"textDocument":{"uri":"${uri}/main.v"},' +
		'"position":{"line":1,"character":12},' +
		'"context":{"includeDeclaration":true}}'
	result := client.call('textDocument/references', query)!
	declaration := Range{Position{0, 3}, Position{0, 9}}
	usage := Range{Position{1, 12}, Position{1, 18}}
	expected := [
		Location{uri + '/main.v', declaration},
		Location{uri + '/main.v', usage},
	]
	assert json2.decode[[]Location](result.json_str())! == expected
	client.shutdown()!
}

fn test_stdio_refreshes_tokens_and_hints_after_dependency_edits() {
	root := TempDir.create('token-refresh')!
	defer { root.remove() }
	app := 'module main\nfn read(box Box) int { take(1)\n return box.value }'
	library := root + '/box.v'
	initial := 'module main\nstruct Box { value int }\nfn take(old int) {}'
	os.write_file(library, initial)!
	os.write_file(root + '/main.v', app)!
	uri := root.uri()
	refresh_caps := '{"refreshSupport":true}'
	workspace := '"semanticTokens":${refresh_caps},"inlayHint":${refresh_caps}'
	inlay := '"inlayHint":{"resolveSupport":{"properties":["tooltip"]}}'
	options := '"workspace":{${workspace}},' +
		'"textDocument":{${inlay},"semanticTokens":{"formats":["relative"],' +
		'"requests":{"full":true},"tokenTypes":["property"],' +
		'"tokenModifiers":["mutable"]}}'
	mut client := Client.start()
	defer { client.child.close() }
	init := '{"rootUri":"${uri}","capabilities":{${options}}}'
	client.initialize(init)!
	document := RepositoryDocument{ uri: uri + '/main.v', content: app }
	document.open(mut client)
	params := '{"textDocument":{"uri":"${document.uri}"}}'
	prior := client.document[SemanticTokens]('semanticTokens/full', params)!
	assert prior.data.len == 5
	assert prior.data.last() == 0
	area := Range{Position{1, 0}, Position{2, 17}}
	query := '{"textDocument":{"uri":"${document.uri}"},' +
		'"range":${json2.encode(area)}}'
	initial_hints := client.document[[]LinkedHint]('inlayHint', query)!
	assert initial_hints.len == 1
	initial_hint := initial_hints[0]
	assert initial_hint.label[0].value == 'old:'
	assert initial_hint.label[0].location?.uri == uri + '/box.v'
	assert initial_hint.tooltip == none
	mutable := initial.replace('value int', 'mut: value int')
	revised := mutable.replace('old int', 'new int')
	os.write_file(library, revised)!
	event := '{"uri":"${uri}/box.v","type":2}'
	note := '{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles",' +
		'"params":{"changes":[${event}]}}'
	client.send(note)
	refresh := client.response()!
	assert refresh['method']!.str() == 'workspace/semanticTokens/refresh'
	ack := '{"jsonrpc":"2.0","id":${refresh['id']!.json_str()},"result":null}'
	os.write_file(library, revised + '\n')!
	client.send(note)
	hint_refresh := client.response()!
	assert hint_refresh['method']!.str() == 'workspace/inlayHint/refresh'
	hint_id := hint_refresh['id']!.json_str()
	client.send('{"jsonrpc":"2.0","id":${hint_id},"result":null}')
	client.send(ack)
	repeated := client.response()!
	assert repeated['method']!.str() == refresh['method']!.str()
	client.send(ack)
	current := client.document[SemanticTokens]('semanticTokens/full', params)!
	assert current.data[..4] == prior.data[..4]
	assert current.data.len == 5
	assert current.data.last() == 1
	next_hints := client.document[[]LinkedHint]('inlayHint', query)!
	assert next_hints.map(it.label[0].value) == ['new:']
	client.expect_fault('inlayHint/resolve', json2.encode(initial_hint), -32801)!
	client.shutdown()!
}

fn test_stdio_import_links_and_argument_hints_follow_the_resolved_module() {
	root := TempDir.create('hints')!
	defer { root.remove() }
	os.mkdir_all(root + '/lib')!
	os.write_file(root + '/v.mod', "Module { name: 'hints' }")!
	signature := 'pub fn pair(left, right int) int'
	library := 'module lib\n${signature} { return left + right }\n' +
		'pub fn fill(mut values []int) {}'
	os.write_file(root + '/lib/pair.v', library)!
	content := 'module main\nimport lib as other\n' +
		'fn use(right int, mut values []int) {\n' +
		'/* 😀 */ other.pair(other.pair(1, 2), right)\n' +
		'other.fill(mut values)\nunknown(3)\n}'
	os.write_file(root + '/main.v', content)!
	uri := root.uri()
	properties := '"properties":["tooltip","label.location"]'
	hints_cap := '"inlayHint":{"resolveSupport":{${properties}}}'
	caps := '{"textDocument":{"diagnostic":{},${hints_cap}}}'
	mut client := Client.start()
	defer { client.child.close() }
	server := client.initialize('{"rootUri":"${uri}","capabilities":${caps}}')!
	links_cap := server['documentLinkProvider']! as map[string]json2.Any
	assert links_cap['resolveProvider']!.bool()
	inlays := server['inlayHintProvider']!.json_str()
	assert json2.decode[lsp.ResolveProvider](inlays)!.resolve_provider
	mut doc := RepositoryDocument{ uri: uri + '/main.v', content: content }
	doc.open(mut client)
	params := '{"textDocument":{"uri":"${doc.uri}"}}'
	links := client.document[[]DocumentLink[Range]]('documentLink', params)!
	path := Range{Position{1, 7}, Position{1, 10}}
	assert links.len == 1
	link := links[0]
	assert link.range == path && link.target == none && link.data != none
	method := 'documentLink/resolve'
	resolved := client.call(method, json2.encode(link))!
	full_link := json2.decode[DocumentLink[Range]](resolved.json_str())!
	assert full_link.target? == uri + '/lib/pair.v'
	assert full_link.range == path && full_link.data == link.data
	assert client.call(method, resolved.json_str())! == resolved
	snapshot := Snapshot.new(content)!
	start := content.index('other.pair(1')?
	area := snapshot.range(start, content.len, .utf16)!
	query := '{"textDocument":{"uri":"${doc.uri}"},' +
		'"range":${json2.encode(area)}}'
	hints := client.document[[]LinkedHint]('inlayHint', query)!
	names := ['left', 'left', 'right']
	assert hints.len == names.len
	assert hints.all(it.kind == 2 && it.padding_right)
	points := [start, content.index('1, 2')?, content.index('2),')?]
	source := Snapshot.new(library)!
	for i, offset in points {
		hint := hints[i]
		name := names[i]
		part := hint.label[0]
		assert part == lsp.HintPart{ value: name + ':' }
		assert hint.position == snapshot.position(offset, .utf16)!
		assert hint.tooltip == none && hint.data != none
		reply := client.call('inlayHint/resolve', json2.encode(hint))!
		full := json2.decode[LinkedHint](reply.json_str())!
		location := full.label[0].location?
		word := library.index(name)?
		selection := source.range(word, word + name.len, .utf16)!
		assert location == Location{uri + '/lib/pair.v', selection}
		assert full.tooltip?.value == signature
	}
	shifted := DocumentLink[Range]{ ...link, range: area }
	client.expect_fault(method, json2.encode(shifted), -32602)!
	doc.change([Edit{ text: content + '\n' }], mut client)!
	client.expect_fault('inlayHint/resolve', json2.encode(hints[0]), -32801)!
	client.expect_fault(method, json2.encode(link), -32801)!
	client.shutdown()!
}

fn test_stdio_quickfix_applies_only_verified_versioned_delimiters() {
	mut client := Client.start()
	defer { client.child.close() }
	provider := client.actions(['quickfix'], false)!
	assert !provider.resolve_provider
	assert provider.kinds == [lsp.quickfix]
	mut doc := RepositoryDocument{
		uri:     'untitled:fix.v'
		content: 'fn first() { /* 😀 */ println(1 }\nfn next() { mut x := }'
	}
	doc.open(mut client)
	params := '{"textDocument":{"uri":"${doc.uri}"}}'
	report := client.document[DiagnosticReport]('diagnostic', params)!
	items := report.items?
	assert items.len == 2
	issue := items[0]
	query := '{"textDocument":{"uri":"${doc.uri}"},' +
		'"range":${json2.encode(issue.range)},"context":{"diagnostics":[]}}'
	actions := client.document[[]CodeAction]('codeAction', query)!
	assert actions.len == 1
	action := actions[0]
	assert action.kind == lsp.quickfix && action.data == none
	change := action.edit?.documents[0]
	assert change.text_document == lsp.DocumentVersion{doc.uri, 1}
	input := Snapshot.new(doc.content)!
	at := doc.content.index('1 }')? + 1
	insertion := input.range(at, at, .utf16)!
	assert change.edits == [lsp.TextEdit{insertion, ')'}]
	doc.change([Edit{insertion, ')'}], mut client)!
	current := client.document[DiagnosticReport]('diagnostic', params)!
	assert current.items? == items[1..]
	stale := client.call('textDocument/codeAction', query)!
	assert (stale as []json2.Any).len == 0
	client.shutdown()!
}

fn test_stdio_fix_all_resolves_the_verified_edits_for_one_document_version() {
	mut client := Client.start()
	defer { client.child.close() }
	provider := client.actions(['quickfix', 'source'], true)!
	assert provider.resolve_provider
	supported := [lsp.quickfix, lsp.fix_all, lsp.organize_imports]
	assert provider.kinds == supported
	mut doc := RepositoryDocument{
		uri:     'untitled:batch.v'
		content: "fn one() { println('😀'); println(1 }\nfn two() { println(2 }"
	}
	doc.open(mut client)
	snapshot := Snapshot.new(doc.content)!
	at := doc.content.index('1 }')? + 1
	selection := snapshot.range(at + 1, at + 1, .utf16)!
	point := snapshot.range(at, at, .utf16)!
	last := doc.content.index('2 }')? + 1
	tail := snapshot.range(last, last, .utf16)!
	document := '"textDocument":{"uri":"${doc.uri}"}'
	area := '${document},"range":${json2.encode(selection)}'
	context := '"context":{"diagnostics":[],"only":["quickfix","source.fixAll"]}'
	params := '{${area},${context}}'
	listed := client.document[[]CodeAction]('codeAction', params)!
	assert listed.map(it.kind) == [lsp.quickfix, lsp.fix_all]
	assert listed.all(it.edit == none && it.data != none)
	fix := lsp.TextEdit{point, ')'}
	bulk := [fix, lsp.TextEdit{tail, ')'}]
	expected := {
		lsp.quickfix: [fix]
		lsp.fix_all:  bulk
	}
	for action in listed {
		reply := client.call('codeAction/resolve', json2.encode(action))!
		resolved := json2.decode[CodeAction](reply.json_str())!
		change := resolved.edit?.documents[0]
		assert resolved.data == action.data
		assert resolved.title == action.title && resolved.kind == action.kind
		assert change.text_document == lsp.DocumentVersion{doc.uri, 1}
		assert change.edits == expected[action.kind]
	}
	edits := bulk.reverse().map(Edit{it.range, it.new_text})
	doc.change(edits, mut client)!
	client.expect_fault('codeAction/resolve', json2.encode(listed[1]), -32801)!
	report := client.document[DiagnosticReport]('diagnostic', '{${document}}')!
	assert report.items?.len == 0
	client.shutdown()!
}

fn test_stdio_field_edits_preserve_values_and_use_the_visible_record() {
	root := TempDir.create('fields')!
	defer { root.remove() }
	library := 'module model\npub struct Pair[T] {\n hidden int\npub:\n' +
		' first T\n second T\n}\npub type IntPair = Pair[int]\n' +
		'pub fn take(n int, p IntPair) {}'
	content := 'module main\nimport model as m\nfn main() {\n' +
		' _ := m.IntPair{\n first: 1\n /* 😀 */ \n }\n' +
		' m.take(1, first: 1, /* 😀 args */ )\n}'
	files := FixtureFiles({
		'v.mod':        'Module {}'
		'main.v':       content
		'model/pair.v': library
	})
	files.write(root)!
	mut client := Client.start()
	defer { client.child.close() }
	base := root.uri()
	client.initialize_repository(base)!
	mut doc := RepositoryDocument{ uri: base + '/main.v', content: content }
	doc.open(mut client)
	for marker in ['/* 😀 */ ', '/* 😀 args */ '] {
		start := doc.content.index(marker)? + marker.len
		point := Snapshot.new(doc.content)!.position(start, .utf16)!
		options := client.complete(doc.uri, point)!
		assert options.items.map(it.label) == ['second']
		item := options.items[0]
		assert item.kind? == 5
		edit := item.text_edit
		gap := Range{point, point}
		assert edit == lsp.TextEdit{gap, 'second: '}
		doc.change([Edit{edit.range, edit.new_text + '2'}], mut client)!
		updated := Snapshot.new(doc.content)!
		inside := updated.position(start + 2, .utf16)!
		labels := client.complete(doc.uri, inside)!
		assert labels.items.len == 1
		range := updated.range(start, start + 'second'.len, .utf16)!
		replacement := lsp.TextEdit{range, 'second'}
		assert labels.items[0].text_edit == replacement
		doc.change([Edit{range, ''}], mut client)!
		missing := client.complete(doc.uri, point)!
		assert missing.items.map(it.label) == ['second']
		assert missing.items[0].text_edit == lsp.TextEdit{gap, 'second'}
		doc.change([Edit{gap, 'second'}], mut client)!
	}
	client.shutdown()!
}

fn test_stdio_expected_enum_completion_and_instantiated_type_hints() {
	content := 'module main\nenum Tone { blue red }\nstruct Point { x int }\n' +
		'fn echo[T](v T) T { return v }\n' +
		'fn paint(t Tone) Tone { return .red }\nfn work(p Point) {\n' +
		' value := echo(echo(p))\n paint(.bl)\n println(value.x)\n}'
	mut client := Client.start()
	defer { client.child.close() }
	caps := '{"textDocument":{"inlayHint":{}}}'
	provider := client.initialize('{"capabilities":${caps}}')!
	inlays := provider['inlayHintProvider']!.json_str()
	assert !json2.decode[lsp.ResolveProvider](inlays)!.resolve_provider
	doc := RepositoryDocument{ uri: 'untitled:inference.v', content: content }
	doc.open(mut client)
	args := '{"textDocument":{"uri":"${doc.uri}"}'
	query := args + ',"position":{"line":7,"character":10}}'
	list := client.document[CompletionList]('completion', query)!
	assert list.items.map(it.label) == ['blue']
	item := list.items[0]
	assert item.kind? == 20
	assert item.text_edit.range == Range{Position{7, 8}, Position{7, 10}}
	area := Range{Position{6, 0}, Position{7, 0}}
	params := args + ',"range":${json2.encode(area)}}'
	hints := client.document[[]LinkedHint]('inlayHint', params)!
	assert hints.map(it.label[0].value) == [': Point', 'v:', 'v:']
	point := Range{Position{2, 7}, Position{2, 12}}
	assert hints[0].label[0].location? == Location{doc.uri, point}
	assert hints[0].data == none
	mut ready := json2.decode[map[string]json2.Any](json2.encode(hints[0]))!
	ready['paddingLeft'] = true
	resolved := client.call('inlayHint/resolve', json2.encode(ready))!
	assert resolved == json2.Any(ready)
	assert hints.map(it.kind) == [1, 2, 2]
	assert hints[0].position == Position{6, 6}
	client.shutdown()!
}

fn test_stdio_interface_navigation_across_workspace_modules() {
	check_interface_navigation('string', 'e.label')!
	check_interface_navigation('(string, int)', 'e.label, n')!
}

fn check_interface_navigation(result string, expression string) ! {
	root := TempDir.create('interfaces')!
	defer { root.remove() }
	os.mkdir_all(root + '/api')!
	os.mkdir_all(root + '/impl')!
	os.write_file(root + '/v.mod', "Module { name: 'relations' }")!
	spec := [
		'module api',
		'pub interface Reader { read(int) ${result} }',
		'pub interface Named { Reader\nlabel string }',
	].join('\n')
	read := 'fn (e Entry) read(n int) ${result}'
	concrete := [
		'module impl',
		'pub struct Entry { label string }',
		'${read} { return ${expression} }',
		'pub struct Swapped {}',
		"fn (s Swapped) read(n int) (int, string) { return n, '' }",
		'pub struct Optional {}',
		'fn (s Optional) read(n int) ?(string, int) { return none }',
	].join('\n')
	os.write_file(root + '/main.v', 'module main\nimport api\nimport impl')!
	os.write_file(root + '/api/api.v', spec)!
	os.write_file(root + '/impl/entry.v', concrete)!
	base := root.uri()
	doc := base + '/api/api.v'
	target := base + '/impl/entry.v'
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_repository(base)!
	query := '{"textDocument":{"uri":"${doc}"},"position":'
	ranges := [
		Range{Position{1, 11}, Position{1, 16}},
		Range{Position{2, 13}, Position{2, 17}},
	]
	for i, column in [14, 23] {
		point := query + '{"line":1,"character":${column}}}'
		hits := client.document[[]Location]('implementation', point)!
		assert hits == [Location{target, ranges[i]}]
	}
	point := query + '{"line":1,"character":14}}'
	prepared := client.call('textDocument/prepareTypeHierarchy', point)!
	mut items := json2.decode[[]HierarchyItem](prepared.json_str())!
	methods := ['subtypes', 'subtypes', 'supertypes', 'supertypes']
	names := ['Named', 'Entry', 'Named', 'Reader']
	for slot, action in methods {
		assert items.len == 1
		params := '{"item":${json2.encode(items[0])}}'
		method := 'typeHierarchy/' + action
		reply := client.call(method, params)!
		items = json2.decode[[]HierarchyItem](reply.json_str())!
		assert items.len == 1 && items[0].name == names[slot]
	}
	stale := '{"item":${json2.encode(items[0])}}'
	document := RepositoryDocument{ uri: doc, content: '\n' + spec }
	document.open(mut client)
	changed := client.call('typeHierarchy/subtypes', stale)!
	assert changed is json2.Null
	client.shutdown()!
}

fn test_stdio_call_hierarchy_groups_direct_calls_across_files() {
	root := TempDir.create('calls')!
	defer { root.remove() }
	os.mkdir_all(root + '/api')!
	os.write_file(root + '/v.mod', "Module { name: 'calls' }")!
	api := 'module api\npub fn leaf() { leaf() }\npub struct Engine {}\n' +
		'pub fn (e Engine) work() {}'
	content := [
		'module main',
		'import api',
		'fn caller(e api.Engine) {',
		' /* 😀 */ api.leaf()',
		' api.leaf()',
		' cb := api.leaf',
		' cb()',
		' delayed := fn () { api.leaf() }',
		' e.work()',
		'}',
	].join('\n')
	os.write_file(root + '/api/api.v', api)!
	os.write_file(root + '/main.v', content)!
	base := root.uri()
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_repository(base)!
	uri := base + '/api/api.v'
	query := '{"textDocument":{"uri":"${uri}"},' +
		'"position":{"line":1,"character":7}}'
	prepared := client.document[[]HierarchyItem]('prepareCallHierarchy', query)!
	assert prepared.len == 1
	leaf := prepared[0]
	assert leaf.name == 'leaf' && leaf.uri == uri && leaf.kind == 12
	params := '{"item":${json2.encode(leaf)}}'
	reply := client.call('callHierarchy/incomingCalls', params)!
	incoming := json2.decode[[]lsp.IncomingCall](reply.json_str())!
	assert incoming.len == 2
	callers := incoming.filter(it.from.name == 'caller')
	assert callers.len == 1
	caller := callers[0]
	assert caller.from.uri == base + '/main.v'
	direct := [
		Range{Position{3, 14}, Position{3, 18}},
		Range{Position{4, 5}, Position{4, 9}},
	]
	assert caller.from_ranges == direct
	self := incoming.filter(it.from.name == 'leaf')
	assert self.len == 1
	assert self[0].from_ranges == [Range{Position{1, 16}, Position{1, 20}}]
	next := '{"item":${json2.encode(caller.from)}}'
	result := client.call('callHierarchy/outgoingCalls', next)!
	outgoing := json2.decode[[]lsp.OutgoingCall](result.json_str())!
	assert outgoing.map(it.to.name) == ['leaf', 'work']
	assert outgoing[0].from_ranges == direct
	assert outgoing[1].to.kind == 6
	assert outgoing[1].to.detail? == 'pub fn (e Engine) work()'
	assert outgoing[1].from_ranges == [Range{Position{8, 3}, Position{8, 7}}]
	doc := RepositoryDocument{ uri: uri, content: '\n' + api }
	doc.open(mut client)
	assert client.call('callHierarchy/incomingCalls', params)! is json2.Null
	client.shutdown()!
}

fn test_stdio_selected_field_lenses_use_negotiated_positions() {
	mut client := Client.start()
	defer { client.child.close() }
	show := '"showReferencesCommand":"client.locations"'
	lenses := '"codeLens":{"implementations":false,"referenceKinds":["field"]}'
	general := '"general":{"positionEncodings":["utf-8"]}'
	options := '"initializationOptions":{${show},${lenses}}'
	client.initialize('{"capabilities":{${general}},${options}}')!
	source := 'module main\nstruct Box { /* 😀 */ value int }\n' +
		'fn get(b Box) int { return b.value }'
	root := TempDir.create('field-lens')!
	defer { root.remove() }
	path := root + '/fields.v'
	link := root + '/open.v'
	os.write_file(path, source)!
	os.symlink(path, link)!
	uri := TempDir.file_uri(link)!
	doc := RepositoryDocument{ uri: uri, content: source }
	doc.open(mut client)
	query := json2.encode(lsp.DocumentParams{lsp.DocumentIdentifier{uri}})
	found := client.document[[]ListedLens]('codeLens', query)!
	assert found.len == 1
	assert found[0].range == Range{Position{1, 24}, Position{1, 29}}
	hits := client.lens_locations(found[0], '1 reference', uri)!
	expected := Range{Position{2, 29}, Position{2, 34}}
	target := TempDir.file_uri(path)!
	assert hits == [Location{target, expected}]
	data := found[0].data?
	wrong := lsp.LensData{ ...data, kind: .implementation }
	invalid := ListedLens{found[0].range, wrong}
	client.expect_fault('codeLens/resolve', json2.encode(invalid), -32602)!
	os.write_file(root + '/other.v', source)!
	os.rm(link)!
	os.symlink(root + '/other.v', link)!
	client.expect_fault('codeLens/resolve', json2.encode(found[0]), -32801)!
	client.shutdown()!
}

fn test_stdio_contract_lenses_follow_qualified_interface_uses() {
	root := TempDir.create('contracts')!
	defer { root.remove() }
	api := 'pub interface Price {\n price() int\n}'
	offer := 'fn quote() buy.Price { return Item{} }'
	lines := [
		'module main',
		'import shop.buyer as buy',
		'import seller',
		'struct Item implements seller.Price {}',
		'fn (v Item) price() int { return 1 }',
		offer,
	]
	source := lines.join('\n')
	files := FixtureFiles({
		'v.mod':            'Module {}'
		'shop/buyer/api.v': 'module buyer\n' + api
		'seller/api.v':     'module seller\n' + api
		'main.v':           source
	})
	files.write(root)!
	mut client := Client.start()
	defer { client.child.close() }
	base := root.uri()
	show := '"showReferencesCommand":"client.locations"'
	options := '{${show},"codeLens":{"references":false}}'
	params := '{"rootUri":"${base}","capabilities":{},' +
		'"initializationOptions":${options}}'
	client.initialize(params)!
	uri := base + '/main.v'
	mut doc := RepositoryDocument{ uri: uri, content: source }
	doc.open(mut client)
	query := json2.encode(lsp.DocumentParams{lsp.DocumentIdentifier{uri}})
	lenses := client.document[[]ListedLens]('codeLens', query)!
	assert lenses.len == 2
	buyer := base + '/shop/buyer/api.v'
	seller := base + '/seller/api.v'
	title := 'implements buy.Price, seller.Price'
	typ := Range{Position{1, 14}, Position{1, 19}}
	method := Range{Position{2, 1}, Position{2, 6}}
	expected := [Location{buyer, typ}, Location{seller, typ}]
	assert client.lens_locations(lenses[0], title, uri)! == expected
	both := [Location{buyer, method}, Location{seller, method}]
	assert client.lens_locations(lenses[1], title, uri)! == both
	updated := source.replace('return Item{}', 'panic("offline")')
	doc.change([Edit{ text: updated }], mut client)!
	current := client.document[[]ListedLens]('codeLens', query)!
	remaining := 'implements Price'
	hits := client.lens_locations(current[1], remaining, uri)!
	assert hits == [Location{seller, method}]
	client.shutdown()!
}

fn test_stdio_resolves_code_lenses_across_build_contexts() {
	root := TempDir.create('lenses')!
	defer { root.remove() }
	folder := create_shared_workspace(root)!
	base := folder.uri
	path := root + '/shared/api.v'
	spec := os.read_file(path)! + '\npub interface Reader { read() int }\n' +
		'pub struct Common {}\npub fn (c Common) read() int { return 1 }'
	os.write_file(path, spec)!
	for name in ['int', 'string'] {
		file := root + '/${name}/main.v'
		source := os.read_file(file)!
		item := 'struct Local {}\nfn (v Local) read() int { return 1 }'
		os.write_file(file, source + '\n' + item)!
	}
	caller := root + '/int/main.v'
	saved := os.read_file(caller)!
	stale := 'fn obsolete() { shared.use() }\nstruct Extra {}\n' +
		'fn (x Extra) read() int { return 1 }'
	os.write_file(caller, saved + '\n' + stale)!
	mut client := Client.start()
	defer { client.child.close() }
	show := '"showReferencesCommand":"client.locations"'
	refresh := '"workspace":{"codeLens":{"refreshSupport":true}}'
	caps := '{${refresh},"textDocument":{"diagnostic":{}}}'
	params := '{"rootUri":"${base}","capabilities":${caps},' +
		'"initializationOptions":{${show}}}'
	providers := client.initialize(params)!
	assert 'executeCommandProvider' !in providers
	provider := providers['codeLensProvider']! as map[string]json2.Any
	assert provider['resolveProvider']!.bool()
	uri := base + '/shared/api.v'
	mut doc := RepositoryDocument{ uri: uri, content: spec }
	doc.open(mut client)
	query := json2.encode(lsp.DocumentParams{lsp.DocumentIdentifier{uri}})
	lenses := client.document[[]ListedLens]('codeLens', query)!
	assert lenses.len == 9
	assert lenses[1].range == Range{Position{3, 14}, Position{3, 20}}
	assert lenses[1].data?.kind == .implementation
	assert lenses[2].data?.kind == .reference
	assert lenses[3].data?.kind == .implementation
	assert client.symbols('Reader')!.len > 0
	dep := root + '/string/dep/api.v'
	dependency := os.read_file(dep)!
	os.rm(dep)!
	for lens in lenses[..2] {
		client.expect_fault('codeLens/resolve', json2.encode(lens), -32603)!
	}
	os.write_file(caller, saved)!
	os.write_file(dep, dependency)!
	hidden := client.call('codeLens/resolve', json2.encode(lenses[2]))!
	assert 'command' !in hidden as map[string]json2.Any
	found := client.lens_locations(lenses[1], '3 implementations', uri)!
	local := Range{Position{3, 7}, Position{3, 12}}
	common := Range{Position{4, 11}, Position{4, 17}}
	int_uri := base + '/int/main.v'
	string_uri := base + '/string/main.v'
	expected := [
		Location{int_uri, local},
		Location{uri, common},
		Location{string_uri, local},
	]
	assert found == expected
	methods := client.lens_locations(lenses[3], '3 implementations', uri)!
	local_method := Range{Position{4, 13}, Position{4, 17}}
	assert methods[0] == Location{int_uri, local_method}
	assert methods[2] == Location{string_uri, local_method}
	calls := client.lens_locations(lenses[0], '2 references', uri)!
	call := Range{Position{2, 19}, Position{2, 22}}
	assert calls == [Location{int_uri, call}, Location{string_uri, call}]
	point := '{"textDocument":{"uri":"${uri}"},' +
		'"position":{"line":2,"character":7}}'
	method := 'prepareCallHierarchy'
	roots := client.document[[]HierarchyItem](method, point)!
	assert roots.len == 1
	item := '{"item":${json2.encode(roots[0])}}'
	reply := client.call('callHierarchy/incomingCalls', item)!
	incoming := json2.decode[[]lsp.IncomingCall](reply.json_str())!
	assert incoming.map(it.from.uri).sorted() == [int_uri, string_uri]
	assert incoming.all(it.from_ranges == [call])
	os.write_file(caller, saved.replace('shared.use()', ''))!
	event := '{"changes":[{"uri":"${int_uri}","type":2}]}'
	client.send('{"jsonrpc":"2.0","method":"workspace/didChangeWatchedFiles",' +
		'"params":' + event + '}')
	note := client.response()!
	assert note['method']!.str() == 'workspace/codeLens/refresh'
	id := note['id']!.json_str()
	client.send('{"jsonrpc":"2.0","id":${id},"result":null}')
	assert client.lens_locations(lenses[0], '1 reference', uri)! == calls[1..]
	doc.change([Edit{ text: '\n' + spec }], mut client)!
	client.expect_fault('codeLens/resolve', json2.encode(lenses[0]), -32801)!
	client.shutdown()!
}

fn test_stdio_runnable_plans_are_bound_to_the_saved_declaration() {
	root := TempDir.create('lens #')!
	defer { root.remove() }
	path := os.join_path_single(root, 'worker_test.v')
	content := 'module main\nfn /* 😀 */ test_worker() ! {}\n'
	os.write_file(path, content)!
	link := root + '/open_test.v'
	os.symlink(path, link)!
	uri := TempDir.file_uri(link)!
	mut doc := RepositoryDocument{ uri: uri, content: content }
	mut client := Client.start()
	defer { client.child.close() }
	commands := '"runnableCommand":"editor.run","debugCommand":"editor.debug"'
	options := '"initializationOptions":{${commands}}'
	initialized := client.call('initialize', '{"capabilities":{},${options}}')!
	providers := json2.decode[InitializeResult](initialized.json_str())!
	assert !providers.capabilities.code_lens?.resolve_provider
	resolver := lsp.resolve_runnable
	assert providers.capabilities.execute_command?.commands == [resolver]
	client.send('{"jsonrpc":"2.0","method":"initialized","params":{}}')
	doc.open(mut client)
	params := json2.encode(lsp.DocumentParams{lsp.DocumentIdentifier{doc.uri}})
	lenses := client.document[[]RunnableLens]('codeLens', params)!
	assert lenses.len == 2
	assert lenses[1].command.command == 'editor.debug'
	assert lenses[1].command.arguments == lenses[0].command.arguments
	lens := lenses[0]
	assert lens.range == Range{Position{1, 12}, Position{1, 23}}
	assert lens.command.command == 'editor.run'
	ready := json2.encode(lens)
	resolved_lens := client.call('codeLens/resolve', ready)!
	assert resolved_lens == json2.decode[json2.Any](ready)!
	args := lsp.ExecuteRunnableParams{resolver, lens.command.arguments}
	request := json2.encode(args)
	method := 'workspace/executeCommand'
	resolved := client.call(method, request)!
	plan := json2.decode[lsp.RunPlan](resolved.json_str())!
	assert plan.document.uri == doc.uri
	assert plan.document.version? == 1
	assert plan.cwd == root
	assert plan.args == ['-run-only', 'test_worker', path]
	alias := root + '/regular.v'
	os.symlink(path, alias)!
	assert client.document[[]RunnableLens]('codeLens', params)!.len == 0
	os.rm(alias)!
	other := root + '/other_test.v'
	os.write_file(other, content)!
	os.rm(link)!
	os.symlink(other, link)!
	assert client.document[[]RunnableLens]('codeLens', params)!.len == 0
	client.expect_fault(method, request, -32801)!
	os.rm(link)!
	os.symlink(path, link)!
	doc.change([Edit{ text: content + '\n' }], mut client)!
	updated := client.document[[]RunnableLens]('codeLens', params)!
	for command in [lens.command, updated[0].command] {
		pending := lsp.ExecuteRunnableParams{resolver, command.arguments}
		client.expect_fault(method, json2.encode(pending), -32801)!
	}
	client.shutdown()!
}

fn test_stdio_import_paths_respect_module_headers_and_build_contexts() {
	root := TempDir.create('paths')!
	defer { root.remove() }
	files := FixtureFiles({
		'v.mod':                  'Module {}'
		'group/caller/v.mod':     'Module {}'
		'group/caller/item.v':    'module caller'
		'group/kits/local/lib.v': 'module local'
		'kits/back/lib.v':        'module back\nimport group.caller'
		'kits/wrong/lib.v':       'module wrong'
		'kits/wrong/main.v':      'module main'
	})
	files.write(root)!
	mut client := Client.start()
	defer { client.child.close() }
	base := root.uri()
	client.initialize_repository(base)!
	mut changed := RepositoryDocument{
		uri:     base + '/kits/wrong/main.v'
		content: 'module main'
	}
	changed.open(mut client)
	source := 'module caller\nimport kits.'
	point := Position{1, 'import kits.'.len}
	caller := base + '/group/caller'
	mut doc := RepositoryDocument{ uri: caller + '/item.v', content: source }
	doc.open(mut client)
	test_doc := RepositoryDocument{ ...doc, uri: caller + '/item_test.v' }
	test_doc.open(mut client)
	for uri in [doc.uri, test_doc.uri, doc.uri] {
		list := client.complete(uri, point)!
		names := if uri == doc.uri { ['local'] } else { ['back', 'local'] }
		assert list.items.map(it.label) == names
		assert list.items.all(it.kind == ?int(9) && it.data == none)
	}
	changed.change([Edit{ text: 'module wrong' }], mut client)!
	list := client.complete(doc.uri, point)!
	assert list.items.map(it.label) == ['local', 'wrong']
	edit := list.items[1].text_edit
	doc.change([Edit{edit.range, edit.new_text}], mut client)!
	assert doc.content == 'module caller\nimport kits.wrong'
	alternate := 'import group.kits.l'
	doc.change([Edit{ text: alternate }], mut client)!
	other := client.complete(doc.uri, Position{0, alternate.len})!
	assert other.items.map(it.label) == ['local']
	client.shutdown()!
}

fn test_stdio_auto_import_resolves_visible_modules_at_one_version() {
	root := TempDir.create('import')!
	defer { root.remove() }
	os.write_file(root + '/.v.mod.stop', '')!
	os.write_file(root + '/v.mod', "Module { name: 'imports' }")!
	library := [
		'module helpers',
		'pub fn editor_sum(left int, right int) int {',
		'return left + right',
		'}',
	].join('\n')
	for name in ['first', 'second'] {
		dir := os.join_path(root, name, 'helpers')
		os.mkdir_all(dir)!
		os.write_file(dir + '/lib.v', library)!
	}
	source := 'module main\r\n\r\nfn main(){ /* 😀 */ editor_sum }\r\n'
	os.write_file(root + '/main.v', source)!
	mut client := Client.start()
	defer { client.child.close() }
	base := root.uri()
	features := '"snippetSupport":true,"labelDetailsSupport":true'
	properties := json2.encode(['additionalTextEdits', 'detail'])
	resolve := '"resolveSupport":{"properties":${properties}}'
	item := '"completionItem":{${features},${resolve}}'
	kinds := '{"codeActionKind":{"valueSet":["quickfix"]}}'
	actions := '"codeAction":{"codeActionLiteralSupport":${kinds}}'
	caps := '{"textDocument":{"completion":{${item}},${actions}}}'
	folders := json2.encode([WorkspaceFolder{base, 'imports'}])
	params := '{"capabilities":${caps},"workspaceFolders":${folders}}'
	client.initialize(params)!
	uri := base + '/main.v'
	mut doc := RepositoryDocument{ uri: uri, content: source }
	doc.open(mut client)
	snapshot := Snapshot.new(source)!
	start := source.index('editor_sum')?
	span := snapshot.range(start, start + 'editor_sum'.len, .utf16)!
	text_doc := '{"textDocument":{"uri":"${doc.uri}"}'
	request := text_doc + ',"range":${json2.encode(span)},' +
		'"context":{"diagnostics":[],"only":["quickfix"]}}'
	fixes := client.document[[]CodeAction]('codeAction', request)!
	assert fixes.len == 2
	fix := fixes[0].edit?.changes?[doc.uri][0]
	assert fix.new_text == '\r\nimport first.helpers { editor_sum }'
	report := client.complete(doc.uri, span.end)!
	options := report.items.filter(it.label == 'editor_sum')
	assert options.len == 2
	first, second := options[0], options[1]
	assert first.label_details?.description == 'first.helpers'
	assert second.label_details?.description == 'second.helpers'
	assert first.extra_edits == none
	assert first.text_edit.range == span
	snippet := r'editor_sum(${1:left}, ${2:right})$0'
	assert first.text_edit.new_text == snippet
	resolve_item := 'completionItem/resolve'
	reply := client.call(resolve_item, json2.encode(first))!
	resolved := json2.decode[lsp.CompletionItem](reply.json_str())!
	assert resolved.text_edit == first.text_edit
	assert resolved.detail?.contains('editor_sum(left int, right int)')
	extra := resolved.extra_edits?
	assert extra.len == 1
	added := extra[0]
	assert added.new_text == '\r\nimport first.helpers { editor_sum }'
	replace := Edit{span, 'editor_sum(1, 2)'}
	edits := [replace, Edit{added.range, added.new_text}]
	doc.change(edits, mut client)!
	client.expect_fault(resolve_item, json2.encode(second), -32801)!
	guarded := '$if windows { import first.helpers as win }'
	call := 'fn main(){ helpers.editor_sum'
	updated := ['module main', guarded, call + '(1, 2) }'].join('\n')
	doc.change([Edit{ text: updated }], mut client)!
	reported := client.complete(doc.uri, Position{2, call.len})!
	matches := reported.items.filter(it.label == 'editor_sum')
	assert matches.len == 1
	origin := matches[0].label_details?
	assert origin.description == 'second.helpers'
	client.shutdown()!
}

fn test_stdio_organize_imports_preserves_effects_and_attached_comments() {
	root := TempDir.create('organize')!
	defer { root.remove() }
	os.write_file(root + '/v.mod', "Module { name: 'imports' }")!
	widgets := [
		'pub struct Widget {}',
		'pub struct Spare {}',
		'pub struct Token {}',
		'pub struct Box { pub: token Token }',
	]
	files := {
		'widgets': widgets.join('\n')
		'config':  'fn init() {}'
		'startup': 'fn init() {}'
		'dead':    'pub fn work() {}'
	}
	for name, content in files {
		dir := os.join_path(root, name)
		os.mkdir_all(dir)!
		source := 'module ${name}\n' + content
		os.write_file(dir + '/lib.v', source)!
	}
	os.write_file(root + '/sibling.v', 'module main\nfn work(){}')!
	header := [
		'module main',
		'import widgets { Spare, Token, Widget }',
		'import startup as _',
		'import config',
		'import widgets',
		'import dead { work }',
		'// Explicit hook',
		'import dead as _',
	]
	body := 'fn main(){ work(); _ = Widget{} }\n' +
		'fn inspect(b widgets.Box){ _ = b.token }'
	source := header.join('\n') + '\n' + body
	os.write_file(root + '/main.v', source)!
	mut client := Client.start()
	defer { client.child.close() }
	client.actions(['source.organizeImports'], true)!
	uri := root.uri() + '/main.v'
	mut doc := RepositoryDocument{ uri: uri, content: source }
	doc.open(mut client)
	point := json2.encode(Range{Position{}, Position{}})
	text_doc := json2.encode(lsp.DocumentIdentifier{doc.uri})
	only := json2.encode([lsp.organize_imports])
	context := '{"diagnostics":[],"only":${only}}'
	request := '{"textDocument":${text_doc},"range":${point},' +
		'"context":${context}}'
	actions := client.document[[]CodeAction]('codeAction', request)!
	assert actions.len == 1
	offered := actions[0]
	assert offered.kind == lsp.organize_imports && offered.edit == none
	resolve := 'codeAction/resolve'
	anchor := json2.encode(offered)
	reply := client.call(resolve, anchor)!
	resolved := json2.decode[CodeAction](reply.json_str())!
	change := resolved.edit?.documents[0]
	assert change.text_document == lsp.DocumentVersion{doc.uri, 1}
	assert change.edits.len == 1
	edit := change.edits[0]
	doc.change([Edit{edit.range, edit.new_text}], mut client)!
	expected := 'module main\nimport widgets { Token, Widget }\n' +
		'import startup as _\nimport config\n' +
		'// Explicit hook\nimport dead as _\n' + body
	assert doc.content == expected
	again := client.document[[]CodeAction]('codeAction', request)!
	assert again.len == 0
	client.expect_fault(resolve, anchor, -32801)!
	client.shutdown()!
}

const will_rename = 'workspace/willRenameFiles'

type FileMoves = string

fn (root FileMoves) params(paths map[string]string) string {
	mut files := []lsp.FileRename{}
	for old, new in paths {
		files << lsp.FileRename{root + '/' + old, root + '/' + new}
	}
	return json2.encode(lsp.RenameFilesParams{files})
}

fn test_stdio_file_rename_preserves_import_bindings_before_a_batch_move() {
	root := TempDir.create('move #')!
	defer { root.remove() }
	files := FixtureFiles({
		'v.mod':              'Module {}'
		'main.v':             'module main'
		'lib/old/api.v':      'module old\npub struct Item {}'
		'lib/old/api_test.v': 'module old\nfn test_item() {}'
		'lib/older/api.v':    'module older'
		'second/use.v':       'module second\nimport lib.old as kit'
		'other/v.mod':        'Module {}'
		'other/lib/old/a.v':  'module old'
		'other/use.v':        'module other\nimport lib.old'
	})
	files.write(root)!
	base := root.uri()
	moves := FileMoves(base)
	mut client := Client.start()
	defer { client.child.close() }
	ops := '"fileOperations":{"willRename":true}'
	edit := '"workspaceEdit":{"documentChanges":true}'
	caps := '{"workspace":{${ops},${edit}}}'
	client.initialize('{"capabilities":${caps},"rootUri":"${base}"}')!
	prefix := '/* 😀 */ import lib /*keep*/ .'
	source := ['module main', prefix + 'old { Item }', 'import lib.older']
	uri := base + '/main.v'
	mut doc := RepositoryDocument{ uri: uri, content: source.join('\n') }
	doc.open(mut client)
	batch := moves.params({
		'lib':     'kit'
		'lib/old': 'kit/fresh'
	})
	reply := client.call(will_rename, batch)!
	report := json2.decode[WorkspaceEdit](reply.json_str())!
	assert report.changes == none
	assert report.documents.len == 4
	imported := prefix.replace('lib', 'kit') + 'fresh as old { Item }'
	app := ['module main', imported, 'import kit.older'].join('\n')
	expected := {
		'main.v':             app
		'second/use.v':       'module second\nimport kit.fresh as kit'
		'lib/old/api.v':      'module fresh\npub struct Item {}'
		'lib/old/api_test.v': 'module fresh\nfn test_item() {}'
	}
	for item in report.documents {
		name := item.text_document.uri.all_after(base + '/')
		updated := expected[name]!
		opened := name == 'main.v'
		version := if opened { ?i32(doc.version) } else { none }
		assert item.text_document.version == version
		content := if opened { doc.content } else { files[name] }
		snapshot := Snapshot.new(content)!
		edits := item.edits.reverse().map(Edit{it.range, it.new_text})
		mut buffer := EditBuffer(snapshot).apply(edits, .utf16)!
		body := buffer.snapshot().content
		assert body == updated
		os.write_file(os.join_path_single(root, name), body)!
	}
	assert !os.exists(root + '/kit')
	os.mv(root + '/lib', root + '/kit')!
	os.mv(root + '/kit/old', root + '/kit/fresh')!
	client.shutdown()!
	mut reopened := Client.start()
	defer { reopened.child.close() }
	reopened.initialize_repository(base)!
	params := '{"textDocument":{"uri":"${doc.uri}"}}'
	method := 'documentLink'
	links := reopened.document[[]DocumentLink[Range]](method, params)!
	targets := [base + '/kit/fresh/api.v', base + '/kit/older/api.v']
	assert links.len == targets.len
	for i, link in links {
		params_link := json2.encode(link)
		resolved := reopened.call('documentLink/resolve', params_link)!
		result := json2.decode[DocumentLink[Range]](resolved.json_str())!
		assert result.target? == targets[i]
	}
	reopened.shutdown()!
}

fn test_stdio_create_and_delete_refresh_directory_contents() {
	root := TempDir.create('entries #')!
	defer { root.remove() }
	app := FixtureFiles({
		'v.mod':  'Module {}'
		'main.v': 'module main\nimport pkg'
	})
	app.write(root)!
	base := root.uri()
	mut client := Client.start()
	defer { client.child.close() }
	ops := '"fileOperations":{"didCreate":true,"didDelete":true}'
	caps := '{"workspace":{${ops}},"textDocument":{"diagnostic":{}}}'
	client.initialize('{"rootUri":"${base}","capabilities":${caps}}')!
	main_doc := RepositoryDocument{base + '/main.v', app['main.v'], 1}
	main_doc.open(mut client)
	assert client.symbols('EntryOnDisk')!.len == 0

	pkg := FixtureFiles({
		'pkg/item.v': 'module pkg\npub struct EntryOnDisk {}'
		'pkg/open.v': 'module pkg\npub struct EntryBeforeOpen {}'
	})
	pkg.write(root)!
	folder := lsp.DocumentIdentifier{base + '/pkg'}
	batch := lsp.EntryFilesParams{[folder]}
	client.notify('workspace/didCreateFiles', batch)
	item := base + '/pkg/item.v'
	assert client.symbols('EntryOnDisk')!.map(it.location.uri) == [item]
	outline := '{"textDocument":{"uri":"${item}"}}'
	name := 'documentSymbol'
	loaded := client.document[[]SymbolInformation](name, outline)!
	assert loaded.map(it.name) == ['EntryOnDisk']

	uri := base + '/pkg/open.v'
	content := 'module pkg\nstruct UnsavedEntry {}'
	overlay := RepositoryDocument{uri, content, 7}
	overlay.open(mut client)
	editor := '{"textDocument":{"uri":"${uri}"}}'
	opened := client.document[[]SymbolInformation](name, editor)!
	assert opened.map(it.name) == ['UnsavedEntry']
	os.rmdir_all(root + '/pkg')!
	client.notify('workspace/didDeleteFiles', batch)
	client.expect_fault('textDocument/' + name, outline, -32602)!
	active := client.document[[]SymbolInformation](name, editor)!
	assert active == opened
	client.close_document(uri)
	assert client.symbols('EntryOnDisk')!.len == 0

	restored := FixtureFiles({
		'pkg/item.v': 'module pkg\npub struct Recreated {}'
	})
	restored.write(root)!
	file := lsp.DocumentIdentifier{item}
	files := lsp.EntryFilesParams{[file, file]}
	client.notify('workspace/didCreateFiles', files)
	assert client.symbols('Recreated')!.map(it.location.uri) == [item]
	assert client.symbols('EntryOnDisk')!.len == 0
	client.shutdown()!
}

fn test_stdio_completed_renames_refresh_disk_and_preserve_open_documents() {
	root := TempDir.create('did move #')!
	defer { root.remove() }
	files := FixtureFiles({
		'v.mod':        'Module {}'
		'main.v':       'module main\nimport old\nimport kit\nimport older'
		'old/item.v':   'module kit\npub struct Item {}'
		'older/kept.v': 'module older\npub struct Kept {}'
		'draft.tmp':    'module main\nstruct Incoming {}'
		'src.v':        'module main\nstruct Source {}'
		'dest.v':       'module main\nstruct Destination {}'
	})
	files.write(root)!
	base := root.uri()
	mut client := Client.start()
	defer { client.child.close() }
	workspace := '{"fileOperations":{"didRename":true}}'
	caps := '{"workspace":${workspace}}'
	client.initialize('{"capabilities":${caps},"rootUri":"${base}"}')!
	old := base + '/old/item.v'
	new := base + '/kit/item.v'
	src := base + '/src.v'
	dest := base + '/dest.v'
	assert client.symbols('Item')!.map(it.location.uri) == [old]
	assert client.symbols('Destination')!.map(it.location.uri) == [dest]
	outline := fn (uri string) string {
		return '{"textDocument":{"uri":"${uri}"}}'
	}
	name := 'documentSymbol'
	alias := old.replace_once('file://', 'FiLe://LOCALHOST')
	before := client.document[[]SymbolInformation](name, outline(alias))!
	assert before.map(it.name) == ['Item']
	source := RepositoryDocument{src, 'struct UnsavedSource {}', 5}
	target := RepositoryDocument{dest, 'struct UnsavedTarget {}', 7}
	source.open(mut client)
	target.open(mut client)
	opened := client.symbols('Unsaved')!
	assert opened.map(it.location.uri).sorted() == [dest, src]
	os.mv(root + '/old', root + '/kit')!
	os.mv(root + '/src.v', root + '/dest.v')!
	os.mv(root + '/draft.tmp', root + '/added.v')!
	incoming := lsp.FileRename{base + '/draft.tmp', base + '/added.v'}
	folder := lsp.FileRename{base + '/old', base + '/kit'}
	overwrite := lsp.FileRename{src, dest}
	moves := lsp.RenameFilesParams{[folder, overwrite, incoming]}
	client.notify('workspace/didRenameFiles', moves)
	assert client.symbols('Item')!.map(it.location.uri) == [new]
	assert client.symbols('Kept')!.len == 1
	added := client.symbols('Incoming')!
	assert added.map(it.location.uri) == [incoming.new_uri]
	client.expect_fault('textDocument/' + name, outline(old), -32602)!
	client.expect_fault('textDocument/' + name, outline(alias), -32602)!
	for doc in [source, target] {
		rows := client.document[[]SymbolInformation](name, outline(doc.uri))!
		assert doc.content == 'struct ${rows[0].name} {}'
	}
	client.close_document(src)
	client.expect_fault('textDocument/' + name, outline(src), -32602)!
	client.close_document(dest)
	after := client.document[[]SymbolInformation](name, outline(dest))!
	assert after.map(it.name) == ['Source']
	assert client.symbols('Destination')!.len == 0
	client.shutdown()!
}

fn test_stdio_file_move_preserves_relative_imports_in_a_split_module() {
	root := TempDir.create('split')!
	defer { root.remove() }
	files := FixtureFiles({
		'v.mod':           'Module {}'
		'one/a.v':         'module one\nimport dep'
		'one/b.v':         'module one'
		'one/dep/a.v':     'module dep'
		'two/c.v':         'module two'
		'two/dep/other.v': 'module dep'
		'main.v':          'module main\nimport one'
	})
	files.write(root)!
	base := root.uri()
	moves := FileMoves(base)
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_repository(base)!
	batch := moves.params({
		'one/a.v': 'two/a.v'
	})
	reply := client.call(will_rename, batch)!
	report := json2.decode[WorkspaceEdit](reply.json_str())!
	uri := base + '/one/a.v'
	assert report.changes?.keys() == [uri]
	assert report.changes?[uri].map(it.new_text) == ['two', 'one.dep']
	merge := {
		'one/dep/a.v': 'one/merged.v'
	}
	client.expect_fault(will_rename, moves.params(merge), -32803)!
	transfer := {
		'two/c.v': 'new/place/c.v'
	}
	preview := client.call(will_rename, moves.params(transfer))!
	moved := json2.decode[WorkspaceEdit](preview.json_str())!
	assert moved.changes?[base + '/two/c.v'][0].new_text == 'place'
	assert !os.exists(root + '/new')
	noop := moves.params({
		'one/a.v': 'one/new.v'
	})
	assert client.call(will_rename, noop)! is json2.Null
	assert client.call(will_rename, '{"files":[]}')! is json2.Null
	for invalid in ['{}', '{"files":[{}]}', '{"files":false}'] {
		client.expect_fault(will_rename, invalid, -32602)!
	}
	client.shutdown()!
}

fn test_stdio_file_move_rejects_conflicting_build_contexts() {
	root := TempDir.create('rename-roots')!
	defer { root.remove() }
	files := FixtureFiles({
		'one/v.mod':     'Module {}'
		'two/v.mod':     'Module {}'
		'one/app.v':     'module main\nimport shared'
		'two/app.v':     'module main\nimport shared'
		'one/dep/a.v':   'module dep'
		'two/dep/b.v':   'module dep'
		'shared/main.v': 'module shared\nimport dep'
	})
	files.write(root)!
	base := root.uri()
	mut client := Client.start()
	defer { client.child.close() }
	client.initialize_repository(base)!
	move := {
		'one/dep': 'one/fresh'
	}
	client.expect_fault(will_rename, FileMoves(base).params(move), -32803)!
	client.shutdown()!
}

fn test_stdio_manifest_save_switches_workspace_members_without_a_watcher() {
	root := TempDir.create('save')!
	defer { root.remove() }
	before := "Module { workspaces: ['one'] }"
	after := "Module { workspaces: ['two'] }"
	files := FixtureFiles({
		'v.mod':      before
		'one/v.mod':  'Module {}'
		'one/item.v': 'module one\nstruct FirstMember {}'
		'two/v.mod':  'Module {}'
		'two/item.v': 'module two\nstruct SecondMember {}'
	})
	files.write(root)!
	base := root.uri()
	mut client := Client.start()
	defer { client.child.close() }
	options := '{"textDocument":{"synchronization":{"didSave":true}}}'
	params := '{"rootUri":"${base}","capabilities":${options}}'
	caps := client.initialize(params)!
	sync := caps['textDocumentSync']! as map[string]json2.Any
	assert sync['save']! as bool
	mut doc := RepositoryDocument{base + '/v.mod', after, 1}
	doc.open(mut client)
	assert client.symbols('Member')!.map(it.name) == ['FirstMember']
	os.write_file(root + '/v.mod', after)!
	doc.change([Edit{ text: before }], mut client)!
	saved := lsp.DocumentParams{lsp.DocumentIdentifier{doc.uri}}
	client.notify('textDocument/didSave', saved)
	assert client.symbols('Member')!.map(it.name) == ['SecondMember']
	client.shutdown()!
}
