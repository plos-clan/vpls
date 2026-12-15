module main

import os
import net.urllib
import json2
import modules.lsp { PrepareRenameResult, WorkspaceEdit }
import modules.project { Module }
import modules.rpc { Id, Payload, RemoteError, Request, Response }
import modules.testkit.protocol
import modules.text { EditBuffer, Edit, Encoding }
import modules.vfs { FileId }

fn rename_client(encoding string) !&protocol.Client {
	capabilities := '{"general":{"positionEncodings":["${encoding}"]},' +
		'"workspace":{"workspaceEdit":{"documentChanges":true}}}'
	return protocol.Client.initialize(capabilities)
}

fn rename_at(mut client protocol.Client, method string,
	point string, name string) !Response {
	params := '{"textDocument":{"uri":"untitled:rename"},' +
		'"position":${point},"newName":${json2.encode(name)}}'
	return client.request(method, params)
}

fn test_rename_negotiates_versioned_edits_and_all_position_encodings() {
	encodings := {
		'utf-8':  Encoding.utf8
		'utf-16': .utf16
		'utf-32': .utf32
	}
	for label, encoding in encodings {
		check_rename_encoding(label, encoding)!
	}
}

fn check_rename_encoding(label string, encoding Encoding) ! {
	mut client := rename_client(label)!
	content := 'fn f(value int) { /* 中😀 */ println(value) }'
	id := client.store.open('untitled:rename', 7, content)!
	view := client.store.view(id)!
	offset := content.last_index('value') or { panic('missing use') }
	position := view.text.position(offset, encoding)!
	point := json2.encode(position)
	prepared := rename_at(mut client, 'textDocument/prepareRename', point,
		'')!
	target := (prepared.outcome as Payload).decode[PrepareRenameResult]()!
	assert target.placeholder == 'value'
	assert target.range.start == position
	response := rename_at(mut client, 'textDocument/rename', point, 'item')!
	report := (response.outcome as Payload).decode[WorkspaceEdit]()!
	assert report.documents.len == 1
	change := report.documents[0]
	assert change.text_document.uri == view.uri
	assert change.text_document.version == ?i32(7)
	assert change.edits.len == 2
	mut edited := view.text
	for slot := change.edits.len - 1; slot >= 0; slot-- {
		edit := change.edits[slot]
		replacement := Edit{edit.range, edit.new_text}
		mut buffer := EditBuffer(edited).apply([replacement], encoding)!
		edited = buffer.snapshot()
	}
	assert edited.content == content.replace('value', 'item')
	assert client.store.view(id)!.text.content == content
}

fn test_rename_separates_array_comparators_from_ordinary_arguments() {
	lines := [
		'struct Box {}',
		'fn (box Box) sorted(ok bool) bool { return ok }',
		'fn run(a int, b int) {',
		' Box{}.sorted(a < b)',
		' [1, 2].sorted(a < b)',
		'}',
	]
	mut client := rename_client('utf-8')!
	client.open('untitled:rename', 1, lines.join('\n'))!
	point := '{"line":2,"character":7}'
	reply := rename_at(mut client, 'textDocument/rename', point, 'limit')!
	changes := (reply.outcome as Payload).decode[WorkspaceEdit]()!
	edits := changes.documents[0].edits
	assert edits.map(it.range.start.line) == [2, 3]
	assert edits.map(it.range.start.character) == [7, 14]
	assert edits.all(it.new_text == 'limit')
}

fn test_rename_revalidates_edits_close_reopen_and_lost_synchronization() {
	mut client := rename_client('utf-16')!
	content := 'fn f(value int) { println(value) }'
	id := client.store.open('untitled:rename', 1, content)!
	point := '{"line":0,"character":5}'
	prepared := rename_at(mut client, 'textDocument/prepareRename', point,
		'')!
	assert prepared.outcome is Payload
	changed := 'fn f(value int, other int) { println(value) }'
	params := '{"textDocument":{"uri":"untitled:rename","version":2},' +
		'"contentChanges":[{"text":${json2.encode(changed)}}]}'
	client.notify('textDocument/didChange', params)!
	conflict := rename_at(mut client, 'textDocument/rename', point, 'other')!
	assert (conflict.outcome as RemoteError).code == -32803
	accepted := rename_at(mut client, 'textDocument/rename', point, 'item')!
	report := (accepted.outcome as Payload).decode[WorkspaceEdit]()!
	assert report.documents[0].text_document.version == ?i32(2)
	broken := '{"textDocument":{"uri":"untitled:rename","version":3},' +
		'"contentChanges":[{"range":{},"text":"x"}]}'
	client.notify('textDocument/didChange', broken)!
	lost := rename_at(mut client, 'textDocument/rename', point, 'item')!
	assert (lost.outcome as RemoteError).code == -32801
	client.notify('textDocument/didClose',
		'{"textDocument":{"uri":"untitled:rename"}}')!
	closed := rename_at(mut client, 'textDocument/rename', point, 'item')!
	assert (closed.outcome as RemoteError).code == -32602
	current_id := client.store.open('untitled:rename', 8, content)!
	assert current_id != id
	reopened := rename_at(mut client, 'textDocument/rename', point, 'item')!
	latest := (reopened.outcome as Payload).decode[WorkspaceEdit]()!
	assert latest.documents[0].text_document.version == ?i32(8)
	assert client.store.view(current_id)!.text.content == content
	assert report.documents[0].text_document.version == ?i32(2)
}

fn test_rename_validates_capabilities_parameters_and_lifecycle() {
	mut basic := protocol.Client.initialize('{}')!
	basic.store.open('untitled:rename', 1, 'fn f(x int) { x }')!
	point := '{"line":0,"character":5}'
	simple := rename_at(mut basic, 'textDocument/rename', point,
		'value')!
	edits := (simple.outcome as Payload).decode[WorkspaceEdit]()!
	assert edits.changes?['untitled:rename'].len == 2
	mut client := rename_client('utf-16')!
	client.store.open('untitled:rename', 1, 'fn f(x int) { x }')!
	invalid := ['{}', '[]', '{"newName":"value"}']
	for params in invalid {
		result := client.request('textDocument/rename', params)!
		assert (result.outcome as RemoteError).code == -32602
	}
	for name in ['_', 'a b', '@FN', 'type', ''] {
		result := rename_at(mut client, 'textDocument/rename', point, name)!
		assert (result.outcome as RemoteError).code == -32602
	}
	client.session.handle(Request{Id(i32(2)), 'shutdown', none})
	late := rename_at(mut client, 'textDocument/rename', point, 'value')!
	assert (late.outcome as RemoteError).code == -32600
}

fn test_local_rename_isolates_dependencies_and_accepts_closed_disk_sources() {
	mut client := rename_client('utf-16')!
	library := client.store.open('untitled:lib', 1, 'pub struct Row {}')!
	content := 'import lib\nfn f(value lib.Row) { use(value) }'
	app := client.store.open('untitled:rename', 1, content)!
	modules := [
		Module[FileId]{'lib', [library]},
		Module[FileId]{'app', [app]},
	]
	client.modules(modules)
	point := '{"line":1,"character":5}'
	first := rename_at(mut client, 'textDocument/rename', point, 'item')!
	expected := (first.outcome as Payload).decode[WorkspaceEdit]()!
	broken := '{"textDocument":{"uri":"untitled:lib","version":2},' +
		'"contentChanges":[{"range":{},"text":"x"}]}'
	client.notify('textDocument/didChange', broken)!
	local := rename_at(mut client, 'textDocument/rename', point, 'item')!
	assert (local.outcome as Payload).decode[WorkspaceEdit]()! == expected
	application := Module[FileId]{'app', [app]}
	client.modules([application])
	client.store.set_disk('untitled:rename', content)!
	client.notify('textDocument/didClose',
		'{"textDocument":{"uri":"untitled:rename"}}')!
	closed := rename_at(mut client, 'textDocument/rename', point, 'item')!
	assert closed.outcome is Payload
}

fn test_rename_uses_current_open_version_when_disk_and_overlay_share_text() {
	mut client := rename_client('utf-16')!
	uri := 'untitled:rename'
	content := 'fn f(value int) { println(value) }'
	id := client.store.set_disk(uri, content)!
	point := '{"line":0,"character":5}'
	closed := rename_at(mut client, 'textDocument/prepareRename', point, '')!
	assert closed.outcome is Payload
	for version in [7, 11] {
		client.store.open(uri, version, content)!
		assert voidptr(client.store.view(id)!.text) ==
			voidptr(client.store.disk(id)?)
		response := rename_at(mut client, 'textDocument/rename', point, 'item')!
		report := (response.outcome as Payload).decode[WorkspaceEdit]()!
		edited := report.documents[0].text_document
		assert edited.version == ?i32(version)
		client.store.close(uri)!
		disk := rename_at(mut client, 'textDocument/rename', point, 'item')!
		report_disk := (disk.outcome as Payload).decode[WorkspaceEdit]()!
		saved := report_disk.documents[0].text_document
		assert saved.version == none
	}
}

fn test_rename_checks_the_workspace_edit_against_resolved_references() {
	mut client := rename_client('utf-16')!
	library := 'pub fn greet() {}\npub fn taken() {}'
	lib := client.store.set_disk('untitled:lib', library)!
	content := 'import lib { greet }\nfn f(other int) { greet()\nlib.greet() }'
	app := client.store.open('untitled:rename', 7, content)!
	client.modules([Module[FileId]{'lib', [lib]}, Module[FileId]{'app', [app]}])
	point := '{"line":0,"character":13}'
	reply := rename_at(mut client, 'textDocument/rename', point, 'welcome')!
	edit := (reply.outcome as Payload).decode[WorkspaceEdit]()!
	assert edit.documents.len == 2
	for change in edit.documents {
		doc := change.text_document
		assert change.edits.all(it.new_text == 'welcome')
		if doc.uri == 'untitled:lib' {
			assert doc.version == none
			assert change.edits.len == 1
			continue
		}
		assert doc.version? == 7
		assert change.edits.map(it.range.start.line) == [0, 1, 2]
	}
	for collision in ['other', 'taken'] {
		result := rename_at(mut client, 'textDocument/rename', point, collision)!
		assert (result.outcome as RemoteError).code == -32803
	}
	assert client.store.view(lib)!.text.content == library
}

fn test_method_rename_refuses_partial_changes_to_an_interface_contract() {
	mut client := rename_client('utf-16')!
	api := 'pub interface Printer { print() }'
	lib := client.store.set_disk('untitled:api', api)!
	body := 'import api\nstruct Paper {}\nfn (p Paper) print() {}\n' +
		'fn f(p api.Printer) { p.print() }'
	app := client.store.open('untitled:rename', 1, body)!
	client.modules([Module[FileId]{'api', [lib]}, Module[FileId]{'app', [app]}])
	point := '{"line":2,"character":13}'
	reply := rename_at(mut client, 'textDocument/rename', point, 'show')!
	assert (reply.outcome as RemoteError).message.contains('contract')
}

fn test_rename_detects_interface_members_promoted_from_embedded_types() {
	mut client := rename_client('utf-16')!
	source := [
		'interface Printer { print()\n ready() }',
		'struct Paper {}',
		'fn (p Paper) print() {}',
		'struct Page { Paper }',
		'fn (p Page) ready() {}',
		'fn use(p Printer) { p.print() }',
	].join('\n')
	client.store.open('untitled:rename', 1, source)!
	point := '{"line":3,"character":13}'
	reply := rename_at(mut client, 'textDocument/rename', point, 'show')!
	assert (reply.outcome as RemoteError).message.contains('contract')
}

fn test_selective_import_rename_cannot_make_an_existing_call_ambiguous() {
	mut client := rename_client('utf-16')!
	lib := client.store.set_disk('untitled:lib', 'pub fn render() {}')!
	body := 'import lib { render }\nfn show() {}\nfn main() { lib.render()\nshow() }'
	app := client.store.open('untitled:rename', 1, body)!
	client.modules([Module[FileId]{'lib', [lib]}, Module[FileId]{'app', [app]}])
	point := '{"line":0,"character":13}'
	reply := rename_at(mut client, 'textDocument/rename', point, 'show')!
	assert (reply.outcome as RemoteError).code == -32803
}

fn test_cross_file_rename_refreshes_closed_targets_before_retry() {
	root := os.join_path(os.temp_dir(), 'vpls-rename-${os.getpid()}')
	os.mkdir_all(root)!
	defer { os.rmdir_all(root) or { panic(err) } }
	os.write_file(root + '/v.mod', 'Module {}')!
	os.write_file(root + '/main.v', 'fn main() { worker() }')!
	path := root + '/lib.v'
	source := 'fn worker() {}'
	os.write_file(path, source)!
	url := urllib.URL{ scheme: 'file', path: root }
	uri := url.str()
	mut client := protocol.Client.workspace(uri)!
	params := '{"textDocument":{"uri":"${uri}/main.v"},' +
		'"position":{"line":0,"character":12},"newName":"updated"}'
	method := 'textDocument/rename'
	first := client.request(method, params)!
	assert first.outcome is Payload
	os.write_file(path, '\n\n' + source)!
	stale := client.request(method, params)!
	assert (stale.outcome as RemoteError).code == -32801
	edit := client.result[WorkspaceEdit](method, params)!
	changes := edit.changes?[uri + '/lib.v']
	assert changes.len == 1
	assert changes[0].range.start.line == 2
}
