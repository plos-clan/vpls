module main

import modules.server { Silent }
import json2
import modules.lsp
import modules.rpc { Payload }
import modules.testkit.protocol { Client }
import modules.testkit.io { TempDir }
import os

fn test_filesystem_workspace_navigation_refresh_and_symlinks() {
	directory := TempDir.create('workspace #中')!
	os.mkdir_all(directory + '/app')!
	os.mkdir_all(directory + '/lib #中')!
	defer { directory.remove() }
	app := directory + '/app/main.v'
	lib := directory + '/lib #中/item_' + os.user_os() + '.v'
	os.write_file(app, 'import lib\nfn f() lib.Item {}')!
	os.write_file(lib, 'pub struct Item {}')!
	other := if os.user_os() == 'windows' { 'linux' } else { 'windows' }
	os.write_file(directory + '/lib #中/item_' + other + '.v', 'invalid')!
	os.write_file(directory + '/lib #中/item_test.v', 'invalid')!
	app_uri := TempDir.file_uri(app)!
	lib_uri := TempDir.file_uri(lib)!
	os.symlink(directory + '/lib #中', directory + '/lib')!
	mut client := Client.workspace(directory.uri())!
	params := '{"textDocument":{"uri":${json2.encode(app_uri)}},' +
		'"position":{"line":1,"character":11}}'
	response := client.request('textDocument/definition', params)!
	payload := response.outcome as Payload
	locations := payload.decode[[]lsp.Location]()!
	assert locations.len == 1
	assert locations[0].uri == lib_uri
	assert locations[0].range.start.character == 11
	id := client.store.id(app_uri)?
	before := client.store.view(id)!
	assert client.store.view(id)! == before
	unchanged := client.request('textDocument/definition', params)!
	assert unchanged.encode() == response.encode()
	os.write_file(lib, 'struct Item {}')!
	changed := '{"changes":[{"uri":${json2.encode(lib_uri)},"type":2}]}'
	client.notify('workspace/didChangeWatchedFiles', changed)!
	hidden := client.request('textDocument/definition', params)!
	assert (hidden.outcome as Payload).to_json() == 'null'
	assert client.open(lib_uri, 1, 'pub struct Item {}')! is Silent
	overlay := client.request('textDocument/definition', params)!
	assert overlay.encode() == response.encode()
	close := '{"textDocument":{"uri":${json2.encode(lib_uri)}}}'
	assert client.notify('textDocument/didClose', close)! is Silent
	os.rm(lib)!
	deleted := '{"changes":[{"uri":${json2.encode(lib_uri)},"type":3}]}'
	client.notify('workspace/didChangeWatchedFiles', deleted)!
	removed := client.request('textDocument/definition', params)!
	assert (removed.outcome as Payload).to_json() == 'null'
	os.symlink(lib, directory + '/lib #中/broken.v')!
	current_id := client.store.id(app_uri)?
	current := client.store.view(current_id)!
	broken_path := directory + '/lib #中/broken.v'
	broken_uri := TempDir.file_uri(broken_path)!
	broken := '{"changes":[{"uri":${json2.encode(broken_uri)},"type":1}]}'
	result := client.notify('workspace/didChangeWatchedFiles', broken)!
	assert result is Silent
	assert client.store.view(current_id)! == current
	os.write_file(lib, 'pub struct Item {}')!
	assert client.notify('workspace/didChangeWatchedFiles', changed)! is Silent
	restored := client.request('textDocument/definition', params)!
	assert (restored.outcome as Payload).decode[[]lsp.Location]()! == locations
}
