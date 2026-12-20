module lsp

import json2

fn test_initialize_workspace_roots_prefer_folders_and_preserve_empty() {
	cases := {
		'':                                                   []string{}
		',"rootUri":null,"workspaceFolders":null':            []string{}
		',"rootUri":"file:/a"':                               ['file:/a']
		',"rootUri":"file:/a","workspaceFolders":[]':         []string{}
		',"workspaceFolders":[{"uri":"file:/b","name":"b"}]': ['file:/b']
	}
	for fields, expected in cases {
		packet := '{"capabilities":{}${fields}}'
		params := json2.decode[InitializeParams](packet, strict: true)!
		assert params.roots() == expected
	}
}

fn test_initialize_rejects_malformed_workspace_roots() {
	fields := [
		'"rootUri":42',
		'"workspaceFolders":{}',
		'"workspaceFolders":[{}]',
		'"workspaceFolders":[{"uri":false,"name":"x"}]',
	]
	for field in fields {
		packet := '{"capabilities":{},${field}}'
		if _ := json2.decode[InitializeParams](packet, strict: true) {
			assert false, packet
		}
	}
}

fn test_capability_objects_use_defaults_without_claiming_support() {
	empty := json2.decode[ClientCapabilities]('{}', strict: true)!
	objects := '{"workspace":{"symbol":{}},"textDocument":{' +
		'"completion":{},"definition":{},"typeDefinition":{},' +
		'"hover":{},"signatureHelp":{},"documentSymbol":{},"foldingRange":{}}}'
	explicit := json2.decode[ClientCapabilities](objects, strict: true)!
	assert empty == explicit
	assert empty.negotiate().diagnostic_provider == none
	assert !empty.negotiate().rename.prepare_provider
	assert empty.tokens()!.provider == none
	advertised := '{"textDocument":{"diagnostic":{}}}'
	diagnostics := json2.decode[ClientCapabilities](advertised, strict: true)!
	assert diagnostics.negotiate().diagnostic_provider != none
}

fn test_nonnullable_capability_objects_reject_null_and_scalars() {
	fields := ['workspace', 'textDocument']
	for field in fields {
		packet := '{"${field}":null}'
		if _ := json2.decode[ClientCapabilities](packet, strict: true) {
			assert false, packet
		}
	}
	packets := [
		'{"textDocument":{"completion":null}}',
		'{"textDocument":{"definition":false}}',
		'{"workspace":{"symbol":[]}}',
	]
	for packet in packets {
		if _ := json2.decode[ClientCapabilities](packet, strict: true) {
			assert false, packet
		}
	}
}

fn test_file_operations_register_only_the_requested_methods() {
	sources := FilePattern{'**/*.v', 'file'}
	folders := FilePattern{'**', 'folder'}
	all := FilePattern{'**', none}
	pattern := '**/{*.v,*.vv,*.vsh,v.mod,.v.mod.stop,.gitignore}'
	documents := FilePattern{pattern, none}
	changes := [documents, folders]
	cases := {
		'didCreate':  changes
		'didDelete':  changes
		'willRename': [sources, folders]
		'didRename':  [all]
	}
	for name, expected in cases {
		options := '{"fileOperations":{"${name}":true}}'
		packet := '{"workspace":${options}}'
		client := json2.decode[ClientCapabilities](packet, strict: true)!
		ops := client.negotiate().workspace?.file_operations?
		wire := json2.decode[map[string]FileRegistration](json2.encode(ops))!
		assert wire.keys() == [name]
		filters := wire[name].filters
		assert filters.all(it.scheme == 'file')
		assert filters.map(it.pattern) == expected
	}
	empty := ClientCapabilities{}.negotiate()
	assert empty.workspace?.file_operations == none
}
