module server

import v.vmod
import modules.testkit.protocol
import modules.rpc {
	Codec,
	Id,
	Notification,
	Payload,
	RemoteError,
	Request,
	Response,
}
import modules.lsp { ClientCapabilities, InitializeParams, InitializeResult }
import modules.vfs { Store }

fn test_lifecycle_and_id_preservation() {
	codec := Codec{}
	store := &Store{}
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	sync := '"synchronization":{"willSaveWaitUntil":true}'
	caps := '"capabilities":{"textDocument":{${sync}}}'
	settings := '"initializationOptions":{"formatOnSave":true}'
	init := '{"jsonrpc":"2.0","id":"","method":"initialize",' +
		'"params":{${caps},${settings},"future":true}}'
	response := session.handle(codec.decode(init)!) as Response
	assert response.id? == Id('')
	assert response.outcome is Payload
	result := response.outcome as Payload
	initialized := result.decode[InitializeResult]()!
	manifest := vmod.decode(@VMOD_FILE)!
	assert initialized.server_info.name == manifest.name
	assert initialized.server_info.version == manifest.version
	assert initialized.capabilities.colors
	assert !initialized.capabilities.formatting
	assert !initialized.capabilities.text_document_sync.save_edits
	assert initialized.capabilities.range_formatting == none
	assert session.state == .initializing
	note := '{"jsonrpc":"2.0","method":"initialized","params":{}}'
	assert session.handle(codec.decode(note)!) is Silent
	assert session.state == .running
	for method, _ in external_formats {
		request := Request{Id(i32(4)), method, none}
		disabled := session.handle(request) as Response
		assert (disabled.outcome as RemoteError).code == -32601
	}
	shutdown := '{"jsonrpc":"2.0","id":0,"method":"shutdown"}'
	closed := session.handle(codec.decode(shutdown)!) as Response
	assert closed.id? == Id(i32(0))
	assert session.state == .shutdown
	exit := '{"jsonrpc":"2.0","method":"exit"}'
	action := session.handle(codec.decode(exit)!) as Exit
	assert action.code == 0
}

fn test_failed_initialize_can_be_retried() {
	store := &Store{}
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	invalid_root := '{"rootUri":"untitled:root","capabilities":' +
		'{"workspace":{"inlayHint":{"refreshSupport":true}}}}'
	invalid := [
		invalid_root,
		'{}',
		'{"capabilities":null}',
		'{"capabilities":[]}',
	]
	for params in invalid {
		text := '{"jsonrpc":"2.0","id":7,"method":"initialize",' +
			'"params":${params}}'
		message := Codec{}.decode(text)!
		response := session.handle(message) as Response
		failure := response.outcome as RemoteError
		assert failure.code == int(rpc.Code.invalid_params)
		assert session.state == .uninitialized
	}
	init_params := InitializeParams{ capabilities: ClientCapabilities{} }
	params := Payload.from(init_params)
	request := Request{Id(i32(1)), 'initialize', params}
	response := session.handle(request) as Response
	assert response.outcome is Payload
	assert session.refresh.len == 0
}

fn test_requests_follow_state_and_notifications_are_silent() {
	store := &Store{}
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	request := Request{Id('x'), 'unknown', none}
	for state in [State.uninitialized, .initializing, .running, .shutdown] {
		session.state = state
		response := session.handle(request) as Response
		failure := response.outcome as RemoteError
		expected := match state {
			.uninitialized, .initializing { rpc.Code.not_initialized }
			.running { rpc.Code.method_not_found }
			.shutdown { rpc.Code.invalid_request }
		}
		assert failure.code == int(expected)
		note := Notification{'unknown', none}
		assert session.handle(note) is Silent
		assert session.state == state
	}
}

fn test_duplicate_initialize_and_early_exit() {
	store := &Store{}
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	request := Request{Id('x'), 'initialize', none}
	response := session.handle(request) as Response
	failure := response.outcome as RemoteError
	assert failure.code == int(rpc.Code.invalid_request)
	action := session.handle(Notification{'exit', none}) as Exit
	assert action.code == 1
}

fn test_invalid_shutdown_does_not_change_state() {
	store := &Store{}
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	params := Payload.from([]int{})
	request := Request{Id(i32(1)), 'shutdown', params}
	response := session.handle(request) as Response
	failure := response.outcome as RemoteError
	assert failure.code == int(rpc.Code.invalid_params)
	assert session.state == .running
}
