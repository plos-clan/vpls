module main

import modules.testkit.protocol
import io { Reader, Writer }
import modules.rpc { Codec, Id, Payload, RemoteError, Response }
import modules.server { Server, Session }
import modules.testkit.streams { Buffer }
import modules.transport
import modules.vfs { Store }

fn test_pipeline_recovers_after_invalid_json() {
	requests := [
		'{',
		'{"jsonrpc":"2.0","id":1,"method":"initialize",' +
			'"params":{"capabilities":{}}}',
		'{"jsonrpc":"2.0","method":"initialized","params":{}}',
		'{"jsonrpc":"2.0","method":"unknown"}',
		'{"jsonrpc":"2.0","id":"bye","method":"shutdown"}',
		'{"jsonrpc":"2.0","method":"exit"}',
	]
	mut wire := ''
	for request in requests {
		wire += 'Content-Length: ${request.len}\r\n\r\n${request}'
	}
	buffer := &Buffer{
		input:      wire.bytes()
		read_size:  3
		write_size: 2
	}
	input := Reader(buffer)
	output := Writer(buffer)
	config := transport.Config{ input: input, output: output }
	connection := transport.Stream.new(config)!
	store := &Store{}
	session := Session.new(store, protocol.Workspace{ store: store })
	mut app := Server.new(connection, Codec{}, session)
	assert app.run()! == 0
	responses := &Buffer{ input: buffer.output }
	reader := Reader(responses)
	writer := Writer(responses)
	reply_config := transport.Config{ input: reader, output: writer }
	mut replies := transport.Stream.new(reply_config)!
	first := Codec{}.decode(replies.receive()!)! as Response
	error := first.outcome as RemoteError
	assert error.code == int(rpc.Code.parse_error)
	assert first.id == none
	second := Codec{}.decode(replies.receive()!)! as Response
	assert second.id? == Id(i32(1))
	assert second.outcome is Payload
	third := Codec{}.decode(replies.receive()!)! as Response
	assert third.id? == Id('bye')
	if _ := replies.receive() {
		assert false
	}
}
