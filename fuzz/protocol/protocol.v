module main

import io { Reader, Writer }
import json2
import modules.rpc { Codec, Id, Payload, Request, Response }
import modules.testkit.streams { Buffer }
import modules.transport
import os
import rand

const protocol_codec = Codec{ max_depth: 32 }
const json_spaces = ['', ' ', '\t', '\n', '\r\n']

struct Parameters {
	text   string
	values []i32
}

struct Packet[T] {
	jsonrpc string = '2.0'
	id      T
	method  string
	params  Parameters
}

fn Campaign.replay(path string) ! {
	rand.seed([u32(0), 0])
	bytes := os.read_bytes(path)!
	Campaign.inspect(bytes)
}

fn Campaign.protocol_packet() ! {
	mut chars := []rune{}
	alphabet := 'abc,: {}[]"\\\r\n\t中文😀'.runes()
	for _ in 0 .. rand.intn(96)! {
		chars << alphabet[rand.intn(alphabet.len)!]
	}
	params := Parameters{chars.string(), [i32(rand.u32())]}
	packet := Packet[i32]{ id: i32(rand.u32()), method: 'test', params: params }
	body := Campaign.spaced(json2.encode(packet))!
	request := protocol_codec.decode(body)! as Request
	assert request.id == Id(packet.id)
	payload := request.params or { return error('missing generated params') }
	assert payload.decode[Parameters]()! == params
	reply := Response{Id(params.text), Payload.from(params)}
	encoded := Campaign.spaced(reply.encode())!
	decoded := protocol_codec.decode(encoded)! as Response
	id := decoded.id or { panic('missing response id') }
	assert id == Id(params.text)
	result := decoded.outcome as Payload
	assert result.decode[Parameters]()! == params
	mut buffer := &Buffer{ write_size: 1 + rand.intn(64)! }
	input := Reader(buffer)
	output := Writer(buffer)
	config := transport.Config{ input: input, output: output }
	mut stream := transport.Stream.new(config)!
	stream.send(body)!
	assert Campaign.read_frame(buffer.output)! == body
	mut bytes := body.bytes()
	Campaign.mutate_bytes(mut bytes)!
	Campaign.inspect(bytes)
	Campaign.mutate_bytes(mut buffer.output)!
	Campaign.inspect(buffer.output)
}

fn Campaign.spaced(source string) !string {
	mut bytes := []u8{cap: source.len * 2}
	mut quoted := false
	mut escaped := false
	for byte in source {
		bytes << byte
		if escaped {
			escaped = false
			continue
		}
		if quoted && byte == `\\` {
			escaped = true
			continue
		}
		if byte == `"` {
			quoted = !quoted
			continue
		}
		if quoted || byte !in [`{`, `}`, `[`, `]`, `,`, `:`] {
			continue
		}
		gap := json_spaces[rand.intn(json_spaces.len)!]
		bytes << gap.bytes()
	}
	return bytes.bytestr()
}

fn Campaign.inspect(bytes []u8) {
	body := Campaign.read_frame(bytes) or { bytes.bytestr() }
	message := protocol_codec.decode(body) or { return }
	if message !is Request {
		return
	}
	response := Response{message.id, Payload.from(false)}
	decoded := protocol_codec.decode(response.encode()) or { panic(err) }
	assert decoded is Response
}

fn Campaign.read_frame(bytes []u8) !string {
	buffer := &Buffer{
		input:     bytes
		read_size: 1 + rand.intn(128)!
	}
	limits := transport.Limits{ header_bytes: 1024, content_bytes: 65536 }
	input := Reader(buffer)
	output := Writer(buffer)
	config := transport.Config{ input: input, output: output, limits: limits }
	mut stream := transport.Stream.new(config)!
	return stream.receive()
}
