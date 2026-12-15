module transport

import modules.testkit.streams { Buffer }
import io { Reader, Writer }

fn test_fragmentation_and_coalescing() {
	bodies := ['{}', '', '中文😀', 'a\x00b', 'x'.repeat(20000)]
	mut wire := ''
	for body in bodies {
		wire += 'Content-Length: ${body.len}\r\n\r\n${body}'
	}
	for size in [1, 2, 7, 8192, wire.len] {
		mut buffer := &Buffer{
			input:     wire.bytes()
			read_size: size
		}
		input := Reader(buffer)
		output := Writer(buffer)
		config := Config{ input: input, output: output }
		mut stream := Stream.new(config)!
		mut received := []string{cap: bodies.len}
		for _ in bodies {
			received << stream.receive()!
		}
		gc_collect()
		assert received == bodies
		stream.receive() or {
			assert err is io.Eof
			continue
		}
		assert false
	}
}

fn test_short_writes_and_exact_byte_length() {
	mut buffer := &Buffer{ write_size: 1 }
	input := Reader(buffer)
	output := Writer(buffer)
	config := Config{ input: input, output: output }
	mut stream := Stream.new(config)!
	stream.send('中文😀')!
	assert buffer.output.bytestr() == 'Content-Length: 10\r\n\r\n中文😀'
}

fn test_every_truncated_frame_prefix() {
	wire := 'Content-Length: 3\r\n\r\nabc'
	for end in 0 .. wire.len {
		buffer := &Buffer{ input: wire[..end].bytes() }
		input := Reader(buffer)
		output := Writer(buffer)
		config := Config{ input: input, output: output }
		mut stream := Stream.new(config)!
		stream.receive() or {
			assert (err is io.Eof) == (end == 0)
			continue
		}
		assert false
	}
}

fn test_invalid_headers() {
	json_header := 'Content-Length: 1\r\n' +
		'Content-Type: application/vscode-jsonrpc;'
	headers := [
		'Content-Length: -1',
		'Content-Length: +1',
		'Content-Length: 1.0',
		'Content-Length: 99999999999999999999999999',
		'Content-Length:',
		'Content-Length: 1\r\ncontent-length: 1',
		'Content-Length : 1',
		'Content-Length: 1\nX: y',
		'Content-Length: 1\r\nContent-Type: text/plain; charset=utf-16',
		'Content-Length: 1\r\nContent-Type: x; charset=utf8; charset=utf8',
		json_header + ' charset="',
		json_header + ' charset="utf-8',
		'Content-Length: 1\r\nContent-Type: application/',
		'Content-Length: 1\r\nContent-Type: application/a/b',
		json_header + ' charset=utf-8; charset=utf-8',
		'X: y',
		': 0',
		'💥: x',
	]
	for header in headers {
		wire := header + '\r\n\r\nx'
		buffer := &Buffer{ input: wire.bytes() }
		input := Reader(buffer)
		output := Writer(buffer)
		config := Config{ input: input, output: output }
		mut stream := Stream.new(config)!
		if _ := stream.receive() {
			assert false, header
		}
	}
}

fn test_header_case_whitespace_and_extensions() {
	wire := 'cOnTeNt-LeNgTh:\t2 \r\nX-Trace: a:b\r\n' +
		'Content-Type: application/vscode-jsonrpc; charset="UTF-8"\r\n\r\n{}'
	buffer := &Buffer{ input: wire.bytes() }
	input := Reader(buffer)
	output := Writer(buffer)
	limits := Limits{ buffer_bytes: 1 }
	config := Config{ input: input, output: output, limits: limits }
	mut stream := Stream.new(config)!
	assert stream.receive()! == '{}'
}

fn test_content_type_does_not_restrict_valid_media_types() {
	wire := 'Content-Length: 2\r\n' +
		'Content-Type: application/json; charset=utf-8\r\n\r\n{}'
	buffer := &Buffer{ input: wire.bytes() }
	input := Reader(buffer)
	output := Writer(buffer)
	config := Config{ input: input, output: output }
	mut stream := Stream.new(config)!
	assert stream.receive()! == '{}'
}

fn test_limits_at_boundaries() {
	wire := 'Content-Length: 1\r\n\r\na'
	for extra in [-1, 0] {
		buffer := &Buffer{ input: wire.bytes() }
		limits := Limits{
			header_bytes:  wire.len - 1 + extra
			content_bytes: 1
		}
		input := Reader(buffer)
		output := Writer(buffer)
		config := Config{ input: input, output: output, limits: limits }
		mut stream := Stream.new(config)!
		body := stream.receive() or {
			assert extra == -1
			continue
		}
		assert extra == 0
		assert body == 'a'
		if _ := stream.send('ab') {
			assert false
		}
	}
}

struct Broken {}

fn (mut _ Broken) read(mut _ []u8) !int {
	return error_with_code('read failure', 77)
}

fn (mut _ Broken) write(_ []u8) !int {
	return error_with_code('write failure', 88)
}

fn test_io_errors_are_not_eof() {
	input := Reader(Broken{})
	output := Writer(Broken{})
	config := Config{ input: input, output: output }
	mut stream := Stream.new(config)!
	if _ := stream.receive() {
		assert false
	} else {
		assert err.code() == 77
		assert err !is io.Eof
	}
	if _ := stream.send('x') {
		assert false
	} else {
		assert err.code() == 88
	}
}

fn test_nonprogressing_reader_is_not_eof() {
	buffer := &Buffer{ input: 'x'.bytes(), read_size: 0 }
	input := Reader(buffer)
	output := Writer(buffer)
	config := Config{ input: input, output: output }
	mut stream := Stream.new(config)!
	if _ := stream.receive() {
		assert false
	} else {
		assert err !is io.Eof
	}
}

fn test_received_text_survives_buffer_reuse() {
	wire := 'Content-Length: 3\r\n\r\nabcContent-Length: 3\r\n\r\nxyz'
	buffer := &Buffer{ input: wire.bytes(), read_size: 1 }
	input := Reader(buffer)
	output := Writer(buffer)
	limits := Limits{ buffer_bytes: 1 }
	config := Config{ input: input, output: output, limits: limits }
	mut stream := Stream.new(config)!
	first := stream.receive()!
	assert stream.receive()! == 'xyz'
	assert first == 'abc'
}

fn test_nonprogressing_writer_is_rejected() {
	buffer := &Buffer{ write_size: 0 }
	input := Reader(buffer)
	output := Writer(buffer)
	config := Config{ input: input, output: output }
	mut stream := Stream.new(config)!
	if _ := stream.send('x') {
		assert false
	}
}

fn test_fragmented_output_checks_the_total_before_emitting_a_header() {
	mut buffer := &Buffer{ write_size: 2 }
	config := Config{
		input:  Reader(buffer)
		output: Writer(buffer)
		limits: Limits{ content_bytes: 9, buffer_bytes: 4 }
	}
	mut stream := Stream.new(config)!
	if _ := stream.send('12345', '67890') {
		assert false
	}
	assert buffer.output.len == 0
	stream.send('a', 'bc')!
	stream.send()!
	stream.send('[', '"中"', ']')!
	expected := 'Content-Length: 3\r\n\r\nabc' +
		'Content-Length: 0\r\n\r\n' + 'Content-Length: 7\r\n\r\n["中"]'
	assert buffer.output.bytestr() == expected
}
