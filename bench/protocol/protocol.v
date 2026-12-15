module main

import io { Reader, Writer }
import modules.rpc { Codec, Id, Payload, Request, Response }
import modules.testkit.streams { Buffer }
import modules.transport
import time

fn (b Benchmark) run_protocol() ! {
	body := '{"jsonrpc":"2.0","id":42,"method":"textDocument/hover",' +
		'"params":{"textDocument":{"uri":"file:///main.v"},' +
		'"position":{"line":10,"character":3}}}'
	codec := Codec{}
	response := Response{Id(i32(42)), Payload.from('中文😀')}
	mut decode_samples := []i64{len: samples_per_run}
	mut encode_samples := []i64{len: samples_per_run}
	mut frame_samples := []i64{len: samples_per_run}
	mut checksum := 0
	for sample in 0 .. decode_samples.len {
		mut watch := time.new_stopwatch()
		checksum += b.decode_batch(codec, body)!
		decode_samples[sample] = watch.elapsed().nanoseconds()
		watch.restart()
		checksum += b.encode_batch(response)
		encode_samples[sample] = watch.elapsed().nanoseconds()
		frame_samples[sample] = b.framing(body)!
	}
	b.report('decode', decode_samples[1..])
	b.report('encode', encode_samples[1..])
	b.report('framing', frame_samples[1..])
	println('checksum=${checksum}; iterations/sample=${b.iterations}')
	for size in [1024, 1024 * 1024, 24 * 1024 * 1024] {
		b.response_size(size)
	}
}

fn (b Benchmark) response_size(size int) {
	response := Response{Id('response'), Payload.from('x'.repeat(size))}
	batch := Benchmark{int_max(16, b.iterations / size)}
	mut sampling := Sampling{ batch: batch }
	mut checksum := 0
	for sampling.next() {
		checksum += response.encode().len
	}
	sampling.report('response/${size}/encode')
	println('response checksum=${checksum}')
}

fn (b Benchmark) decode_batch(codec Codec, body string) !int {
	mut checksum := 0
	for _ in 0 .. b.iterations {
		message := codec.decode(body)! as Request
		checksum += message.method.len
	}
	return checksum
}

fn (b Benchmark) encode_batch(response Response) int {
	mut checksum := 0
	for _ in 0 .. b.iterations {
		checksum += response.encode().len
	}
	return checksum
}

fn (b Benchmark) framing(body string) !i64 {
	frame := 'Content-Length: ${body.len}\r\n\r\n${body}'
	buffer := &Buffer{ input: frame.repeat(b.iterations).bytes() }
	input := Reader(buffer)
	output := Writer(buffer)
	config := transport.Config{ input: input, output: output }
	mut stream := transport.Stream.new(config)!
	watch := time.new_stopwatch()
	for _ in 0 .. b.iterations {
		if stream.receive()! != body {
			panic('protocol: benchmark expectation failed')
		}
	}
	return watch.elapsed().nanoseconds()
}
