module transport

import io { Reader, Writer }
import strings

interface Interruptible {
mut:
	stop() !
}

@[noinit]
pub struct Limits {
	header_bytes  int = 8192
	content_bytes int = 64 * 1024 * 1024
	buffer_bytes  int = 8192
}

pub fn Limits.new(header int, content int, buffer int) !Limits {
	if header < 4 || content < 0 { return error('invalid frame limits') }
	if buffer <= 0 { return error('buffer size must be positive') }
	return Limits{header, content, buffer}
}

@[heap; noinit]
pub struct Stream {
	limits Limits
mut:
	input  Reader
	output Writer
	frame  strings.Builder
	buffer []u8
	start  int
	end    int
}

pub fn Stream.new(input Reader, output Writer, custom ?Limits) &Stream {
	limits := custom or { Limits{} }
	return &Stream{
		input:  input
		output: output
		limits: limits
		buffer: []u8{len: limits.buffer_bytes}
	}
}

@[manualfree]
pub fn (mut s Stream) receive() !string {
	length := s.content_length()!
	if length == max_int {
		return error('frame body length overflows storage')
	}
	mut body := []u8{len: length + 1}
	body.trim(length)
	defer {
		unsafe { body.free() }
	}
	count := copy(mut body, s.buffer[s.start..s.end])
	s.start += count
	io.read_exact(mut s.input, mut body[count..]) or {
		if err is io.Eof { return error('truncated frame body') }
		return err
	}
	result := unsafe { tos(&u8(body.data), length) }
	body = []u8{}
	return result
}

pub fn (mut s Stream) send(parts ...string) ! {
	mut size := 0
	for part in parts {
		if part.len > s.limits.content_bytes - size {
			return error('frame body exceeds limit')
		}
		size += part.len
	}
	header := 'Content-Length: ${size}\r\n\r\n'
	if size < s.limits.buffer_bytes {
		s.frame.clear()
		s.frame.ensure_cap(header.len + size)
		s.frame.write_string(header)
		for part in parts { s.frame.write_string(part) }
		return s.write_all(s.frame)
	}
	s.write_all(header)!
	for part in parts { s.write_all(part)! }
}

fn (mut s Stream) content_length() !int {
	mut header := Header{}
	mut line := strings.new_builder(64)
	mut cr := false
	for count in 0 .. s.limits.header_bytes {
		if s.start == s.end { s.refill_header(count > 0)! }
		ch := s.buffer[s.start]
		s.start++
		if cr && ch != `\n` { return error('invalid header line ending') }
		if cr && line.len == 0 {
			return header.length or { return error('missing Content-Length') }
		}
		if cr {
			header.accept(line.str(), s.limits.content_bytes)!
			cr = false
			continue
		}
		cr = ch == `\r`
		if cr { continue }
		if ch != `\t` && (ch < 32 || ch > 126) {
			return error('invalid header character')
		}
		line.write_u8(ch)
	}
	return error('frame header exceeds limit')
}

fn (mut s Stream) refill_header(partial bool) ! {
	s.end = s.input.read(mut s.buffer) or {
		if partial && err is io.Eof {
			return error('truncated frame header')
		}
		return err
	}
	s.start = 0
	if s.end <= 0 || s.end > s.buffer.len {
		return error('reader made no valid progress')
	}
}

fn (mut s Stream) write_all[T](data T) ! {
	bytes := $if T is string {
		unsafe { data.str.vbytes(data.len) }
	} $else {
		data
	}
	mut offset := 0
	for offset < bytes.len {
		count := s.output.write(bytes[offset..])!
		if count <= 0 || count > bytes.len - offset {
			return error('writer made no valid progress')
		}
		offset += count
	}
}

pub fn (mut s Stream) stop() ! {
	if mut s.input is Interruptible { s.input.stop()! }
}
