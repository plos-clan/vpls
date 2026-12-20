module stdio

import io
import sync.stdatomic { AtomicVal }

@[heap; noinit]
pub struct Input {
	Source
mut:
	stopped AtomicVal[bool]
}

pub fn Input.open(fd int) !&Input {
	if fd < 0 || fd > max_i32 { return error('invalid input fd') }
	handle := ReadHandle.from_fd(fd)!
	return &Input{ Source: Source.open(handle)! }
}

pub fn (mut input Input) read(mut buffer []u8) !int {
	if buffer.len == 0 { return 0 }
	count := input.receive(mut buffer)!
	if count == 0 { return io.Eof{} }
	return count
}

pub fn (mut input Input) stop() ! {
	stopped := input.stopped.swap(true)
	if !stopped { input.interrupt()! }
}

pub fn (handle ReadHandle) read_exact(size int) !string {
	if size < 0 || size == max_int { return error('invalid read size') }
	return ReadHandle.read_from(handle, size)
}

fn ReadHandle.read_from[T](reader T, size int) !string {
	if size == 0 { return '' }
	mut buffer := []u8{len: size + 1}
	mut offset := 0
	for offset < size {
		count := reader.read(mut buffer[offset..size])!
		if count == 0 { return io.Eof{} }
		offset += count
	}
	return unsafe { tos(buffer.data, size) }
}

fn (mut output Output) write_all(text string) ! {
	mut rest := unsafe { text.str.vbytes(text.len) }
	for rest.len > 0 {
		count := output.write(rest)!
		if count == 0 { return error('write made no progress') }
		rest = rest[count..]
	}
}
