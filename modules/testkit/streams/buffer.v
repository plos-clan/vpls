module streams

import io

pub struct Buffer {
pub:
	input      []u8
	read_size  int = 4096
	write_size int = 4096
mut:
	offset int
pub mut:
	output []u8
}

pub fn (mut b Buffer) read(mut bytes []u8) !int {
	if b.offset == b.input.len {
		return io.Eof{}
	}
	end := int_min(b.offset + b.read_size, b.input.len)
	count := copy(mut bytes, b.input[b.offset..end])
	b.offset += count
	return count
}

pub fn (mut b Buffer) write(bytes []u8) !int {
	count := int_min(bytes.len, b.write_size)
	b.output << bytes[..count]
	return count
}
