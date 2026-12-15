module syntax

import modules.lexer
import math.bits
import modules.sequence { coalesce }

const compact_limit = u32(max_u16) | u32(max_u8) << 16

struct NativeEntry {
	kind  Kind
	token lexer.Kind
mut:
	width int
	next  int
}

@[inline]
fn (e NativeEntry) encode() ?u64 {
	extent := u64(e.width) | u64(e.next)
	if extent > compact_limit { return none }
	tags := u64(e.kind) | u64(e.token) << 8
	return tags | u64(e.width) << 16 | u64(e.next) << 40
}

@[inline]
fn NativeEntry.decode(packed u64) NativeEntry {
	kind := unsafe { Kind(u8(packed)) }
	token := unsafe { lexer.Kind(u8(packed >> 8)) }
	width := int((packed >> 16) & u64(compact_limit))
	return NativeEntry{kind, token, width, int(packed >> 40)}
}

struct Packed {
mut:
	entries  []u64
	overflow []NativeEntry
}

@[inline]
fn (p &Packed) at(index int) NativeEntry {
	value := p.entries[index]
	if u8(value) == max_u8 {
		return p.overflow[int(value >> 8)]
	}
	return NativeEntry.decode(value)
}

@[inline]
fn (mut p Packed) encode(value NativeEntry) u64 {
	if packed := value.encode() { return packed }
	index := p.overflow.len
	p.overflow << value
	return u64(index) << 8 | u64(max_u8)
}

@[inline]
fn (mut p Packed) append(value NativeEntry) {
	p.entries << p.encode(value)
}

fn (p &Packed) capacity() uint {
	return uint(p.entries.cap) * uint(sizeof(p.entries[0])) +
		uint(p.overflow.cap) * uint(sizeof(p.overflow[0]))
}

struct Segment {
	block  Packed
	begin  int
	end    int
	offset int
}

fn (s &Segment) shared(other &Segment) bool {
	block := s.block.entries.data == other.block.entries.data
	return s.begin == other.begin && block
}

fn (s &Segment) same(other &Segment, length int) bool {
	if s.shared(other) {
		return true
	}
	left_end, right_end := s.begin + length, other.begin + length
	if s.block.overflow.len == 0 && other.block.overflow.len == 0 {
		left := s.block.entries
		right := other.block.entries
		return left[s.begin..left_end] == right[other.begin..right_end]
	}
	for index in 0 .. length {
		left := s.block.at(s.begin + index)
		right := other.block.at(other.begin + index)
		if left != right {
			return false
		}
	}
	return true
}

fn (s &Segment) append_entries(mut output Packed) {
	if s.block.overflow.len == 0 {
		output.entries << s.block.entries[s.begin..s.end]
		return
	}
	for index in s.begin .. s.end {
		output.append(s.block.at(index))
	}
}

fn (s &Segment) append(mut segments []Segment) {
	if s.begin == s.end { return }
	mut offset := 0
	if segments.len > 0 {
		last := segments.last()
		offset = last.offset + (last.end - last.begin)
	}
	coalesce(mut segments, Segment{ ...s, offset: offset })
}

fn (s Segment) join(other Segment) ?Segment {
	same_block := s.block.entries.data == other.block.entries.data
	if same_block && s.end == other.begin {
		return Segment{ ...s, end: other.end }
	}
	left := bits.len_64(u64(s.end - s.begin))
	right := bits.len_64(u64(other.end - other.begin))
	if left != right { return none }
	if !s.is_lexical() || !other.is_lexical() { return none }
	length := s.end - s.begin + other.end - other.begin
	mut block := Packed{ entries: []u64{cap: length} }
	s.append_entries(mut block)
	other.append_entries(mut block)
	return Segment{block, 0, length, s.offset}
}

fn (s &Segment) is_lexical() bool {
	for index in s.begin .. s.end {
		if s.block.at(index).kind != .token {
			return false
		}
	}
	return true
}

fn (s &Segment) slice(start int, end int, mut segments []Segment) {
	base := s.begin - s.offset
	begin := int_max(s.begin, start + base)
	limit := int_min(s.end, end + base)
	if begin >= limit {
		return
	}
	part := Segment{ ...s, begin: begin, end: limit }
	part.append(mut segments)
}
