@[has_globals]
module main

import math.bits { trailing_zeros_64 }

#flag -fsanitize-coverage=inline-8bit-counters

__global execution_start &u8
__global execution_size int

struct ExecutionCoverage {
mut:
	counters []u64
	hits     []u64
}

@[export: '__sanitizer_cov_8bit_counters_init']
fn ExecutionCoverage.register(start &u8, end &u8) {
	if start == end { return }
	if execution_size > 0 && start != execution_start { C.abort() }
	execution_start = start
	execution_size = int(uint(end) - uint(start))
}

fn ExecutionCoverage.new() !ExecutionCoverage {
	if execution_size == 0 {
		return error('missing execution instrumentation')
	}
	words := (execution_size + 7) / 8
	return ExecutionCoverage{
		counters: []u64{len: words}
		hits:     []u64{len: execution_size * 8}
	}
}

fn ExecutionCoverage.begin() {
	unsafe { C.memset(execution_start, 0, execution_size) }
}

@[direct_array_access]
fn (mut c ExecutionCoverage) count(word int, hits u64, mut new []int) {
	mut mask := hits
	for mask != 0 {
		bit := word * 64 + trailing_zeros_64(mask)
		if c.hits[bit] == 0 { new << bit }
		c.hits[bit]++
		mask &= mask - 1
	}
}

@[direct_array_access]
fn (mut c ExecutionCoverage) observe(mut fresh []int) {
	if c.counters.len == 0 { return }
	unsafe { C.memcpy(c.counters.data, execution_start, execution_size) }
	low_bits := u64(0x7f7f7f7f7f7f7f7f)
	for index in 0 .. c.counters.len {
		mut counts := c.counters[index]
		if counts == 0 { continue }
		counts |= (counts >> 1) & low_bits
		counts |= (counts >> 2) & u64(0x3f3f3f3f3f3f3f3f)
		counts |= (counts >> 4) & u64(0x0f0f0f0f0f0f0f0f)
		buckets := counts - ((counts >> 1) & low_bits)
		c.count(index, buckets, mut fresh)
	}
}

fn (c &ExecutionCoverage) rarity(features []int) u64 {
	mut least := max_u64
	for bit in features {
		frequency := c.hits[bit]
		if frequency == 1 { return 1 }
		if frequency < least { least = frequency }
	}
	return least
}
