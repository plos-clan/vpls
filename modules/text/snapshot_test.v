module text

import modules.testkit.text { TextModel }
import encoding.utf8

fn test_unicode_positions_in_all_encodings() {
	snapshot := Snapshot.new('a中文😀e\u0301\r\nz')!
	bytes := [0, 1, 4, 7, 11, 12, 14]
	utf16 := [0, 1, 2, 3, 5, 6, 7]
	for i, offset in bytes {
		assert snapshot.position(offset, .utf8)! == Position{0, offset}
		assert snapshot.position(offset, .utf16)! == Position{0, utf16[i]}
		assert snapshot.position(offset, .utf32)! == Position{0, i}
		assert snapshot.offset(Position{0, utf16[i]}, .utf16)! == offset
	}
	assert snapshot.position(16, .utf16)! == Position{1, 0}
	assert snapshot.position(17, .utf16)! == Position{1, 1}
}

fn test_offsets_after_ascii_and_multibyte_runs() {
	padding := '\t'.repeat(8192)
	header := 'x\r\n'
	line := '中' + padding + '😀'
	file := Snapshot.new(header + line + '\r')!
	end := header.len + line.len
	start := padding.len + 1
	emoji := Position{1, start}
	assert file.offset(emoji, .utf16)! == end - '😀'.len
	assert file.offset(emoji, .utf32)! == end - '😀'.len
	last := Position{1, start + 1}
	if _ := file.offset(last, .utf16) {
		assert false
	}
	assert file.offset(last, .utf32)! == end
	assert file.offset(Position{1, max_int}, .utf16)! == end
}

fn test_line_index_shares_unchanged_prefix_and_shifted_suffix() {
	content := 'line\n'.repeat(6000) + 'last'
	before := Snapshot.new(content)!
	last := Range{Position{6000, 0}, Position{6000, 4}}
	mut updated_buffer := EditBuffer(before)
	updated_buffer = updated_buffer.apply([Edit{last, '中'}], .utf16)!
	updated := updated_buffer.snapshot()
	assert updated.prefix.data == before.suffix.data
	assert TextModel.lines(updated)! == before.suffix
	assert TextModel.lines(updated)! == Snapshot.new(updated.content)!.suffix
	head := Range{Position{}, Position{}}
	mut shifted_buffer := EditBuffer(updated)
	shifted_buffer = shifted_buffer.apply([Edit{head, '// 中\n'}], .utf16)!
	shifted := shifted_buffer.snapshot()
	assert TextModel.lines(shifted)! != before.suffix
	assert TextModel.lines(shifted)! == Snapshot.new(shifted.content)!.suffix
	for row in 0 .. shifted.line_count() {
		position := Position{row, 1}
		offset := shifted.offset(position, .utf16)!
		assert shifted.position(offset, .utf16)! == position
	}
	assert before.content == content
	assert before.position(content.len, .utf16)! == Position{6000, 4}
}

fn test_line_index_sparse_edits_match_an_independent_row_model() {
	mut rows := []string{len: 6000, init: 'value'}
	original := rows.join('\n')
	mut snapshot := Snapshot.new(original)!
	before := snapshot
	replacements := ['中', 'z']!
	for step in 0 .. 64 {
		row := step * 97 % rows.len
		replacement := replacements[step % replacements.len]
		span := Range{Position{row, 0}, Position{row, 1}}
		mut snapshot_buffer := EditBuffer(snapshot)
		edit := Edit{span, replacement}
		snapshot_buffer = snapshot_buffer.apply([edit], .utf16)!
		snapshot = snapshot_buffer.snapshot()
		rows[row] = replacement + 'alue'
		expected := rows.join('\n')
		assert snapshot.content == expected
		assert TextModel.lines(snapshot)! == Snapshot.new(expected)!.suffix
		position := Position{row, 1}
		offset := snapshot.offset(position, .utf16)!
		assert snapshot.position(offset, .utf16)! == position
	}
	assert before.content == original
	assert TextModel.lines(before)! == Snapshot.new(original)!.suffix
}

fn test_empty_lines_and_all_line_endings() {
	for content in ['', '\n', '\r', '\r\n', '\n\r', 'a\rb\nc\r\n'] {
		snapshot := Snapshot.new(content)!
		for line in 0 .. snapshot.line_count() {
			position := Position{line, 0}
			offset := snapshot.offset(position, .utf16)!
			assert snapshot.position(offset, .utf16)! == position
		}
	}
	assert Snapshot.new('')!.line_count() == 1
	assert Snapshot.new('a\rb\nc\r\n')!.line_count() == 4
}

fn test_positions_clamp_beyond_line_end_and_eof() {
	snapshot := Snapshot.new('ab\r\n中')!
	assert snapshot.offset(Position{0, 100}, .utf8)! == 2
	assert snapshot.offset(Position{1, 100}, .utf16)! == 7
	assert snapshot.offset(Position{100, 0}, .utf32)! == 7
}

fn test_invalid_offsets_and_split_scalars_are_rejected() {
	snapshot := Snapshot.new('😀\r\n')!
	for offset in [-1, 1, 2, 3, 5, 7] {
		if _ := snapshot.position(offset, .utf16) {
			assert false, offset.str()
		}
	}
	for position in [Position{-1, 0}, Position{0, -1}, Position{0, 1}] {
		if _ := snapshot.offset(position, .utf16) {
			assert false
		}
	}
	if _ := snapshot.offset(Position{0, 2}, .utf8) {
		assert false
	}
	if _ := Snapshot.new([u8(0xff)].bytestr()) {
		assert false
	}
}

fn test_sequential_edits_preserve_old_snapshots() {
	original := Snapshot.new('abc\r\ndef')!
	first := Edit{Range{Position{0, 1}, Position{0, 2}}, '😀\n中'}
	second := Edit{Range{Position{1, 1}, Position{1, 2}}, 'x'}
	mut updated_buffer := EditBuffer(original)
	updated_buffer = updated_buffer.apply([first, second], .utf16)!
	updated := updated_buffer.snapshot()
	assert original.content == 'abc\r\ndef'
	assert updated.content == 'a😀\n中x\r\ndef'
	assert TextModel.lines(updated)! == Snapshot.new(updated.content)!.suffix
}

fn test_reindex_handles_crlf_forming_and_splitting_at_edit_edges() {
	for content in ['a\rb\nc', 'a\r\nb\nc', '\n\r\n', 'abc', ''] {
		original := Snapshot.new(content)!
		for row in 0 .. original.line_count() { original.check_edge(row)! }
	}
}

fn test_source_validation_preserves_utf8_at_chunk_boundaries() {
	for value in 0 .. 65536 {
		content := [u8(value >> 8), u8(value)].bytestr()
		check_utf8(content, utf8.validate_str(content))
	}
	cases := {
		'':                 true
		'\x00\x7f':         true
		'\xc2\xa2':         true
		'\xe4\xb8\xad':     true
		'\xf0\x9f\x98\x80': true
		'\x80':             false
		'\xc0\x80':         false
		'\xed\xa0\x80':     false
		'\xf4\x90\x80\x80': false
		'\xe4\xb8':         false
		'\xff':             false
	}
	for content, expected in cases {
		for size in 4093 .. 4097 {
			check_utf8('a'.repeat(size) + content, expected)
		}
		check_utf8(content + 'a'.repeat(8192), expected)
	}
}

fn check_utf8(content string, valid bool) {
	source := Source.new(content) or {
		assert !valid
		return
	}
	assert valid
	assert source.content == content
}

fn test_no_op_and_full_replacement() {
	original := Snapshot.new('abc')!
	mut buffer := EditBuffer(original)
	buffer = buffer.apply([], .utf8)!
	assert voidptr(buffer.snapshot()) == voidptr(original)
	range := Range{Position{0, 1}, Position{0, 2}}
	for edit in [Edit{ text: 'abc' }, Edit{range, 'b'}] {
		buffer = buffer.apply([edit], .utf16)!
		assert voidptr(buffer.snapshot()) == voidptr(original)
	}
	buffer = buffer.apply([Edit{ text: '😀' }], .utf16)!
	assert buffer.snapshot().content == '😀'
}

fn test_invalid_edit_does_not_modify_source() {
	original := Snapshot.new('abc')!
	range := Range{Position{0, 2}, Position{0, 1}}
	if _ := EditBuffer(original).apply([Edit{range, 'x'}], .utf16) {
		assert false
	}
	assert original.content == 'abc'
}

fn test_change_boundaries_cover_empty_unicode_and_shared_regions() {
	before := ['', 'a', 'abc', 'abc', 'abc', 'αβ', 'abc']
	after := ['', 'b', 'ab', 'abcd', 'xbc', 'αγ', 'abc']
	expected := [
		Change{0, 0, 0},
		Change{0, 1, 1},
		Change{2, 3, 2},
		Change{3, 3, 4},
		Change{0, 1, 1},
		Change{3, 4, 4},
		Change{3, 3, 3},
	]
	for slot, input in before {
		assert Change.between(input, after[slot]) == expected[slot]
	}
	padding := 'abc中😀'.repeat(8192)
	left := padding + 'left' + padding
	right := padding + 'right' + padding
	assert Change.between(left, right) ==
		Change{padding.len, padding.len + 3, padding.len + 4}
}

fn test_text_changes_cover_whole_scalars_and_line_endings() {
	changes := {
		'αβ':     'αγ'
		'🌍🌏':   '🌍🌎'
		'a\r\nb': 'a\nb'
		'x\r\ny': 'x\ry'
	}
	for before, after in changes {
		snapshot := Snapshot.new(before)!
		change := Replacement.between(before, after, 0)!
		range := snapshot.range(change.start, change.end, .utf16)!
		edit := Edit{range, change.text}
		mut edited := EditBuffer(snapshot).apply([edit], .utf16)!
		assert edited.snapshot().content == after
	}
}

fn test_full_replacements_reuse_index_regions_without_splitting_scalars() {
	contents := [
		'',
		'a\rb\nc',
		'a\r\nb\nc',
		'\n\r\n',
		'αβ\n中😀',
		'αγ\n中😁',
		'long prefix\nkeep\nunchanged\nlast\r',
		'long prefix\nkeep\nchanged\nlast\r\n',
	]
	for before in contents {
		original := Snapshot.new(before)!
		original.check_replacements(contents)!
	}
	original := Snapshot.new('prefix\n中😀\nsuffix')!
	invalid := 'prefix\n' + [u8(0xf0), 0x9f, 0x98].bytestr() + '\nsuffix'
	if _ := EditBuffer(original).apply([Edit{ text: invalid }], .utf8) {
		assert false
	}
}

fn test_replacements_validate_changed_scalars_at_shared_byte_boundaries() {
	original := Snapshot.new('a中😀z')!
	buffer := EditBuffer(original)
	invalid := [
		[u8(`a`), 0xe4, 0xb8].bytestr(),
		[u8(`a`), 0xe4, 0xb8, 0xff].bytestr() + '😀z',
		'a中' + [u8(0x80), 0x9f, 0x98, 0x80].bytestr() + 'z',
		'a中' + [u8(0xf0), 0x9f].bytestr(),
		'a中😀z' + [u8(0x80)].bytestr(),
	]
	for content in invalid {
		if _ := buffer.apply([Edit{ text: content }], .utf8) {
			assert false, content.bytes().str()
		}
	}
}

fn test_byte_scans_preserve_boundaries_at_every_word_alignment() {
	for code in 0 .. 256 {
		verify_scan_byte(u8(code))
	}
}

fn verify_scan_byte(marker u8) {
	for offset in 0 .. 32 {
		mut bytes := 'a'.repeat(offset).bytes()
		bytes << marker
		bytes << 'z'.repeat(32).bytes()
		content := bytes.bytestr()
		rows := Source{content}.lines()
		expected := if marker in [`\r`, `\n`] { [0, offset + 1] } else { [0] }
		assert rows == expected
	}
}

fn test_cursor_ranges_agree_after_shrinking_and_growing() {
	contents := ['start\r\n中😀\rend\n'.repeat(320), '', '中\n\r\n😀', 'a\rb\r']
	mut snapshot := Snapshot.new('')!
	for content in contents {
		snapshot = snapshot.replaced(content)!
		fresh := Snapshot.new(content)!
		fresh.check_ranges(snapshot.cursor(.utf8))!
		fresh.check_ranges(snapshot.cursor(.utf16))!
		fresh.check_ranges(snapshot.cursor(.utf32))!
	}
}

fn (original &Snapshot) check_replacements(contents []string) ! {
	before := original.content
	for after in contents {
		mut buffer := EditBuffer(original)
		replacement := Edit{ text: after }
		buffer = buffer.apply([replacement], .utf16)!
		updated := buffer.snapshot()
		fresh := Snapshot.new(after)!
		assert updated.content == after
		assert TextModel.lines(updated)! == fresh.suffix
		assert original.content == before
	}
}

fn (s &Snapshot) check_edge(row int) ! {
	position := Position{row, 0}
	range := Range{position, position}
	for inserted in ['', '\r', '\n', '\r\n', '😀\n\n'] {
		edit := Edit{range, inserted}
		mut buffer := EditBuffer(s).apply([edit], .utf16)!
		updated := buffer.snapshot()
		fresh := Snapshot.new(updated.content)!
		assert TextModel.lines(updated)! == fresh.suffix
	}
}

fn (fresh &Snapshot) check_ranges(initial PositionCursor) ! {
	outside := Position{-1, -1}
	invalid := Range{outside, outside}
	mut cursor := initial
	for end in 0 .. fresh.content.len + 1 {
		expected := fresh.range(0, end, cursor.encoding) or { invalid }
		actual := cursor.range_at(0, end) or { invalid }
		assert actual == expected
	}
}

fn test_formatting_preserves_only_uniform_crlf() {
	output := 'a\r\nb\nc\rd'
	cases := {
		'one':            output
		'one\ntwo\n':     output
		'one\r\ntwo\n':   output
		'one\r\ntwo\r':   output
		'one\r\ntwo\r\n': 'a\r\nb\r\nc\rd'
	}
	for source, expected in cases {
		file := Snapshot.new(source)!
		edit := FormattedEdit.between(file, output)!
		actual := source[..edit.start] + edit.text + source[edit.end..]
		assert actual == expected
	}
}

fn test_formatting_trims_equal_rows_before_encoding_the_edit() {
	source := '前\r\n\r\n🌍🌏\r\n尾\r\n'
	file := Snapshot.new(source)!
	changed := FormattedEdit.between(file, '前\n\r\n🌍🌎\n尾\r\n')!
	range := file.range(changed.start, changed.end, .utf16)!
	assert range == Range{Position{2, 2}, Position{2, 4}}
	assert changed.text == '🌎'
	equal := FormattedEdit.between(file, '前\n\n🌍🌏\n尾\n')!
	assert equal.start == equal.end && equal.text == ''
}

fn test_replacements_require_ordered_character_boundaries() {
	source := '😀\r\nx'
	valid := Replacements([Replacement{0, 4, 'A'}, Replacement{4, 4, 'B'}])
	assert valid.apply(source)! == 'AB\r\nx'
	invalid := [
		Replacement{1, 4, ''},
		Replacement{4, 5, ''},
		Replacement{6, 8, ''},
	]
	for edit in invalid {
		batch := Replacements([edit])
		if _ := batch.apply(source) {
			assert false, edit.str()
		}
	}
	overlap := Replacements([Replacement{0, 6, ''}, Replacement{4, 6, ''}])
	if _ := overlap.apply(source) {
		assert false
	}
}
