module text

import modules.testkit.text { TextModel }

fn test_edit_buffer_defers_text_and_preserves_published_snapshots() {
	for encoding in [Encoding.utf8, .utf16, .utf32] {
		check_buffer_edits(encoding)!
	}
}

fn check_buffer_edits(encoding Encoding) ! {
	original := Snapshot.new('alpha\r\n中文😀\r\nomega\n')!
	mut expected := Snapshot.new(original.content)!
	mut buffer := EditBuffer(original)
	forms := ['\n', '😀', '\r', '中\nnext', '', '\r\n']
	for step, inserted in forms {
		line := step % expected.line_count()
		start := Position{line, 0}
		end := Position{int_min(line + 1, expected.line_count()), 0}
		range := Range{start, end}
		edit := Edit{range, inserted}
		start_offset := expected.offset(range.start, encoding)!
		end_offset := expected.offset(range.end, encoding)!
		content := expected.content[..start_offset] + inserted +
			expected.content[end_offset..]
		expected = Snapshot.new(content)!
		buffer = buffer.apply([edit], encoding)!
		assert buffer is PieceText
	}
	current := buffer.snapshot()
	cold := Snapshot.new(expected.content)!
	assert current.content == expected.content
	assert TextModel.lines(current)! == cold.suffix
	assert original.content == 'alpha\r\n中文😀\r\nomega\n'
	assert voidptr(buffer.snapshot()) == voidptr(current)
	full := Edit{ text: current.content }
	buffer = buffer.apply([full], encoding)!
	assert voidptr(buffer.snapshot()) == voidptr(current)
}

fn test_edit_buffer_discards_failed_batches_and_large_removed_storage() {
	original := Snapshot.new('large\n'.repeat(100000))!
	mut buffer := EditBuffer(original)
	removed := Range{Position{}, Position{99999, 0}}
	buffer = buffer.apply([Edit{removed, ''}], .utf16)!
	assert buffer is &Snapshot
	small := buffer.snapshot()
	assert small.content == 'large\n'
	first := Edit{Range{Position{}, Position{}}, '😀'}
	invalid := Edit{Range{Position{0, 1}, Position{0, 1}}, 'x'}
	if _ := buffer.apply([first, invalid], .utf16) {
		assert false
	}
	assert voidptr(buffer.snapshot()) == voidptr(small)
	assert small.content == 'large\n'
}

fn test_edit_buffer_bounds_piece_growth_during_long_bursts() {
	original := Snapshot.new('line\n'.repeat(1000))!
	mut buffer := EditBuffer(original)
	mut line := 1000
	for _ in 0 .. 1000 {
		end := Position{line, 0}
		edit := Edit{Range{end, end}, 'tail\n'}
		buffer = buffer.apply([edit], .utf16)!
		line++
	}
	assert (buffer as PieceText).len < 32
	final := buffer.snapshot()
	expected := original.content + 'tail\n'.repeat(1000)
	assert final.content == expected
	assert TextModel.lines(final)! == Snapshot.new(expected)!.suffix
	assert original.content == 'line\n'.repeat(1000)
}

fn test_deferred_middle_edits_preserve_old_outputs_and_failed_transactions() {
	original := Snapshot.new('first\r\n中文😀\r\nlast\n')!
	mut buffer := EditBuffer(original)
	mut expected := Snapshot.new(original.content)!
	forms := ['😀', '\r\n', '中', '\r', '\n', 'x']
	for step in 0 .. 1200 {
		point := Position{1, 0}
		edit := Edit{Range{point, point}, forms[step % forms.len]}
		buffer = buffer.apply([edit], .utf16)!
		offset := expected.offset(point, .utf16)!
		prefix := expected.content[..offset] + edit.text
		content := prefix + expected.content[offset..]
		expected = Snapshot.new(content)!
	}
	assert buffer is PieceText
	before := EditBuffer(buffer)
	insert := Edit{Range{Position{}, Position{}}, '😀'}
	inside := Position{0, 1}
	invalid := Edit{Range{inside, inside}, 'broken'}
	if _ := buffer.apply([insert, invalid], .utf16) {
		assert false
	}
	assert EditBuffer(buffer) == before
	assert buffer.snapshot().content == expected.content
	assert TextModel.lines(buffer.snapshot())! == expected.suffix
	assert original.content == 'first\r\n中文😀\r\nlast\n'
}

fn test_repeated_shrinking_drops_obsolete_input_owners() {
	retained := Snapshot.new('old\n'.repeat(10000))!
	mut buffer := EditBuffer(retained)
	mut end := Position{10000, 0}
	large := 'new\n'.repeat(10000)
	for _ in 0 .. 32 {
		remove := Edit{Range{Position{}, end}, 'small\n'}
		buffer = buffer.apply([remove], .utf16)!
		assert buffer.snapshot().content == 'small\n'
		insert := Edit{Range{Position{}, Position{}}, large}
		buffer = buffer.apply([insert], .utf16)!
		end = Position{10001, 0}
	}
	assert buffer.snapshot().content == large + 'small\n'
	assert retained.content == 'old\n'.repeat(10000)
}

fn test_full_replacement_does_not_materialize_discarded_pending_input() {
	original := Snapshot.new('old\n'.repeat(10000))!
	mut buffer := EditBuffer(original)
	range := Range{Position{}, Position{}}
	insert := Edit{range, 'prefix\n'}
	buffer = buffer.apply([insert], .utf16)!
	mut previous := EditBuffer(buffer)
	assert previous is PieceText
	content := 'prefix\n' + original.content
	identical := Edit{ text: content }
	unchanged := buffer.apply([identical], .utf16)!
	assert unchanged == buffer
	assert unchanged is PieceText
	invalid := Edit{ text: [u8(0xff)].bytestr() }
	if _ := buffer.apply([invalid], .utf16) {
		assert false
	}
	assert EditBuffer(buffer) == EditBuffer(previous)
	buffer = buffer.apply([Edit{ text: 'replacement\n' }], .utf16)!
	assert previous is PieceText
	assert buffer.snapshot().content == 'replacement\n'
	assert previous.snapshot().content == content
	assert original.content == 'old\n'.repeat(10000)
}

fn test_equal_line_layout_reuses_storage_without_reusing_character_positions() {
	original := Snapshot.new('head\n中文😀\nlast\n')!
	mut buffer := EditBuffer(original)
	edit := Edit{ text: 'head\nééé😁\nlast\n' }
	buffer = buffer.apply([edit], .utf16)!
	current := buffer.snapshot()
	cold := Snapshot.new(edit.text)!
	assert TextModel.lines(current)! == original.suffix
	assert TextModel.lines(current)! == cold.suffix
	assert original.position(15, .utf16)! == Position{1, 4}
	assert current.position(15, .utf16)! == Position{1, 5}
	assert current.position(15, .utf32)! == Position{1, 4}
	assert original.content == 'head\n中文😀\nlast\n'
}

fn test_line_layout_changes_preserve_cold_index_equivalence() {
	forms := ['ab', 'é', '\r\n', '\n\r', '\n\n', '\r\r']
	for before in forms {
		original := Snapshot.new('prefix' + before + 'suffix\n')!
		verify_line_layout_replacements(original, forms)!
	}
}

fn verify_line_layout_replacements(original &Snapshot, forms []string) ! {
	buffer := EditBuffer(original)
	for form in forms {
		content := 'prefix' + form + 'suffix\n'
		mut current := buffer.apply([Edit{ text: content }], .utf16)!
		cold := Snapshot.new(content)!
		assert TextModel.lines(current.snapshot())! == cold.suffix
	}
}

fn test_published_tail_edits_branch_from_the_same_line_index() {
	base := Snapshot.new('base\r\n'.repeat(256))!
	mut current := EditBuffer(base)
	for i in 0 .. 600 {
		end := Position{256 + i, 0}
		current = current.apply([Edit{Range{end, end}, '中\n'}], .utf16)!
		snapshot := current.snapshot()
		assert snapshot.line(256 + i + 1) == snapshot.content.len
	}
	assert TextModel.lines(base)! == base.suffix
	prior := current.snapshot()
	offset := Position{2, 0}
	change := Edit{Range{offset, offset}, '\r'}
	mut branch := current.apply([change], .utf8)!
	edited := branch.snapshot()
	assert TextModel.lines(edited)! == Snapshot.new(edited.content)!.suffix
	assert TextModel.lines(prior)! == Snapshot.new(prior.content)!.suffix
}
