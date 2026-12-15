module syntax

import math.bits

fn names_tree(count int, width int) &Tree {
	mut builder := Builder{}
	builder.reserve(count * 4)
	root := builder.start()
	for _ in 0 .. count {
		name := builder.start()
		builder.token(.identifier, width)
		builder.complete(name, .name)
	}
	builder.token(.eof, 0)
	builder.complete(root, .root)
	return builder.build('x'.repeat(count * width)) or { panic(err) }
}

fn test_replacement_shares_unaffected_storage_and_keeps_old_tree() {
	before := names_tree(1000, 1)
	fragment := names_tree(1, 2)
	mut items := before.root().children()
	items.next()?
	target := items.next()?
	replacement := fragment.root().lookup(.name)?
	region := Walk.single(target)
	after := region.replace('x'.repeat(1001), replacement)!
	assert before.root().end == 1000
	assert after.root().end == 1001
	original := before.primary.block
	assert after.primary.block.entries.data == original.entries.data
	assert after.primary.offset > 0
	mut current := after.root().children()
	assert current.next()?.end == 1
	assert current.next()?.end == 3
	assert current.next()?.end == 4
	assert after.len() == before.len()
}

fn test_segment_merge_preserves_shared_views_and_offsets() {
	prefix := names_tree(1, 1).primary
	suffix := names_tree(2, 1).primary
	mut parts := [prefix]
	suffix.slice(1, 3, mut parts)
	prior := unsafe { parts[..] }
	assert prior.data == parts.data
	suffix.slice(3, 5, mut parts)
	assert parts.len == 2
	assert parts[0] == prefix
	assert parts[1].offset == prefix.end
	assert parts[1].begin == 1
	assert parts[1].end == 5
	assert prior[1].end == 3
	assert prior[1].shared(parts[1])
}

fn test_appended_tokens_coalesce_without_copying_the_declaration_prefix() {
	mut tree := names_tree(1000, 1)
	before := tree
	mut builder := Builder{}
	builder.reserve(5)
	root := builder.start()
	builder.token(.line_comment, 2)
	builder.token(.whitespace, 1)
	builder.token(.eof, 0)
	builder.complete(root, .root)
	fragment := builder.build('//\n')!.root()
	for _ in 0 .. 128 {
		region := Walk{ tree: tree, index: tree.len() - 1, end: tree.len() }
		tree = region.replace(tree.source + '//\n', fragment)!
		assert tree.segments.len <= 1 + bits.len_64(u64(tree.len()))
		shared := before.primary.block.entries.data
		assert tree.primary.block.entries.data == shared
	}
	assert tree.len() == before.len() + 256
	assert tree.root().end == tree.source.len
	assert before.root().end == 1000
}

fn test_repeated_replacement_compacts_without_retaining_history() {
	mut tree := names_tree(128, 1)
	fragment := names_tree(1, 2)
	replacement := fragment.root().lookup(.name)?
	for slot in 0 .. 128 {
		index := 1 + slot * 2
		region := Walk{ tree: tree, index: index, end: index + 2 }
		tree = region.replace('x'.repeat(129 + slot), replacement)!
		tree.assert_storage_bound()
	}
	assert tree.root().same_syntax((names_tree(128, 2)).root())
}

fn (t &Tree) assert_storage_bound() {
	segments := if t.segments.len == 0 { [t.primary] } else { t.segments }
	mut blocks := map[voidptr]bool{}
	mut retained := 0
	for segment in segments {
		if segment.block.entries.data in blocks {
			continue
		}
		blocks[segment.block.entries.data] = true
		retained += segment.block.entries.cap
	}
	assert retained <= t.len() * 2
}

fn test_tail_replacement_preserves_exactly_one_eof_and_shared_prefix() {
	before := names_tree(100, 1)
	fragment := names_tree(3, 1)
	mut region := before.root().children()
	for _ in 0 .. 98 { region.next()? }
	after := region.replace('x'.repeat(101), fragment.root())!
	assert after.root().same_syntax((names_tree(101, 1)).root())
	assert before.root().same_syntax((names_tree(100, 1)).root())
	first := before.root().lookup(.name)?
	last := after.root().lookup(.name)?
	assert first.same_syntax(last)
	assert !first.same_syntax(names_tree(1, 2).root().lookup(.name)?)
	if _ := region.replace('x'.repeat(99), first) {
		assert false
	}
}

fn test_repeated_tail_replacement_bounds_retained_storage() {
	mut tree := names_tree(128, 1)
	original := tree
	fragments := [names_tree(1, 1), names_tree(2, 1)]
	for revision in 0 .. 1000 {
		mut region := tree.root().children()
		for _ in 0 .. 127 { region.next()? }
		variant := revision % 2
		source := 'x'.repeat(128 + variant)
		tree = region.replace(source, fragments[variant].root())!
		tree.assert_storage_bound()
		assert tree.root().same_syntax((names_tree(128 + variant, 1)).root())
	}
	assert original.root().same_syntax((names_tree(128, 1)).root())
}

fn test_shared_syntax_still_compares_text_and_segment_boundaries() {
	before := names_tree(100, 1)
	fragment := names_tree(1, 1)
	mut region := before.root().children()
	region.next()?
	replacement := fragment.root().lookup(.name)?
	middle := Walk.single(region.next()?)
	identical := middle.replace(before.source, replacement)!
	assert before.root().same_syntax(identical.root())
	changed := middle.replace('y' + before.source[1..], replacement)!
	left := before.root().lookup(.name)?
	right := changed.root().lookup(.name)?
	assert !left.same_syntax(right)
	assert !before.root().same_syntax(changed.root())
	mut suffix, end := identical.changed_children(before)
	assert end == 1
	assert suffix.next()?.start == end
	mut complete, first := changed.changed_children(before)
	assert first == 0
	assert complete.next()?.start == first
}

fn test_replacement_preserves_mixed_entry_storage_and_old_readers() {
	compact := names_tree(1000, 1)
	mut entries := compact.primary.block.entries.clone()
	entries[1] = u64(max_u8)
	block := Packed{
		entries:  entries
		overflow: [compact.entry(1)]
	}
	wide := Tree.from(block, compact.source)
	mut children := wide.root().children()
	children.next()?
	region := Walk.single(children.next()?)
	fragment := names_tree(1, 2).root().lookup(.name)?
	after := region.replace('x'.repeat(1001), fragment)!
	assert after.primary.block.overflow.len == 1
	assert after.segments.any(it.block.overflow.len == 0)
	assert wide.root().same_syntax(compact.root())
	assert wide.root().lookup(.name)?.contains(.name)
	mut decoded := []NativeEntry{cap: after.len()}
	for index in 0 .. after.len() {
		decoded << after.entry(index)
	}
	mut flattened := Packed{}
	for entry in decoded {
		flattened.append(entry)
	}
	flat := Tree.from(flattened, after.source)
	assert after.root().same_syntax(flat.root())
	assert after.root().contains(.name)
	assert !after.root().lookup(.name)?.contains(.root)
	assert flat.root().same_syntax(after.root())
}
