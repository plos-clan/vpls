module ast

import modules.lexer { Identifier }
import modules.sequence { SortedStrings, sort_unique }
import modules.syntax { Element, Walk }
import modules.task { Control }

@[noinit]
pub struct FieldArgument {
pub:
	record     int
	positional ?int
}

@[noinit]
pub struct FieldSlot {
pub:
	owner    int
	used     SortedStrings
	argument ?FieldArgument
}

@[noinit]
pub struct TokenCursor {
pub:
	token  Element
	offset int
}

pub fn TokenCursor.at(root Element, offset int) ?TokenCursor {
	mut tokens := root.walk()
	tokens.skip_before(offset - 1)
	token := tokens.seek(.token)?
	if offset < token.start || offset > token.end { return none }
	left := TokenCursor{token, offset}
	if offset != token.end || offset == root.end { return left }
	if token.token.is_word() || token.token == .line_comment { return left }
	right := tokens.seek(.token) or { return left }
	if right.token.is_word() { return TokenCursor{right, offset} }
	return match token.token {
		.whitespace, .dot, .colon, .left_brace, .right_brace { left }
		else { TokenCursor{right, offset} }
	}
}

pub fn (c TokenCursor) prefix() string {
	if !c.token.token.is_word() { return '' }
	source := c.token.tree.source
	return Identifier.unescape(source.substr_unsafe(c.token.start, c.offset))
}

pub fn (c TokenCursor) fields(node Element,
	control Control) ?FieldSlot {
	if call := Call.inside(node, c.offset) {
		name := call.callee.name()?
		arg := c.argument_key(call)?
		used := c.labels(call.arguments, control)?
		return FieldSlot{name.start, used, arg}
	}
	if node.kind != .struct_expression { return none }
	mut parts := node.children()
	head := parts.node()?
	fields := parts.seek(.construction_body)?
	if c.offset <= fields.start { return none }
	if c.offset > fields.trimmed_end() { return none }
	mut entries := fields.children()
	entry := entries.enclosing(c.token.start, c.token.end)?
	if !c.field_key(entry) { return none }
	name := NominalHead.cast(head)?.path.terminal()
	used := c.labels(fields.children(), control)?
	return FieldSlot{name.start, used, none}
}

fn (c TokenCursor) labels(children Walk, control Control) ?SortedStrings {
	mut entries := children
	prefix := c.prefix()
	mut used := SortedStrings{}
	for i := 0; ; i++ {
		if control.checkpoint(i) { return none }
		child := entries.seek(.field_initializer) or { break }
		if child.start == c.token.start && c.token.token.is_word() { continue }
		label := child.children().first_token()?
		if !label.token.is_word() { continue }
		name := label.borrowed_text()
		if Identifier.unescape(name).starts_with(prefix) { used << name }
	}
	sort_unique(mut used)
	return used
}

fn (c TokenCursor) argument_key(call Call) ?FieldArgument {
	index := call.record or { call.argument }
	entry := call.entry or { return FieldArgument{index, call.count} }
	if entry.kind == .name {
		if entry.start != c.token.start { return none }
		if !c.token.token.is_word() { return none }
		return FieldArgument{index, call.argument}
	}
	if entry.kind != .field_initializer { return none }
	if c.offset != entry.start && !c.field_key(entry) { return none }
	return FieldArgument{ record: index }
}

fn (c TokenCursor) field_key(entry Element) bool {
	if entry.kind == .token { return true }
	if field := KeyValue.read(entry, .field_initializer) {
		if c.token.start == field.key.start { return true }
		if field.value.kind == .missing { return false }
	} else if c.token.start == entry.start {
		if entry.kind != .field_initializer { return false }
		if c.token.token == .colon { return c.offset == entry.start }
		value := entry.children().only_node() or { return false }
		return value.kind == .name && c.token.token.is_word()
	}
	end := entry.trimmed_end()
	if c.offset <= end { return false }
	gap := entry.tree.source.substr_unsafe(end, c.offset)
	return gap.contains_any('\r\n')
}
