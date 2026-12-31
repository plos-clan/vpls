module parser

import modules.lexer { Lexed }
import modules.syntax { Kind }

@[noinit]
struct TokenCursor {
mut:
	input  &Lexed @[required]
	cursor int
	next   int
	pairs  map[int]int
	opens  []int
}

fn (p &TokenCursor) current() lexer.Kind {
	return p.input.kinds[p.cursor]
}

fn (mut p TokenCursor) paired(index int, virtual ?lexer.Kind) int {
	if end := p.pairs[index] { return end }
	kinds := p.input.kinds
	opening := virtual or { kinds[index] }
	close := opening.closer() or { panic('expected an opening token') }
	eof := kinds.len - 1
	p.opens.clear()
	p.opens << index
	for slot := index + 1; slot < eof; slot++ {
		if p.input.control.checkpoint(slot) { return eof }
		kind := kinds[slot]
		if kind == close { p.pairs[p.opens.pop()] = slot }
		if p.opens.len == 0 { return slot }
		bracket := close == .right_bracket && kind.is_bracket()
		if kind != opening && !bracket { continue }
		if end := p.pairs[slot] { slot = end } else { p.opens << slot }
	}
	for open in p.opens { p.pairs[open] = eof }
	return eof
}

fn (p &TokenCursor) significant_after(index int) int {
	mut next := int_min(index + 1, p.input.kinds.len - 1)
	mut kind := p.input.kinds[next]
	for kind.is_trivia() {
		next++
		kind = p.input.kinds[next]
	}
	return next
}

fn (p &TokenCursor) operator(index int) lexer.Kind {
	kind := p.input.kinds[index]
	if kind != .bang { return kind }
	next := p.input.kinds[index + 1]
	return if next in [.kw_in, .kw_is] { next } else { kind }
}

fn (mut p TokenCursor) peek() lexer.Kind {
	if p.next <= p.cursor { p.next = p.significant_after(p.cursor) }
	return p.input.kinds[p.next]
}

fn (mut p TokenCursor) named_argument() bool {
	word := p.current().is_word()
	return word && p.peek() == .colon
}

fn (mut p TokenCursor) declaration_start() bool {
	kind := p.current()
	if kind == .kw_module {
		next := p.next_on_line(p.cursor) or { return false }
		return next == .identifier
	}
	return match kind {
		.attribute_start { true }
		.kw_import, .kw_const, .kw_type, .kw_pub { true }
		.kw_enum, .kw_interface, .kw_global { true }
		.kw_struct, .kw_union { p.peek() != .left_brace }
		.kw_fn { p.peek() == .identifier }
		else { false }
	}
}

fn (p &TokenCursor) word(index int) string {
	if p.input.kinds[index] != .identifier { return '' }
	token := p.input.token(index)
	return p.input.source.substr_unsafe(token.start, token.end)
}

fn (p &TokenCursor) next_on_line(index int) ?lexer.Kind {
	if index + 1 >= p.input.kinds.len { return none }
	next := p.significant_after(index)
	kind := p.input.kinds[next]
	start := p.input.token(index).end
	end := p.input.token(next).start
	gap := p.input.source.substr_unsafe(start, end)
	return if gap.contains_any('\r\n') { none } else { kind }
}

fn (mut p TokenCursor) block_boundary() bool {
	kind := p.current()
	if kind == .kw_type { return false }
	if kind in [.right_brace, .kw_else, .eof] { return true }
	local_kind := kind in [.kw_struct, .kw_union, .kw_enum]
	local_type := local_kind && p.peek() == .identifier
	return p.declaration_start() && !local_type
}

fn (mut p TokenCursor) attributes_end() int {
	mut index := p.cursor
	for p.input.kinds[index] == .attribute_start {
		end := p.paired(index)
		index = p.significant_after(end)
	}
	return index
}

fn (mut p TokenCursor) outer_attributes() bool {
	if p.current() != .attribute_start { return false }
	index := p.attributes_end()
	match p.input.kinds[index] {
		.kw_type, .kw_module, .kw_const {}
		.kw_fn, .kw_struct, .kw_union, .kw_enum, .kw_interface { return true }
		.kw_global, .kw_import, .kw_pub { return true }
		else { return false }
	}
	name := p.significant_after(index)
	next := p.significant_after(name)
	return p.input.kinds[next] == .assign
}

fn (mut p TokenCursor) generic_before_literal() bool {
	end := p.paired(p.cursor)
	next := p.significant_after(end)
	if p.input.kinds[next] != .left_brace {
		return p.input.kinds[next] in [.left_bracket, .left_paren]
	}
	first := p.significant_after(next)
	if p.input.kinds[first] == .right_brace { return true }
	return p.constructor_head(next)
}

fn (p &TokenCursor) type_head(index int) Kind {
	return match p.word(index) {
		'map' { Kind.map_type }
		'chan' { Kind.channel_type }
		'thread' { Kind.thread_type }
		else { Kind.named_type }
	}
}

fn (mut p TokenCursor) definite_type(index int) bool {
	current := p.input.kinds[index]
	if current == .kw_shared {
		next := p.significant_after(index)
		if p.input.kinds[next] in [.ampersand, .logical_and] { return false }
		return next > index + 1 && p.type_operand_at(next)
	}
	return match current {
		.question, .kw_fn, .caret, .kw_atomic { true }
		.left_bracket { p.type_operand_at(index) }
		.identifier { p.type_head(index) != .named_type }
		else { false }
	}
}

fn (mut p TokenCursor) type_operand_at(index int) bool {
	mut next := index
	for {
		kind := p.input.kinds[next]
		prefix := kind in [.bang, .question, .ampersand, .logical_and]
		if !prefix && kind != .left_bracket { break }
		if !prefix { next = p.paired(next) }
		if !prefix && p.next_on_line(next) == none { return false }
		next = p.significant_after(next)
	}
	return match p.input.kinds[next] {
		.identifier, .kw_fn, .kw_shared, .kw_atomic, .kw_mut { true }
		.kw_struct, .kw_union, .left_paren, .kw_typeof, .caret { true }
		else { false }
	}
}

fn (mut p TokenCursor) constructor_head(open int) bool {
	first := p.significant_after(open)
	kind := p.input.kinds[first]
	if kind == .ellipsis { return true }
	next := p.significant_after(first)
	if kind.is_word() && p.input.kinds[next] == .colon {
		value := p.significant_after(next)
		return p.input.kinds[value] != .kw_for
	}
	attached := !p.input.kinds[open - 1].is_trivia()
	if !attached && kind != .right_brace { return false }
	end := if kind == .right_brace { first } else { p.paired(open) }
	following := p.significant_after(end)
	after := p.input.kinds[following]
	binding := Binding.infix(p.operator(following))
	if after in [.left_brace, .dot] || binding != none {
		return attached || p.next_on_line(end) != none
	}
	postfix := after in [.left_bracket, .gated_left_bracket, .bang, .question]
	return attached && postfix && following == end + 1
}

fn (mut p TokenCursor) map_literal_start() bool {
	kind := p.peek()
	if kind in [.string_start, .raw_string, .number, .dot] {
		return true
	}
	mut i := p.next
	for {
		at := p.significant_after(i)
		op := p.input.kinds[at]
		if op == .colon { return true }
		if op !in [.dot, .left_paren, .left_bracket] { return false }
		i = if op == .dot { p.significant_after(at) } else { p.paired(at) }
	}
	return false
}

fn (mut p TokenCursor) contextual_call() bool {
	if p.current() !in [.kw_select, .kw_lock, .kw_rlock, .kw_match] {
		return false
	}
	next := p.peek()
	if next !in [.left_bracket, .left_paren] { return false }
	end := p.paired(p.next)
	following := p.significant_after(end)
	kind := p.input.kinds[following]
	return match next {
		.left_bracket { kind == .left_paren }
		else { kind != .left_brace }
	}
}

fn (mut p TokenCursor) body_boundary() bool {
	return match p.current() {
		.kw_else, .kw_asm, .kw_struct, .kw_union, .kw_fn { true }
		.kw_or { p.peek() != .left_brace }
		else { p.declaration_start() }
	}
}

fn (mut p TokenCursor) body_end() ?int {
	mut scan := *p
	p.opens.clear()
	kinds := p.input.kinds
	for slot in p.cursor .. kinds.len {
		if p.input.control.checkpoint(slot) { return none }
		kind := kinds[slot]
		if kind == .right_brace && p.opens.len == 0 { return slot }
		scan.cursor = slot
		if kind.is_keyword() && scan.body_boundary() { return none }
		if kind == .attribute_start { return none }
		if kind == .identifier && scan.sql_query() { return none }
		opening := kind in [.left_brace, .left_paren] || kind.is_bracket()
		if opening { p.opens << slot }
		closing := kind in [.right_brace, .right_paren, .right_bracket]
		if !closing { continue }
		if p.opens.len == 0 { return none }
		open := kinds[p.opens.pop()]
		if open.closer()? != kind { return none }
	}
	return none
}

fn (mut p TokenCursor) sql_query() bool {
	return p.word(p.cursor) == 'sql' && p.peek() == .identifier
}

fn (mut p TokenCursor) container_type() bool {
	return match p.type_head(p.cursor) {
		.map_type { p.peek() == .left_bracket }
		.channel_type { p.peek() != .left_paren }
		else { false }
	}
}

fn (p &TokenCursor) sql_operation(expr Expression) bool {
	mut index := p.cursor
	if p.current() == .bang { index = p.significant_after(index) }
	pattern := p.word(index) in ['like', 'ilike']
	matched := pattern || p.input.kinds[index] == .kw_is
	return matched && u8(expr.power) <= u8(Power.comparison)
}

fn (mut p TokenCursor) attribute_boundary(kind Kind) bool {
	args := kind == .attribute_arguments
	current := p.current()
	keyword := !args && current.is_keyword()
	named := keyword && p.peek() in [
		.colon,
		.semicolon,
		.right_bracket,
		.left_paren,
	]
	if named { return false }
	return match current {
		.eof { true }
		.right_bracket, .right_paren { true }
		.left_brace, .right_brace { true }
		.string_end, .interpolation_end { true }
		.semicolon, .colon, .range { args }
		.kw_else, .kw_or { args }
		else { p.declaration_start() }
	}
}

fn (mut p TokenCursor) global_boundary() bool {
	match p.current() {
		.right_paren, .right_brace, .right_bracket, .eof { return true }
		.kw_pub, .kw_const {}
		.attribute_start { return p.outer_attributes() }
		else { return p.declaration_start() }
	}
	return match p.peek() {
		.kw_module, .kw_import, .kw_type, .kw_global { true }
		.kw_fn, .kw_struct, .kw_union, .kw_enum, .kw_interface { true }
		else { false }
	}
}

fn (mut p TokenCursor) member_form(owner Kind) MemberForm {
	next := p.peek()
	if next in [.dot, .assign] { return .embedded }
	method := owner == .interface_declaration
	if next == .left_paren && method { return .method }
	if next != .left_bracket { return .field }
	end := p.paired(p.next)
	after := p.next_on_line(end) or { lexer.Kind.eof }
	if after == .left_paren && method { return .method }
	if after == .eof || !p.type_operand_at(p.next) { return .embedded }
	return .field
}

fn (mut p TokenCursor) inline_field_access() bool {
	if p.current() !in [.kw_pub, .kw_mut] { return false }
	next := p.peek()
	if next in [.kw_mut, .attribute_start] { return true }
	if !next.is_word() { return false }
	after := p.next_on_line(p.next) or { return false }
	if after == .left_bracket {
		bracket := p.significant_after(p.next)
		return p.word(p.next) != 'map' && p.type_operand_at(bracket)
	}
	return match after {
		.dot, .assign, .attribute_start { false }
		.eof, .semicolon, .right_brace { false }
		else { true }
	}
}

fn (mut p TokenCursor) member_boundary(owner Kind) bool {
	current := p.current()
	if current == .attribute_start { return p.outer_attributes() }
	if current in [.kw_type, .kw_module, .kw_const] { return false }
	if current == .kw_pub {
		if p.peek() == .attribute_start { return false }
		mut next := *p
		next.cursor = p.next
		return next.declaration_start()
	}
	if !current.is_keyword() { return false }
	named := p.peek() == .identifier
	if !named && owner != .enum_declaration {
		return p.declaration_start()
	}
	index := if named { p.next } else { p.cursor }
	after := p.next_on_line(index) or { lexer.Kind.eof }
	return match after {
		.eof, .assign, .attribute_start, .semicolon, .right_brace { false }
		else { p.declaration_start() }
	}
}

fn (mut p TokenCursor) parameter_type_follows() bool {
	if !p.type_start() { return false }
	return p.current() != .left_bracket || p.type_operand_at(p.cursor)
}

fn (p &TokenCursor) type_start() bool {
	return match p.current() {
		.identifier, .ampersand, .logical_and { true }
		.question, .bang, .caret, .ellipsis { true }
		.left_bracket, .left_paren, .kw_fn, .kw_typeof { true }
		.kw_shared, .kw_atomic, .kw_mut, .kw_nil, .kw_none { true }
		.kw_struct, .kw_union { true }
		else { false }
	}
}

fn (mut p TokenCursor) binding_boundary(closure bool) bool {
	return match p.current() {
		.left_brace, .right_brace, .right_paren, .right_bracket { true }
		.string_end, .interpolation_end, .eof, .semicolon, .kw_else { true }
		.left_paren, .colon, .kw_or { closure }
		.pipe { !closure }
		else { p.declaration_start() }
	}
}
