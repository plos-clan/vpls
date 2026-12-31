module parser

import modules.lexer
import modules.syntax { Completed, Marker }

@[flag]
enum ExprRules as u8 {
	line_sensitive
	control_head
	pattern
	fields
	sql
}

const line_expr = Expression{ rules: .line_sensitive }
const head_expr = Expression{ rules: line_expr.rules | .control_head }
const pattern_expr = Expression{ rules: head_expr.rules | .pattern }
const field_expr = Expression{ rules: line_expr.rules | .fields }
const sql_expr = Expression{ rules: .sql }

struct Expression {
	power Power
	rules ExprRules
}

fn (expr Expression) resume(mut state Parser) Dispatch {
	state.pending << ExpressionTail(expr)
	marker := state.builder.start()
	if state.declaration_start() && state.current() != .kw_type {
		state.report(.expected_expression, .eof)
		return state.complete(marker, .missing)
	}
	current := state.current()
	power := match current {
		.plus, .minus, .star, .power { Power.prefix }
		.logical_and, .bang, .bit_not { Power.prefix }
		.ampersand, .arrow { Power.address }
		.ellipsis { Power.lowest }
		.kw_spawn, .kw_go { Power.lowest }
		else { return expr.primary(mut state, marker) }
	}
	state.bump()
	kind := match current {
		.kw_spawn, .kw_go { syntax.Kind.launch_expression }
		.ellipsis { syntax.Kind.update_expression }
		else { syntax.Kind.prefix_expression }
	}
	operand := Expression{power, expr.rules}
	return state.wrap(Node{marker, kind}, operand)
}

fn (expr Expression) primary(mut state Parser, marker Marker) Dispatch {
	current := state.current()
	if state.contextual_call() || current == .kw_type {
		state.bump()
		return state.complete(marker, .name)
	}
	if state.sql_query() { return state.sql_start(marker) }
	if expr.rules.has(.pattern) && state.definite_type(state.cursor) {
		return state.wrap(Node{marker, .type_expression}, TypeMode.normal)
	}
	if current == .identifier && state.container_type() {
		return state.type_value(marker)
	}
	return match current {
		.dollar { state.comptime_start(Scoped{marker, Scope{}}) }
		.kw_mut { state.mutable_guard(marker) }
		.kw_asm { state.assembly(marker) }
		.left_brace { state.braced_expression(marker) }
		.question { state.type_value(marker) }
		.kw_struct, .kw_union { state.anonymous_value(marker) }
		.kw_if { state.if_expression(marker) }
		.kw_match { state.match_expression(marker) }
		.kw_lock, .kw_rlock { state.lock_expression(marker) }
		.kw_select { state.select_expression(marker) }
		.pipe, .logical_or { state.lambda_expression(marker) }
		.kw_sizeof, .kw_typeof { state.builtin_expression(marker) }
		.kw_isreftype, .kw_offsetof { state.builtin_expression(marker) }
		.kw_likely, .kw_unlikely { state.builtin_expression(marker) }
		.kw_dump { state.builtin_expression(marker) }
		.left_paren { state.group(marker) }
		else { state.atom(marker) }
	}
}

fn (expr Expression) construct(mut state Parser, left Completed) Dispatch {
	if expr.rules.has(.pattern) { return state.emit(left) }
	previous := left.kind
	if previous !in [.name, .member_expression, .bracket_application] {
		return state.emit(left)
	}
	control := expr.rules.has(.control_head)
	if control && !state.constructor_head(state.cursor) {
		return state.emit(left)
	}
	node := Node{state.builder.precede(left), .struct_expression}
	state.pending << ExpressionTail(expr)
	return state.construction(node)
}

fn (expr Expression) postfix(mut state Parser, left Completed) Dispatch {
	kind := state.current()
	if kind == .kw_or && u8(expr.power) > u8(Power.handler) {
		return state.emit(left)
	}
	match kind {
		.left_brace { return expr.construct(mut state, left) }
		.left_paren, .left_bracket, .gated_left_bracket {}
		.dot, .question, .bang, .increment, .decrement {}
		.kw_or {}
		else { return state.emit(left) }
	}
	marker := state.builder.precede(left)
	state.bump()
	state.pending << ExpressionTail(expr)
	if kind == .bang && left.kind == .array_literal {
		return state.complete(marker, .fixed_array_literal)
	}
	if kind in [.left_bracket, .gated_left_bracket] {
		mut index := syntax.Kind.index_expression
		if expr.rules.has(.pattern) { index = .bracket_application }
		return state.index_start(Node{marker, index})
	}
	return match kind {
		.dot { state.member(marker) }
		.left_paren { Sequence{ marker: marker, kind: .call_expression } }
		.kw_or { state.wrap(Node{marker, .or_expression}, statement_block) }
		else { state.complete(marker, .postfix_expression) }
	}
}

type ExpressionTail = Expression

fn (tail ExpressionTail) resume(mut state Parser) Dispatch {
	expr := Expression(tail)
	left := state.completed()
	rules := expr.rules
	if rules.has(.fields) && state.field_boundary() {
		return state.emit(left)
	}
	current := state.current()
	if rules.has(.sql) && state.sql_operation(expr) {
		return state.sql_operator(expr, left)
	}
	mut continued := current.continues_expression()
	if current == .left_paren && left.kind == .name {
		first := state.significant_after(state.cursor)
		next := state.significant_after(first)
		continued = state.input.kinds[next] == .colon
	}
	if state.line_break && current == .kw_or && state.peek() == .assign {
		return state.emit(left)
	}
	if rules.has(.line_sensitive) && state.line_break && !continued {
		return state.emit(left)
	}
	operator := state.operator(state.cursor)
	binding := Binding.infix(operator) or {
		return expr.postfix(mut state, left)
	}
	if u8(binding.left) < u8(expr.power) { return state.emit(left) }
	marker := state.builder.precede(left)
	state.bump()
	if current == .bang { state.bump() }
	kind := match operator {
		.arrow { syntax.Kind.send_expression }
		.kw_is { syntax.Kind.type_test_expression }
		.kw_as { syntax.Kind.cast_expression }
		else { syntax.Kind.binary_expression }
	}
	node := Node{marker, kind}
	state.pending << ExpressionTail(expr)
	state.pending << node
	if operator in [.kw_is, .kw_as] { return TypeMode.normal }
	operand := Expression{binding.right, rules}
	if operator == .kw_in {
		bound := Expression{Power.sum, rules}
		state.pending << RangeTail{bound, .comparison}
	}
	return operand
}

enum RangeMode {
	comparison
	iterator
	pattern
}

struct RangeTail {
	operand Expression
	mode    RangeMode
}

fn (tail RangeTail) resume(mut state Parser) Dispatch {
	kind := state.current()
	ellipsis := kind == .ellipsis && tail.mode != .comparison
	if state.line_break { return state.advance() }
	if kind != .range && !ellipsis { return state.advance() }
	pattern := tail.mode == .pattern
	expected := if pattern { lexer.Kind.ellipsis } else { .range }
	if kind != expected { state.report(.unexpected_token, expected) }
	marker := state.builder.precede(state.completed())
	state.bump()
	return state.wrap(Node{marker, .range_expression}, tail.operand)
}

fn (mut p Parser) mutable_guard(marker Marker) Dispatch {
	if p.peek() != .identifier { return p.atom(marker) }
	operator := p.significant_after(p.next)
	if p.input.kinds[operator] != .kw_is { return p.atom(marker) }
	p.bump()
	return p.wrap(Node{marker, .guard_binding}, Expression{ power: .prefix })
}

fn (mut p Parser) atom(marker Marker) Dispatch {
	kind := match p.current() {
		.identifier, .kw_shared, .kw_module { syntax.Kind.name }
		.number, .character, .raw_string { syntax.Kind.literal }
		.kw_true, .kw_false, .kw_none, .kw_nil { syntax.Kind.literal }
		.left_bracket { syntax.Kind.array_initializer }
		.string_start { syntax.Kind.string_expression }
		.kw_unsafe { syntax.Kind.unsafe_expression }
		.kw_fn { syntax.Kind.function_expression }
		.dot { syntax.Kind.member_expression }
		else { return p.recover(marker, .expected_expression) }
	}
	p.bump()
	return match kind {
		.member_expression { p.member(marker) }
		.function_expression { p.function_expression(marker) }
		.array_initializer { Sequence{ marker: marker, kind: kind } }
		.unsafe_expression { p.wrap(Node{marker, kind}, statement_block) }
		.string_expression { p.string_parts(marker) }
		else { p.complete(marker, kind) }
	}
}

fn (mut p Parser) group(marker Marker) Dispatch {
	p.bump()
	node := Node{marker, .group_expression}
	return p.then(Expression{}, node, Parser.delimiter_end)
}

fn (mut p Parser) field_boundary() bool {
	if p.current().is_keyword() && p.peek() == .colon { return true }
	if !p.line_break || p.current() != .dot { return false }
	name := p.significant_after(p.cursor)
	next := p.significant_after(name)
	return p.input.kinds[next] == .colon
}

fn (mut p Parser) member(marker Marker) Dispatch {
	comptime := p.current() == .dollar
	node := Node{
		marker: marker
		kind:   if comptime { .comptime_member } else { .member_expression }
	}
	if comptime { p.bump() }
	if comptime && p.take(.left_paren) {
		selector := Expression{}
		return p.then(selector, node, Parser.delimiter_end)
	}
	if comptime {
		name := p.builder.start()
		p.expect(.identifier)
		p.builder.complete(name, .name)
		return node.resume(mut p)
	}
	p.expect_word()
	return node.resume(mut p)
}
