module parser

import modules.lexer { Lexed }
import modules.syntax { Completed, Kind, Marker, Builder, TreeOutput }

type Rule[T] = fn (mut Parser, T) Dispatch

struct Finished {}

struct Entry {
	resume fn (mut Parser) Dispatch @[required]
}

struct Invocation[T] {
	state T       @[required]
	run   Rule[T] @[required]
}

fn (call Invocation[T]) resume(mut state Parser) Dispatch {
	return call.run(mut state, call.state)
}

struct Node {
	marker Marker @[required]
	kind   syntax.Kind
}

fn (node Node) resume(mut state Parser) Dispatch {
	return state.complete(node.marker, node.kind)
}

type Dispatch = AsmGroup
	| AttributePlacement
	| Entry
	| Expression
	| ExpressionTail
	| Finished
	| FunctionName
	| SqlClause
	| Invocation[syntax.Marker]
	| Invocation[Node]
	| Invocation[Scope]
	| Invocation[Scoped]
	| ListStart
	| Node
	| RangeTail
	| Sequence
	| Series
	| SeriesTail
	| Statement
	| TypeMode
	| TypeOperand

fn (d Dispatch) execute(mut state Parser) Dispatch {
	return match d {
		Finished { d }
		Entry { d.resume(mut state) }
		SqlClause { d.resume(mut state) }
		Expression, ExpressionTail, RangeTail { d.resume(mut state) }
		Series, SeriesTail, ListStart, Sequence { d.resume(mut state) }
		TypeMode, TypeOperand, FunctionName { d.resume(mut state) }
		Node, AsmGroup, AttributePlacement, Statement {
			d.resume(mut state)
		}
		Invocation[syntax.Marker], Invocation[Node],
		Invocation[Scope], Invocation[Scoped] {
			d.resume(mut state)
		}
	}
}

struct Parser {
	TokenCursor = TokenCursor{ input: lexer.empty_input }
mut:
	entry       EntryPoint
	builder     Builder
	result      ?Completed
	pending     []Dispatch
	diagnostics []Diagnostic
	line_break  bool
}

fn (mut p Parser) parse[T](input &Lexed) !T {
	$if T is Diagnostics {
		return p.recognize(input, .discard)
	} $else {
		issues := p.recognize(input, .record)!
		tree := p.builder.build(input.source)!
		return &Parse{issues, p.entry, tree}
	}
}

fn (mut p Parser) recognize(input &Lexed, output TreeOutput) !Diagnostics {
	input.control.poll(0)!
	p.reset(input, output)
	root, first := p.begin()
	p.drive(first)
	input.control.poll(0)!
	if p.current() != .eof {
		p.report(.unexpected_token, .eof)
		remainder := p.builder.start()
		for p.current() != .eof { p.bump() }
		p.builder.complete(remainder, .error)
	}
	input.control.poll(0)!
	p.builder.token(.eof, 0)
	p.builder.complete(root, .root)
	issues := p.diagnostics[..p.diagnostics.len].clone()
	return Diagnostics{input.diagnostics, issues}
}

fn (mut p Parser) begin() (Marker, Dispatch) {
	root := p.builder.start()
	p.trivia()
	file := Sequence{ marker: root, kind: .root }
	first := match p.entry {
		.file, .declarations { Dispatch(file) }
		.expression { Expression{} }
		.type_expression { TypeMode.normal }
	}
	return root, first
}

fn (mut p Parser) reset(input &Lexed, output TreeOutput) {
	p.TokenCursor = TokenCursor{ input: input }
	p.result = none
	p.line_break = false
	p.builder.reset(output)
	if p.entry != .declarations { p.builder.reserve(input.kinds.len * 2) }
	p.pending.clear()
	p.diagnostics.clear()
}

fn (w &Parser) capacity() uint {
	tasks := uint(w.pending.cap) * sizeof(Dispatch)
	issues := uint(w.diagnostics.cap) * sizeof(Diagnostic)
	return w.builder.capacity() + tasks + issues
}

fn (mut p Parser) drive(first Dispatch) {
	mut next := first
	mut steps := 0
	for next !is Finished {
		if p.input.control.checkpoint(steps) { return }
		steps++
		next = next.execute(mut p)
	}
	if p.input.control.checkpoint(0) { return }
	assert p.pending.len == 0
}

fn (mut p Parser) advance() Dispatch {
	if p.pending.len == 0 { return Finished{} }
	return p.pending.pop()
}

fn (mut p Parser) wait[T](state T, resume Rule[T]) {
	next := Invocation[T]{state, resume}
	p.pending << next
}

fn (mut p Parser) then[T](entry Dispatch,
	parent T, resume Rule[T]) Dispatch {
	p.wait(parent, resume)
	return entry
}

fn (mut p Parser) wrap(parent Dispatch, body Dispatch) Dispatch {
	p.pending << parent
	return body
}

fn (mut p Parser) complete(marker Marker, kind Kind) Dispatch {
	node := p.builder.complete(marker, kind)
	return p.emit(node)
}

fn (mut p Parser) emit(node Completed) Dispatch {
	p.result = node
	return p.advance()
}

fn (p &Parser) completed() Completed {
	return p.result or { panic('missing grammar result') }
}

fn (mut p Parser) open() Marker {
	marker := p.builder.start()
	p.bump()
	return marker
}

fn (mut p Parser) bump() {
	token := p.input.token(p.cursor)
	if token.kind == .eof { return }
	width := token.end - token.start
	p.builder.token(token.kind, width)
	p.cursor++
	p.trivia()
}

fn (mut p Parser) trivia() {
	p.line_break = false
	source := p.input.source
	for p.current().is_trivia() {
		token := p.input.token(p.cursor)
		gap := source.substr_unsafe(token.start, token.end)
		scan := token.kind == .whitespace && !p.line_break
		p.line_break = p.line_break || (scan && gap.contains_any('\r\n'))
		width := token.end - token.start
		p.builder.token(token.kind, width)
		p.cursor++
	}
}

fn (mut p Parser) take(kind lexer.Kind) bool {
	if p.current() != kind { return false }
	p.bump()
	return true
}

fn (mut p Parser) expect(kind lexer.Kind) bool {
	if p.take(kind) { return true }
	p.missing(.expected_token, kind)
	return false
}

fn (mut p Parser) expect_word() {
	if p.current().is_keyword() { p.bump() } else { p.expect(.identifier) }
}

fn (mut p Parser) missing(code DiagnosticCode, expected lexer.Kind) {
	p.report(code, expected)
	p.builder.complete(p.builder.start(), .missing)
}

fn (mut p Parser) report(code DiagnosticCode, expected lexer.Kind) {
	token := p.input.token(p.cursor)
	end := if code == .unexpected_token { token.end } else { token.start }
	p.diagnostics << Diagnostic{code, expected, token.start, end}
}

fn (mut p Parser) progress(cursor int) {
	if p.cursor != cursor || p.current() == .eof { return }
	marker := p.builder.start()
	p.report(.unexpected_token, .eof)
	p.bump()
	p.builder.complete(marker, .error)
}

fn (mut p Parser) recover(at Marker, code DiagnosticCode) Dispatch {
	p.report(code, .eof)
	boundary := match p.current() {
		.eof, .right_paren, .right_bracket { true }
		.left_brace, .right_brace { true }
		.interpolation_end, .string_end, .kw_else { true }
		.comma, .semicolon, .colon { true }
		.kw_or, .range { code == .expected_expression }
		else { false }
	}
	if boundary { return p.complete(at, .missing) }
	p.bump()
	return p.complete(at, .error)
}

fn (mut p Parser) values(expr Expression) Series {
	return Series{
		marker: p.builder.start()
		kind:   .expression_list
		rules:  expr.rules
	}
}
