module parser

import modules.text { Change }
import modules.task { Control }
import modules.lexer { Lexed, TokenBuffer, Kind }
import modules.syntax { Element, Tree }

pub enum EntryPoint {
	file
	declarations
	expression
	type_expression
}

pub fn (entry EntryPoint) parse(input &Lexed) !&Parse {
	mut p := Parser{ entry: entry }
	return p.parse[&Parse](input)
}

pub fn (entry EntryPoint) source(source string, control Control) !&Parse {
	mut buffer := ParseBuffer{}
	return buffer.source(source, entry, control)
}

pub enum DiagnosticCode as u8 {
	expected_declaration
	expected_type
	expected_expression
	expected_token
	unexpected_token
	invalid_format
}

pub struct Diagnostic {
pub:
	code     DiagnosticCode
	expected lexer.Kind
	start    int
	end      int
}

pub fn (issue Diagnostic) message() string {
	return match issue.code {
		.expected_token { 'expected ${issue.expected.description()}' }
		.invalid_format { 'invalid interpolation format' }
		else { issue.code.str().replace('_', ' ') }
	}
}

pub struct Diagnostics {
pub:
	lexical     []lexer.Diagnostic
	diagnostics []Diagnostic
}

pub fn (d &Diagnostics) clean() bool {
	return d.lexical.len == 0 && d.diagnostics.len == 0
}

pub fn (d &Diagnostics) overlaps(start int, end int) bool {
	return d.lexical.any(it.start <= end && it.end >= start)
		|| d.diagnostics.any(it.start <= end && it.end >= start)
}

@[heap; noinit]
pub struct Parse {
	Diagnostics
pub:
	entry EntryPoint
	tree  &Tree
}

pub fn (p &Parse) declaration_in(decl Element) ?Element {
	if !p.clean() { return none }
	tree := p.tree.in_source(decl.tree.source, decl.start) or { return none }
	child := tree.root().children().only_node()?
	if child.start != decl.start || child.end != decl.end { return none }
	return if child.kind == decl.kind { child } else { none }
}

fn (p &Parse) is_import_section(source string, control Control) !bool {
	if !p.clean() { return false }
	mut children := p.tree.root().children()
	mut declared := false
	for {
		node := children.node() or { break }
		if node.kind == .import_declaration { continue }
		if node.kind != .module_declaration { return false }
		declared = true
	}
	end := p.tree.source.len
	return declared || !Lexed.has_keyword(source, 'module', end, control)!
}

fn Parse.import_token(kind Kind) bool {
	return match kind {
		.kw_module, .kw_import, .kw_as, .identifier { true }
		.dot, .left_brace, .right_brace, .comma, .semicolon { true }
		else { kind.is_trivia() }
	}
}

pub struct ParseBuffer {
pub mut:
	limit uint = max_u32
mut:
	tokens TokenBuffer
	parser Parser
}

pub fn (mut b ParseBuffer) budget(bytes uint) {
	b.limit = bytes
	if bytes < max_u32 && b.capacity() > bytes { b.clear() }
}

pub fn (mut b ParseBuffer) clear() {
	b = ParseBuffer{ limit: b.limit }
}

pub fn (b &ParseBuffer) capacity() uint {
	return b.tokens.capacity() + b.parser.capacity()
}

pub fn (mut b ParseBuffer) source(source string, entry EntryPoint,
	control Control) !&Parse {
	return b.read[&Parse](source, entry, control)
}

pub fn (mut b ParseBuffer) read[T](source string, entry EntryPoint,
	control Control) !T {
	b.parser.entry = entry
	defer {
		b.parser.TokenCursor = TokenCursor{ input: lexer.empty_input }
		b.budget(b.limit)
	}
	return b.tokens.with_tokens[T, Parser](source, control, mut b.parser)
}

pub fn (mut b ParseBuffer) imports(source string, control Control) !&Parse {
	end := Lexed.leading(source, Parse.import_token, control)!
	if end == source.len { return b.source(source, .declarations, control) }
	late := Lexed.has_keyword(source, 'import', end, control)!
	if !late && !Lexed.has_keyword(source, '__global', end, control)! {
		prefix := source.substr_unsafe(0, end)
		header := b.source(prefix, .declarations, control)!
		if header.is_import_section(source, control)! { return header }
	}
	return b.source(source, .declarations, control)
}

pub fn (mut b ParseBuffer) revise(previous &Parse, source string,
	control Control) !&Parse {
	control.poll(0)!
	original := previous.tree.source
	if source == original { return previous }
	entry := previous.entry
	change := Change.between(original, source)
	mut edit := Reparse{change, source, control, previous, &b}
	tree := edit.reparse() or {
		return b.source(source, entry, control)
	}
	control.poll(0)!
	lexical := edit.relocate(previous.lexical)
	diagnostics := edit.relocate(previous.diagnostics)
	return &Parse{Diagnostics{lexical, diagnostics}, entry, tree}
}
