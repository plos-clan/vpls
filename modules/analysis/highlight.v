module analysis

import modules.hir { Item, LocalKind, Index, Span, SymbolReference }
import modules.lexer
import modules.syntax { Element }
import modules.resolve { BindingSites }

pub enum HighlightKind as u8 {
	none
	type_name
	structure
	enumeration
	interface_type
	type_parameter
	parameter
	variable
	property
	enum_member
	function
	method
	keyword
	comment
	string_literal
	number
}

fn HighlightKind.local(kind LocalKind) HighlightKind {
	return match kind {
		.parameter, .receiver { .parameter }
		.type_parameter { .type_parameter }
		.type_name { .type_name }
		.variable, .iterator, .receive, .reflection { .variable }
		.guard, .capture, .implicit, .contextual, .pattern { .variable }
	}
}

fn HighlightKind.item(item &Item) HighlightKind {
	if item.kind == .embedded_type { return .property }
	kind := item.declaration_kind() or { return .none }
	return match kind {
		.function { .function }
		.method { .method }
		.structure { .structure }
		.union_type, .type_alias, .sum_type { .type_name }
		.enumeration { .enumeration }
		.interface_type { .interface_type }
		.field { .property }
		.enum_member, .variant { .enum_member }
		.constant, .global { .variable }
	}
}

fn HighlightKind.lexical(kind lexer.Kind) HighlightKind {
	if kind.is_keyword() { return .keyword }
	return match kind {
		.line_comment, .block_comment, .shebang { .comment }
		.string_start, .string_text, .string_end { .string_literal }
		.raw_string, .character { .string_literal }
		.number { .number }
		else { .none }
	}
}

@[flag]
pub enum HighlightModifiers as u8 {
	declaration
	readonly
	mutable
	global
	modification
}

pub struct Highlight {
pub:
	range     Span
	kind      HighlightKind
	modifiers HighlightModifiers
}

@[noinit]
struct HighlightQuery {
	project &Project
	index   &Index
	names   BindingSites
mut:
	next int
}

fn (mut q HighlightQuery) highlight(token Element) Highlight {
	range := Span{token.start, token.end}
	kind := HighlightKind.lexical(token.token)
	fallback := Highlight{ range: range, kind: kind }
	if kind !in [.none, .keyword] || token.token.is_trivia() { return fallback }
	for q.next < q.names.len() {
		site := q.names.at(q.next)
		selection := site.selection
		if selection.end <= token.start {
			q.next++
			continue
		}
		if !selection.contains(range) { break }
		declared := site.id.kind == .declaration
		if !declared && !token.token.is_binding_name() { break }
		return q.classify(site.id, range)
	}
	return fallback
}

fn (q &HighlightQuery) classify(site SymbolReference, range Span) Highlight {
	mut modifiers := match site.kind {
		.declaration { HighlightModifiers.declaration }
		.modification { HighlightModifiers.modification }
		.reference, .call { HighlightModifiers.zero() }
	}
	if site.mutable { modifiers.set(.mutable) }
	symbol := site.symbol
	unknown := Highlight{range, .none, modifiers}
	if symbol.kind == .parameter {
		return Highlight{range, .type_parameter, modifiers}
	}
	if symbol.kind == .local {
		kind := HighlightKind.local(site.local)
		return Highlight{range, kind, modifiers}
	}
	mut index := q.index
	if index.file != symbol.owner.file {
		source := q.project.source(symbol.owner.file) or { return unknown }
		index = source.index()
	}
	item := index.item(symbol.owner) or { return unknown }
	if item.kind == .const_declaration { modifiers.set(.readonly) }
	if item.kind == .global_binding { modifiers.set(.global) }
	if item.modifiers.has(.mutable) { modifiers.set(.mutable) }
	return Highlight{range, HighlightKind.item(item), modifiers}
}
