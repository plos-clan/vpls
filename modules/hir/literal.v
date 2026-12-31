module hir

import strconv
import strings
import modules.syntax { Element }

pub enum Literal as u8 {
	integer
	floating
	boolean
	text
	rune_value
	c_string
}

fn Literal.atom(expr Element) ?(Element, bool) {
	mut node := expr.ungroup()?
	mut negative := false
	mut signed := false
	for node.kind == .prefix_expression {
		mut parts := node.children()
		op := parts.token()?.token
		if op !in [.minus, .plus] { return none }
		signed = true
		negative = negative != (op == .minus)
		node = parts.only_node()?.ungroup()?
	}
	if node.kind !in [.literal, .string_expression] { return none }
	if signed && node.children().first_token()?.token != .number {
		return none
	}
	return node, negative
}

fn Literal.from(expr Element) ?Literal {
	node, _ := Literal.atom(expr)?
	return Literal.classify(node)
}

fn Literal.classify(node Element) ?Literal {
	word := node.children().first_token()?
	if node.kind == .string_expression {
		return if word.end - word.start == 1 { Literal.text } else { none }
	}
	if word.token in [.kw_true, .kw_false] { return Literal.boolean }
	if word.token == .raw_string { return Literal.text }
	text := word.borrowed_text()
	if word.token == .character {
		return if text[0] == `c` { Literal.c_string } else { .rune_value }
	}
	if word.token != .number { return none }
	if Literal.radix(text) { return Literal.integer }
	if text.contains_any('.eE') { return Literal.floating }
	return Literal.integer
}

fn Literal.radix(text string) bool {
	if text.len < 2 || text[0] != `0` { return false }
	return text[1] in [`b`, `B`, `o`, `O`, `x`, `X`]
}

fn Literal.integer_value(text string) ?u64 {
	base := if Literal.radix(text) { 0 } else { 10 }
	value, err := strconv.common_parse_uint2(text, base, 64)
	return if err == 0 { value } else { none }
}

pub fn Literal.key(expr Element) ?string {
	node, negative := Literal.atom(expr)?
	kind := Literal.classify(node)?
	text := Span.trimmed(node).text(node.tree.source)
	if kind == .integer {
		n := Literal.integer_value(text)?
		return if negative && n != 0 { '-${n}' } else { n.str() }
	}
	if kind == .boolean { return text.clone() }
	if kind !in [.text, .rune_value] { return none }
	if node.contains(.interpolation) { return none }
	raw := text.starts_with('r')
	start := if raw { 2 } else { 1 }
	if text.len <= start { return none }
	if text[start - 1] != text[text.len - 1] { return none }
	value := text.substr_unsafe(start, text.len - 1)
	if raw || !value.contains_u8(`\\`) { return value.clone() }
	return Literal.decode(value)
}

fn Literal.decode(value string) ?string {
	mut quoted := strings.new_builder(value.len + 2)
	quoted.write_u8(`"`)
	mut slash := false
	for c in value {
		escaped := slash
		slash = !escaped && c == `\\`
		if slash { continue }
		escape := escaped && c !in [`'`, `$`, `\``]
		if escape || c == `"` { quoted.write_u8(`\\`) }
		quoted.write_u8(c)
	}
	if slash { return none }
	quoted.write_u8(`"`)
	return strconv.unquote(quoted.str()) or { none }
}

pub fn (literal Literal) builtin() TypeName {
	name := match literal {
		.integer { 'int' }
		.floating { 'f64' }
		.boolean { 'bool' }
		.text { 'string' }
		.rune_value { 'rune' }
		.c_string { 'u8' }
	}
	if literal == .c_string {
		return TypeName{ name: name, shape: reference_shape }
	}
	return TypeName{ name: name }
}
