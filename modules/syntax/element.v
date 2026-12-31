module syntax

import modules.lexer

@[noinit]
pub struct Element {
	index int
	limit int
pub:
	tree  &Tree
	kind  Kind
	token lexer.Kind
	start int
	end   int
}

pub fn (root Element) module_name() string {
	name := root.module_identifier() or { return '' }
	return name.borrowed_text()
}

pub fn (root Element) module_identifier() ?Element {
	header := root.lookup(.module_declaration)?
	return header.after(.kw_module)?.first_token()
}

pub fn (e Element) contains(kind Kind) bool {
	for index in e.index .. e.limit {
		if e.tree.entry(index).kind == kind { return true }
	}
	return false
}

pub fn (e Element) has_complete_header() bool {
	mut index := e.index
	for index < e.limit {
		entry := e.tree.entry(index)
		if entry.kind in [.missing, .error] { return false }
		index += if entry.kind == .block { entry.next } else { 1 }
	}
	return true
}

pub fn (e Element) is_significant_token() bool {
	return e.kind == .token && !e.token.is_trivia()
}

pub fn (e Element) trimmed_end() int {
	return e.trivia().offset
}

pub fn (e Element) line_end() int {
	trailing := e.trivia()
	mut end := trailing.offset
	for token in trailing {
		breaks := token.borrowed_text().contains_any('\r\n')
		if breaks && token.token == .whitespace { break }
		end = token.end
	}
	return end
}

pub fn (e Element) trailing(start int, end int) ?(Walk, int) {
	if end > e.end { return none }
	region := e.trivia(start)
	if region.offset >= start { return none }
	return region, region.offset
}

pub fn (e Element) trivia(limit ?int) Walk {
	start := limit or { e.start }
	children := e.children()
	mut index, mut offset := children.end, e.end
	for index > children.index {
		entry := e.tree.entry(index - 1)
		if entry.kind != .token || !entry.token.is_trivia() { break }
		index--
		offset -= entry.width
		if offset < start { break }
	}
	return Walk{ ...children, index: index, offset: offset }
}

fn Element.doc_gap(source string, start int, end int) bool {
	gap := source.substr_unsafe(start, end)
	left, right := gap.trim_indexes(' \t')
	return gap.substr_unsafe(left, right) in ['', '\r', '\n', '\r\n']
}

fn Element.comment_line(source string, start int) bool {
	mut offset := start
	for offset > 0 {
		offset--
		byte := source[offset]
		if byte in [`\r`, `\n`] { return true }
		if byte !in [` `, `\t`] { return false }
	}
	return true
}

pub fn (e Element) documentation() (int, int) {
	mut start, mut end := 0, 0
	mut from := e.start
	source := e.tree.source
	for index := e.index - 1; index >= 0; index-- {
		entry := e.tree.entry(index)
		if entry.kind != .token { break }
		to := from
		from -= entry.width
		if entry.token == .whitespace && Element.doc_gap(source, from, to) {
			continue
		}
		if entry.token != .line_comment { break }
		if !Element.comment_line(source, from) { break }
		if end == 0 { end = to }
		start = from
	}
	return start, end
}

pub fn (e Element) same_syntax(other Element) bool {
	count := e.limit - e.index
	if count != other.limit - other.index { return false }
	if e.borrowed_text() != other.borrowed_text() { return false }
	return Walk.single(e).common(Walk.single(other), .content) == count
}

pub fn (e Element) text() string {
	return e.tree.source[e.start..e.end]
}

pub fn (e Element) borrowed_text() string {
	return e.tree.source.substr_unsafe(e.start, e.end)
}

pub fn (e Element) matches(text string) bool {
	return e.borrowed_text() == text
}

pub fn (e Element) children() Walk {
	return Walk{e.tree, e.limit, false, e.index + 1, e.start}
}

pub fn (e Element) walk() Walk {
	return Walk{e.tree, e.limit, true, e.index, e.start}
}

pub fn (e Element) ungroup() ?Element {
	mut value := e
	for value.kind == .group_expression {
		value = value.children().only_node()?
	}
	return value
}

pub fn (e Element) lookup(kind Kind) ?Element {
	for child in e.children() {
		if child.kind == kind { return child }
	}
	return none
}

pub fn (e Element) following(child Element) Walk {
	assert voidptr(e.tree) == voidptr(child.tree)
	assert child.index > e.index && child.limit <= e.limit
	return Walk{e.tree, e.limit, false, child.limit, child.end}
}

pub fn (e Element) split_node() ?(Element, Walk) {
	for child in e.children() {
		if child.kind != .token { return child, e.following(child) }
	}
	return none
}

pub fn (e Element) after(kind lexer.Kind) ?Walk {
	for child in e.children() {
		if child.token != kind { continue }
		if child.is_significant_token() { return e.following(child) }
	}
	return none
}

pub fn (e Element) prefix(kind Kind) Walk {
	children := e.children()
	mut search := children
	boundary := search.seek(kind) or { return children }
	return Walk{ ...children, end: boundary.index }
}
