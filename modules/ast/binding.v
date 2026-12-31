module ast

import modules.lexer
import modules.task { Control }
import modules.syntax { Element, Kind, Walk }
import strings

const binding_kinds = [
	Kind.name,
	.parameter_name,
	.lambda_parameter,
	.closure_binding,
]!

@[noinit]
pub struct Binding {
pub:
	token   Element @[required]
	mutable bool
}

pub fn Binding.cast(node Element) ?Binding {
	mut name := node
	if node.kind == .guard_binding { name = node.children().only_node()? }
	if name.kind !in binding_kinds { return none }
	mut words := name.children()
	mut token := words.part()?
	mut mutable := node.kind == .guard_binding
	if token.token == .kw_mut {
		mutable = true
		token = words.part()?
	}
	if next := words.part() {
		if token.token !in [.kw_shared, .kw_atomic] { return none }
		if words.part() != none { return none }
		token = next
	}
	if !token.token.is_binding_name() { return none }
	return Binding{token, mutable}
}

pub fn Binding.names(node Element) Bindings {
	walk := match node.kind {
		.expression_list, .guard_bindings, .lambda_parameters {
			node.children()
		}
		else { Walk.single(node) }
	}
	return Bindings{ Walk: walk }
}

pub struct Bindings {
	Walk
mut:
	mutable bool
}

pub fn (mut b Bindings) next() ?Binding {
	for {
		child := b.Walk.next()?
		if child.token == .kw_mut { b.mutable = true }
		if child.kind == .token { continue }
		mutable := b.mutable
		b.mutable = false
		name := Binding.cast(child) or { continue }
		return Binding{name.token, mutable || name.mutable}
	}
}

@[noinit]
pub struct VariantPattern {
pub:
	owner   NominalHead
	name    Element
	binding Binding
}

pub fn VariantPattern.cast(list Element) ?VariantPattern {
	pattern := list.children().only_node()?
	call := pattern.lookup(.call_expression)?
	head, children := call.split_node()?
	selector := Selector.cast(head)?
	owner := NominalHead.cast(selector.receiver?)?
	arg := children.only_node()?
	mutable := arg.kind == .argument && arg.after(.kw_mut) != none
	name := if mutable { arg.children().only_node()? } else { arg }
	bound := Binding.cast(name)?
	payload := Binding{bound.token, mutable || bound.mutable}
	return VariantPattern{owner, selector.name()?, payload}
}

struct Separated {
	left      ?Element
	separator Element
	right     Element
}

fn Separated.read(node Element, separator lexer.Kind) ?Separated {
	mut left := ?Element(none)
	mut marker := ?Element(none)
	mut right := ?Element(none)
	for part in node.children() {
		if part.kind == .token && part.token.is_trivia() { continue }
		if right != none { return none }
		if marker != none {
			right = part
			continue
		}
		if part.token == separator {
			marker = part
			continue
		}
		if left != none { return none }
		left = part
	}
	return Separated{left, marker?, right?}
}

pub struct KeyValue {
pub:
	key   Element
	value Element
}

pub fn KeyValue.read(node Element, form Kind) ?KeyValue {
	if node.kind != form { return none }
	parts := Separated.read(node, .colon)?
	key := parts.left?
	if parts.right.kind == .token { return none }
	if form != .map_entry {
		if form != .field_initializer { return none }
		if !key.token.is_word() { return none }
	}
	return KeyValue{key, parts.right}
}

pub enum AssignmentMode as u8 {
	declaration
	parallel
	compound
	iteration
}

pub struct BindingLayout {
pub:
	offset int
	width  int = 1
}

@[noinit]
pub struct Assignment {
pub:
	targets  Bindings
	values   Walk
	mode     AssignmentMode
	operator Element
}

pub fn Assignment.cast(node Element) ?Assignment {
	mut parts := node.children()
	mut left := parts.part()?
	mut mutable := false
	for left.kind == .token {
		mutable = mutable || left.token == .kw_mut
		left = parts.part()?
	}
	operator := parts.token()?
	op := operator.token
	mode := match node.kind {
		.local_declaration, .guard_expression {
			if op != .declare { return none }
			AssignmentMode.declaration
		}
		.iterator_clause {
			if op != .kw_in { return none }
			AssignmentMode.iteration
		}
		.assignment_statement {
			if op == .assign { AssignmentMode.parallel } else { .compound }
		}
		else { return none }
	}
	right := parts.node()?
	values := if right.kind == .expression_list {
		right.children()
	} else {
		Walk.single(right)
	}
	mut names := Binding.names(left)
	names.mutable = mutable
	return Assignment{names, values, mode, operator}
}

pub fn (a Assignment) layout(control Control) ?BindingLayout {
	mut left := a.targets.Walk
	mut count := 0
	names := a.mode in [.declaration, .iteration]
	for {
		if control.checkpoint(count) { return none }
		target := left.node() or { break }
		if names { Binding.cast(target)? }
		count++
	}
	width := a.values.count_nodes(control)
	if width == 0 || count == 0 { return none }
	match a.mode {
		.iteration {
			if width != 1 || count > 2 { return none }
			return BindingLayout{ offset: count - 1 }
		}
		.compound {
			if count != 1 { return none }
		}
		else {
			if width == 1 { return BindingLayout{ width: count } }
		}
	}
	return if width == count { BindingLayout{} } else { none }
}

pub fn (a Assignment) value() ?Element {
	Binding.cast(a.targets.only_node()?)?
	return a.values.only_node()
}

pub fn (a Assignment) receive() ?Binding {
	receive := a.values.only_node()?
	if receive.kind != .prefix_expression { return none }
	mut parts := receive.children()
	if parts.token()?.token != .arrow { return none }
	channel := parts.only_node()?
	if channel.kind in [.missing, .error] { return none }
	target := Binding.cast(a.targets.only_node()?)?
	return Binding{target.token, a.targets.mutable || target.mutable}
}

@[noinit]
pub struct Name {
	width int
pub:
	syntax Element
	start  int
	last   lexer.Token
}

pub fn Name.cast(node Element) ?Name {
	match node.kind {
		.declaration_name, .operator_name, .parameter_name {}
		else { return none }
	}
	return Name.spelling(node)
}

pub fn Name.embedded(node Element) ?Element {
	if node.kind != .embedded_type {
		return none
	}
	mut typ := Children.new[TypeRef](node).first()?
	for typ.syntax.kind == .reference_type {
		typ = Children.new[TypeRef](typ.syntax).first()?
	}
	head := NominalHead.cast(typ.syntax)?
	return head.path.terminal()
}

pub fn Name.spelling(node Element) ?Name {
	mut tokens := node.children()
	if node.kind == .token { tokens = Walk.single(node) }
	mut start := node.end
	mut width := 0
	mut last := ?lexer.Token(none)
	for token in tokens {
		if !token.is_significant_token() { continue }
		if node.kind == .attribute && token.token == .colon { break }
		if last == none { start = token.start }
		width += token.end - token.start
		last = lexer.Token{token.token, token.start, token.end}
	}
	return Name{width, node, start, last?}
}

pub fn (n Name) text() string {
	source := n.syntax.tree.source
	if n.width == n.last.end - n.start {
		return source[n.start..n.last.end]
	}
	mut name := strings.new_builder(n.width)
	for token in n.syntax.children() {
		if token.start >= n.last.end { break }
		if !token.is_significant_token() { continue }
		name.write_string(token.borrowed_text())
	}
	return name.str()
}

pub fn (n Name) borrowed_text() string {
	if n.width != n.last.end - n.start {
		return n.text()
	}
	return n.syntax.tree.source.substr_unsafe(n.start, n.last.end)
}

@[noinit]
pub struct NamePath {
pub:
	root    Element @[required]
	members []Element
}

pub fn NamePath.cast(node Element) ?NamePath {
	if node.kind == .guard_binding {
		binding := Binding.cast(node)?
		return NamePath{ root: binding.token }
	}
	match node.kind {
		.name, .named_type, .qualified_type, .member_expression {}
		else { return none }
	}
	mut root := node
	mut members := []Element{}
	mut word := true
	for token in node.walk() {
		if !token.is_significant_token() { continue }
		if !word && token.token != .dot { return none }
		if word && !token.token.is_word() { return none }
		if word && root.kind == .token { members << token }
		if root.kind != .token { root = token }
		word = !word
	}
	if word || !root.token.is_binding_name() { return none }
	return NamePath{root, members}
}

pub fn NamePath.access(node Element) ?NamePath {
	mut value := node.ungroup()?
	if value.kind == .guard_binding {
		value = value.children().only_node()?
	}
	mut members := []Element{}
	for value.kind == .member_expression {
		field := Selector.cast(value)?
		members << field.name()?
		value = field.receiver?.ungroup()?
	}
	root := Binding.cast(value)?
	members.reverse_in_place()
	return NamePath{root.token, members}
}

pub fn (p NamePath) terminal() Element {
	return p.members[p.members.len - 1] or { p.root }
}

@[noinit]
pub struct NominalHead {
pub:
	path      NamePath @[required]
	arguments ?Walk
}

pub fn NominalHead.cast(node Element) ?NominalHead {
	if node.kind !in [.generic_type, .bracket_application, .index_expression] {
		return NominalHead{ path: NamePath.cast(node)? }
	}
	head, args := node.split_node()?
	return NominalHead{NamePath.cast(head)?, args}
}

@[noinit]
pub struct MatchInputs {
pub:
	subject Element @[required]
	pattern Element @[required]
}

pub fn MatchInputs.cast(node Element) ?MatchInputs {
	mut parts := node.children()
	left := parts.node()?
	if node.kind == .match_expression {
		return MatchInputs{left, parts.seek(.match_body)?}
	}
	if node.kind != .binary_expression { return none }
	mut op := parts.token()?.token
	if op == .bang { op = parts.token()?.token }
	right := parts.node()?
	inputs := MatchInputs{left, right}
	if op in [.equal, .not_equal] {
		if Selector.shorthand(right) != none { return inputs }
		Selector.shorthand(left)?
		return MatchInputs{right, left}
	}
	if op != .kw_in || right.kind != .array_literal { return none }
	for entry in right.children() {
		if Selector.implicit(entry) != none { return inputs }
	}
	return none
}

pub fn (m MatchInputs) patterns() Walk {
	if m.pattern.kind in [.match_body, .array_literal] {
		return m.pattern.children()
	}
	return Walk.single(m.pattern)
}

@[noinit]
pub struct Selector {
pub:
	receiver ?Element
	dot      int
	site     Element @[required]
}

pub fn Selector.cast(node Element) ?Selector {
	if node.kind != .member_expression { return none }
	parts := Separated.read(node, .dot)?
	receiver := parts.left
	if receiver != none && receiver.kind == .token { return none }
	dot := parts.separator
	name := parts.right
	if name.kind == .missing { return Selector{receiver, dot.start, dot} }
	if name.kind != .token || !name.token.is_word() { return none }
	return Selector{receiver, dot.start, name}
}

pub fn (s Selector) name() ?Element {
	return if s.site.token == .dot { none } else { s.site }
}

pub fn Selector.implicit(node Element) ?Element {
	mut value := node
	for value.kind in [.expression_list, .group_expression, .match_pattern] {
		value = value.children().only_node()?
	}
	return Selector.shorthand(value)
}

fn Selector.shorthand(node Element) ?Element {
	selector := Selector.cast(node)?
	return if selector.receiver == none { selector.site } else { none }
}
