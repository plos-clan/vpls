module hir

import modules.ast { Invocation, ReferenceName, Selector }
import modules.lexer { Identifier }
import modules.syntax { Element, Walk }

struct ArgumentMember {
	slot     int
	elements int
	scope    ScopeId
	name     Element
}

struct CallSlot {
	call  int
	index int
}

const element_locals = ['it']
const comparison_locals = ['a', 'b']

fn (mut l BodyLowering) invocation(call Invocation, scope ScopeId) {
	inner := l.argument_scope(call, scope)
	slot := l.calls.len
	l.calls << CallInputs{ scope: inner }
	l.value_steps << ValueUse.call
	l.value_steps << Operand{ node: call.callee, role: .callee }
	if inner != scope { l.value_steps << scope }
	start := l.evidence.len
	mut sites := l.mode != .bindings
	for arg in call.inputs() {
		if start + arg.slot < l.evidence.len { continue }
		expected := EnumContext{ source: CallSlot{slot, arg.slot} }
		source := l.argument_source(arg.value, inner, expected)
		l.evidence << source
		if arg.value.kind == .field_initializer { sites = true }
	}
	if inner != scope { l.value_steps << inner }
	l.calls[slot].range = Span{start, l.evidence.len}
	if sites { l.calls[slot].sites = call.inputs() }
}

fn (mut l BodyLowering) argument_scope(call Invocation,
	parent ScopeId) ScopeId {
	member := Selector.cast(call.callee) or { return parent }
	if member.receiver == none { return parent }
	token := member.name() or { return parent }
	names := match Identifier.unescape(token.borrowed_text()) {
		'map', 'filter', 'any', 'all', 'count' { element_locals }
		'sort', 'sorted' { comparison_locals }
		else { return parent }
	}
	if !call.allows_shorthand() { return parent }
	scope := l.scope(parent)
	range := Span{token.start, token.end}
	l.argument_sites << NameSite[ScopeId]{scope, range}
	for name in names {
		l.locals << Local{name, scope, l.references.len, .contextual, false}
	}
	return scope
}

fn (mut l BodyLowering) argument_source(node Element, scope ScopeId,
	hint ?EnumContext) ValueInput {
	if node.kind == .token { return InputKind.unknown }
	if node.kind == .field_initializer { return InputKind.contextual }
	if token := Selector.implicit(node) {
		context := hint or { return InputKind.unknown }
		return context.member(token, scope, mut l)
	}
	if origin := l.atom(node, scope, .value) { return origin }
	if node.kind == .argument && node.after(.ellipsis) != none {
		l.children(node, scope, .value)
		return InputKind.spread
	}
	mutable := node.kind == .argument && node.after(.kw_mut) != none
	mut expr := node
	if mutable { expr = node.children().only_node() or { node } }
	role := if mutable { ReferenceKind.write } else { .value }
	l.value_steps << InputSlot{l.evidence.len, hint}
	l.value_steps << Operand{ node: expr, role: role }
	return InputKind.unknown
}

struct CallInputs {
	scope ScopeId
mut:
	range   Span
	sites   ?ast.Arguments
	members []ArgumentMember
}

fn (inputs &CallInputs) bind(callee ValueOrigin, mut body BodyLowering) {
	scope := inputs.scope
	if id := callee.call_target(body) {
		body.actuals.append(id, InputRange{scope, inputs.range})
		if body.mode != .diagnostics { inputs.comparison(id, mut body) }
	}
	for member in inputs.members {
		slot := ArgumentSlot{callee, member.slot}
		expected := ExpectedType{slot, member.elements}
		use := body.member(.implicit_member, expected)
		body.path_part(member.name, member.scope, use)
	}
	args := inputs.sites or { return }
	body.required.include(callee.root)
	mut frames := &body.frames
	start := frames.len
	mut fields := FieldInputs{}
	for arg in args {
		slot := ArgumentSlot{callee, arg.slot}
		expected := ExpectedType{ source: slot }
		value := arg.value
		field := value.kind == .field_initializer
		first := field && fields.owner.source == .none
		if first { fields.owner = body.member(.field, expected) }
		if field { frames << BodyFrame{fields, scope, Walk.single(value)} }
		if field || body.mode == .bindings { continue }
		actual := body.evidence[inputs.range.start + arg.slot]
		if actual !is ValueOrigin { continue }
		range := Span.trimmed(value)
		body.checks << TypeCheck{range, expected, actual as ValueOrigin}
	}
	body.order_frames(start)
}

fn (inputs &CallInputs) comparison(id ReferenceId, mut l BodyLowering) {
	call := l.references[id.index]
	if call.unqualified() { return }
	arity := inputs.range.end - inputs.range.start
	op := ReferenceName(call.name).comparison(arity) or { return }
	use := l.direct_member(id, .element_call, .reference)
	l.references << Reference{use, l.names.intern(op), call.scope}
}
