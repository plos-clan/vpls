module hir

import modules.ast { KeyValue }
import modules.syntax { Element, Walk }

struct ElementContext {
	expected ?ExpectedType
}

fn (context ElementContext) visit(node Element, scope ScopeId,
	mut lowering BodyLowering) {
	if field := KeyValue.read(node, .field_initializer) {
		context.array_field(field, scope, mut lowering)
		return
	}
	value := lowering.element_value(node, scope)
	expected := context.expected or {
		lowering.visit(value, scope, .value)
		return
	}
	lowering.expected_value(value, scope, expected)
}

fn (context ElementContext) array_field(field KeyValue, parent ScopeId,
	mut lowering BodyLowering) {
	walk := Walk.single(field.value)
	if field.key.matches('init') {
		scope := lowering.scope(parent)
		visible := lowering.references.len
		index := Local{'index', scope, visible, .implicit, false}
		lowering.locals << index
		lowering.frames << BodyFrame{context, scope, walk}
		return
	}
	if field.key.matches('len') || field.key.matches('cap') {
		lowering.visit(field.value, parent, .value)
	}
}

struct Operands {
	op   Operation
	site Span
mut:
	items  Walk
	needed bool = true
}

fn Operands.from(input Operand) ?Operands {
	node := input.node
	if node.kind == .comptime_member {
		return Operands{Operator.reflected, Span{}, node.children(), true}
	}
	if node.kind != .binary_expression {
		view := Collection.read(node)?
		mut layer := TypeLayer(view.kind)
		if input.needed { layer = view.shape()? }
		return Operands{layer, Span{}, view.items, input.needed}
	}
	items := node.children()
	mut operator := items
	mut token := operator.token()?
	if token.token == .bang { token = operator.token()? }
	op := match token.token {
		.left_shift { Operation(Operator.append) }
		.ampersand, .pipe, .caret { Operation(Operator.integral) }
		else { Operation(Infix.from(token.token)?) }
	}
	site := Span{token.start, token.end}
	return Operands{op, site, items, true}
}

fn (inputs Operands) finish(run &ValueRun, seed ValueInput,
	mut lowering BodyLowering) {
	scope := run.scope
	if !inputs.needed {
		mut context := ElementContext{}
		if seed is ValueOrigin {
			context = ElementContext{ExpectedType{ source: seed }}
		}
		lowering.frames << BodyFrame{context, scope, inputs.items}
		return
	}
	depth := inputs.op.context_depth()
	hint := if depth == none {
		?EnumContext(none)
	} else if seed is ValueOrigin {
		EnumContext{ source: seed }
	} else if seed as InputKind == .contextual {
		lowering.enum_context(run, depth)
	} else {
		none
	}
	collection := inputs.op is TypeLayer
	mut items := inputs.items
	first := lowering.evidence.len
	at := lowering.value_steps.len
	lowering.value_steps << Calculation{}
	lowering.evidence << seed
	for turn := 0; ; turn++ {
		if lowering.control.checkpoint(turn) { return }
		node := items.node() or { break }
		value := lowering.element_value(node, scope)
		source := lowering.argument_source(value, scope, hint)
		last := lowering.evidence.last()
		if collection && lowering.same_witness(last, source) { continue }
		lowering.evidence << source
	}
	range := Span{first, lowering.evidence.len}
	formula := Formula{inputs.op, range}
	lowering.value_steps[at] = Calculation{formula, inputs.site}
}

fn (mut l BodyLowering) element_value(node Element, scope ScopeId) Element {
	entry := KeyValue.read(node, .map_entry) or { return node }
	key := entry.key
	if key.kind != .token {
		l.frames << BodyFrame.region(key, scope)
	} else if key.token.is_binding_name() {
		l.path_part(key, scope, ReferenceUse{})
	}
	return entry.value
}

fn (mut l BodyLowering) typed_expression(node Element,
	scope ScopeId) ?ValueOrigin {
	origin := if typ := ShapedType.constructed(node) {
		?ValueOrigin(l.type_value(typ, scope))
	} else {
		none
	}
	mut context := ElementContext{}
	if origin != none {
		context = ElementContext{ExpectedType{origin, 1}}
	}
	start := l.frames.len
	for child in node.children() {
		if child.kind == .token { continue }
		if child.kind in [.construction_body, .array_literal] {
			l.frames << BodyFrame{context, scope, child.children()}
			continue
		}
		l.frames << BodyFrame.region(child, scope)
	}
	l.order_frames(start)
	return origin
}
