module resolve

import modules.hir
import modules.sequence { sort_unique }

type OperatorCalls = []BoundDefinition

fn (calls OperatorCalls) target() ReferenceTarget {
	if calls.len == 1 { return calls[0].id }
	mut ids := calls.map(it.id)
	sort_unique(mut ids)
	if ids.len == 1 { return ids[0] }
	return MemberSet(ids)
}

struct Equality {
	ReceiverScope
mut:
	values []Expansion[ValueType]
	calls  OperatorCalls
}

fn Equality.resolve(s ReceiverScope, value ValueType) ?OperatorCalls {
	if !value.shape.compares_values() { return none }
	owner := value.nominal()?.owner
	root := s.world.item(owner)?
	mut facts := s.world.facts
	if prior := facts.equalities[root] {
		if prior.len == 0 { return none }
		return prior
	}
	mut search := Equality{ ReceiverScope: s }
	search.include(value, -1)
	for i := 0; i < search.values.len; i++ {
		if s.world.control.checkpoint(i) { return none }
		search.expand(i)
	}
	if s.world.control.checkpoint(0) { return none }
	if root.parameters?.names.len == 0 {
		facts.equalities[root] = search.calls
		facts.bytes += sizeof(&hir.Item) + sizeof(OperatorCalls)
		facts.bytes += uint(search.calls.cap) * sizeof(BoundDefinition)
	}
	if search.calls.len == 0 { return none }
	return search.calls
}

fn (mut q Equality) include(value ValueType, parent int) {
	if value.head !is Nominal || !value.shape.compares_values() { return }
	typ := ValueType{ ...value, shape: hir.nominal_shape }
	if q.values.any(it.value.same(typ)) { return }
	if args := typ.arguments {
		if !args.expands(q.values, parent) { return }
	}
	q.values << Expansion[ValueType]{typ, parent}
}

fn (mut q Equality) expand(slot int) {
	value := q.values[slot].value
	if method := q.implicit(value, '==') {
		q.calls << method
		return
	}
	head := value.nominal() or { return }
	args := value.arguments
	env := q.world.type_scope(head.owner, args, .template) or {
		return
	}
	if choices := env.context.item().choices {
		options := env.arguments(choices)
		for opt in options { q.include(opt or { continue }, slot) }
		return
	}
	if head.kind == .alias {
		base := q.world.value_type(head.owner, args) or { return }
		q.include(base, slot)
		return
	}
	if head.kind !in [.aggregate, .sum_type] { return }
	fields := q.world.fields(value) or { return }
	for field in fields { q.include(field.typ, slot) }
}
