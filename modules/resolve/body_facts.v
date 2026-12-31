module resolve

import modules.hir { Body, BodyId, ReferenceId }
import modules.task { Control }
import modules.syntax { Element }

interface BodySource {
	syntax_region(id BodyId, control Control) !Element
	evaluated(id BodyId) ?&BoundBody
	retain_body(facts &BoundBody)
}

fn (f FileScope) body_source() ?BodySource {
	slot := f.world.slots[f.index.file] or { return none }
	return f.world.inputs.bodies(slot.input)
}

struct BodyCalls {
mut:
	instances []&Substitution
	calls     []ReferenceId
	control   bool
}

fn (mut a BodyCalls) evaluate(b &BodyBinder,
	id ReferenceId) ?ReferenceTarget {
	kind := b.body.reference(id).kind
	if kind in [.field_iteration, .comptime_branch] { a.control = true }
	if kind.implicit_call() {
		calls := b.operation(id)?
		for call in calls { a.instances << call.arguments or { continue } }
		return calls.target()
	}
	target := b.target(id)?
	value := b.output(id) or { return target }.value or { return target }
	if args := value.instance(kind) { a.instances << args }
	if kind == .callee && value is Callable { a.calls << id }
	return target
}

@[heap; noinit]
pub struct BoundBody {
	BodyCalls
	declarations &DeclarationKey
	receivers    ReceiverSlots
	elements     []?ValueType
pub:
	body &Body
mut:
	targets []?ReferenceTarget
	open    []bool
}

pub fn (a &BoundBody) cache_cost() uint {
	mut bytes := sizeof(BoundBody)
	bytes += uint(a.receivers.cap) * sizeof(ReceiverSlot)
	bytes += uint(a.targets.cap) * sizeof(?ReferenceTarget)
	bytes += uint(a.elements.cap) * sizeof(?ValueType)
	bytes += uint(a.instances.cap) * sizeof(&Substitution)
	bytes += uint(a.calls.cap) * sizeof(ReferenceId)
	return bytes + uint(a.open.cap)
}

fn (a &BoundBody) binder(file FileScope, context ?TypeContext) BodyBinder {
	scope := ReceiverScope{ FileScope: file }
	return BodyBinder{scope, a.body, context, a, a.elements}
}

struct BodyQuery {
	FileScope
	source ?BodySource
	base   ?&BoundBody
}

fn (f FileScope) body_query(owner hir.ItemId) BodyQuery {
	source := f.body_source() or { return BodyQuery{ FileScope: f } }
	id := BodyId(owner.ordinal)
	base := source.evaluated(id) or { return BodyQuery{f, source, none} }
	key := f.world.facts.declarations
	same := voidptr(base.declarations) == voidptr(key)
	return BodyQuery{f, source, if same { base } else { none }}
}

fn (q &BodyQuery) analyze(body &Body, context ?TypeContext,
	template bool) &BoundBody {
	if prior := q.base {
		if voidptr(prior.body) == voidptr(body) { return prior }
	}
	slots := ReceiverSlots{ len: body.inputs.len }
	scope := ReceiverScope{ FileScope: q.FileScope }
	binder := BodyBinder{scope, body, context, slots, []}.scoped()
	count := body.references.len
	mut facts := &BoundBody{
		body:         binder.body
		declarations: q.world.facts.declarations
		receivers:    slots
		elements:     binder.elements
		targets:      []?ReferenceTarget{cap: count}
		open:         []bool{len: if template { count } else { 0 }}
	}
	for ref in body.uses() {
		if q.world.control.checkpoint(ref.index) { return facts }
		target := facts.evaluate(&binder, ref)
		facts.targets << target
		if !template || target != none { continue }
		facts.open[ref.index] = binder.dependent(ref)
	}
	if source := q.source { source.retain_body(facts) }
	return facts
}
