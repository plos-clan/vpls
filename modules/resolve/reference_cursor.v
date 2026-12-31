module resolve

import modules.ast { FieldArgument }
import modules.hir {
	Body,
	ReferenceId,
	Span,
	SymbolId,
}

@[noinit]
pub struct ReferenceCursor {
pub:
	body &Body
	id   ReferenceId
}

pub fn ReferenceCursor.at(body &Body, offset int) ?ReferenceCursor {
	site := body.reference_sites.at(offset)?
	return ReferenceCursor{body, site.id}
}

fn (s ReferenceCursor) bind(at FileScope, edit ?FieldArgument) BodyBinder {
	query := &ReceiverQuery{ focus: s.id, edit: edit }
	context := TypeContext.from(at.index, s.body.owner)
	scope := ReceiverScope{ FileScope: at }
	binder := BodyBinder{scope, s.body, context, query, []}
	return binder.scoped()
}

fn (s ReferenceCursor) parameter(entry hir.LocalEntry, name hir.TypeName,
	env TypeEnvironment) ?ValueType {
	if name.qualifier != '' { return none }
	id := s.body.names_at(s.id).binding(entry)?
	local := s.body.local(id)
	if local.kind != .type_parameter { return none }
	if local.scope != hir.root_scope { return none }
	symbol := env.context.parameter(name.name)?
	return ValueType.parameter(symbol, name.shape, env.substitution)
}

type MemberSet = []SymbolId

@[noinit]
pub struct MemberSite {
	ReferenceCursor
pub:
	selection Span
	targets   []SymbolId
}

fn (site MemberSite) external(mut uses []BoundUse) {
	file := site.body.owner.file
	kind := site.body.reference(site.id).occurrence(site.body)
	use := hir.Occurrence{file, site.selection, kind}
	for id in site.targets {
		if id.owner.file != file { uses << BoundUse{id, use} }
	}
}

struct ReceiverQuery {
	focus ?ReferenceId
	edit  ?FieldArgument
mut:
	output  ReceiverSlot
	values  map[int]?MemberReceiver
	pending []ReferenceId
	active  ?ReferenceId
}

fn (mut q ReceiverQuery) read(id ReferenceId,
	binder &BodyBinder) ?MemberReceiver {
	if id.index in q.values { return q.values[id.index] }
	if parent := q.active {
		if id.index < parent.index { q.pending << id }
		return none
	}
	q.pending << id
	defer {
		q.active = none
		q.pending.clear()
	}
	for step := 0; q.pending.len > 0; step++ {
		if binder.world.control.checkpoint(step) { return none }
		last := q.pending.last()
		if last.index in q.values {
			q.pending.delete_last()
			continue
		}
		q.active = last
		depth := q.pending.len
		q.output.value = none
		binder.target(last) or {}
		if q.pending.len != depth { continue }
		q.values[last.index] = q.output.value
		q.pending.delete_last()
	}
	return q.values[id.index]
}
