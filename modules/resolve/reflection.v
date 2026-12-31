module resolve

import modules.hir { Ids, ItemChildren, ReferenceId, ValueOrigin }

struct ReflectedField {
	owner ValueType
	typ   ValueType
	item  &hir.Item
}

fn (field ReflectedField) property(name string) ?MemberReceiver {
	return match name {
		'name' { MemberReceiver(field) }
		'typ' { MemberReceiver(TypeReceiver{field.typ}) }
		'is_embed' { MemberReceiver(field.item.kind == .embedded_type) }
		'is_pub' { MemberReceiver(field.item.modifiers.has(.exported)) }
		'is_mut' { MemberReceiver(field.item.modifiers.has(.mutable)) }
		else { none }
	}
}

fn ReflectedField.project(b &BodyBinder,
	inputs []hir.ValueInput) ?MemberReceiver {
	if inputs.len != 2 { return none }
	value := b.instance(inputs[0])?
	key := inputs[1]
	if key !is ValueOrigin { return none }
	field := b.projected(key)?
	if field !is ReflectedField { return none }
	owner := b.world.representation(value, .receiver)?
	if !owner.same(field.owner) { return none }
	return MemberReceiver(field.typ)
}

struct Fields {
	world &World
	owner ValueType
	index &hir.Index
mut:
	items ItemChildren
}

fn (w &World) fields(owner ValueType) ?Fields {
	id := owner.nominal()?.owner
	index := w.scope(id.file)?.index
	slot := index.slot(id)?
	return Fields{w, owner, index, index.children(slot, w.control)}
}

fn (mut fields Fields) next() ?ReflectedField {
	for {
		slot := fields.items.next()?
		item := &fields.index.surface.items[slot]
		if item.modifiers.has(.conditional) { continue }
		id := fields.index.id(slot)
		args := fields.owner.arguments
		typ := fields.world.value_type(id, args) or { continue }
		return ReflectedField{fields.owner, typ, item}
	}
	return none
}

struct FieldLoop {
	body Ids[ReferenceId]
mut:
	output &ReceiverSlot
	fields Fields
}

fn FieldLoop.from(b &BodyBinder, id ReferenceId,
	mut tail Ids[ReferenceId]) ?FieldLoop {
	ref := b.body.reference(id)
	body := b.body.split_scope(ref.scope, mut tail)
	receiver := b.member_receiver(ref)?
	if receiver !is TypeReceiver { return none }
	owner := b.world.representation(receiver.ValueType, .receiver)?
	if owner.shape.head() != .nominal { return none }
	head := owner.nominal()?
	if head.kind != .aggregate { return none }
	return FieldLoop{body, b.output(id)?, b.world.fields(owner)?}
}
