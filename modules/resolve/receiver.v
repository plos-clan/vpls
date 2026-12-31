module resolve

import modules.hir { SymbolId, ValueUse }

struct ReceiverScope {
	FileScope
	instance_args ?&Substitution
}

fn (s ReceiverScope) member_module(value ValueType) int {
	args := s.instance_args or { return s.module }
	head := value.nominal() or { return s.module }
	for arg in args.types {
		typ := arg or { continue }
		if typ.head != value.head { continue }
		return s.world.slots[head.owner.file].module
	}
	return s.module
}

fn (s ReceiverScope) project(receiver MemberReceiver,
	use ValueUse) ?MemberReceiver {
	w := s.world
	if receiver is hir.Never { return receiver }
	if receiver is CallResults {
		if !receiver.layer.unwraps(use) { return none }
		return MemberReceiver(CallResults{ ...receiver, layer: .nominal })
	}
	if receiver is ValueType {
		if use == .function { return TypedCall{ result: receiver } }
		return MemberReceiver(s.project_type(receiver, use)?)
	}
	if receiver is VariantConstructor {
		return MemberReceiver(w.variant_projection(receiver, use)?)
	}
	if use in [.application, .specialize] { return receiver }
	if use == .index && receiver is Callable { return receiver }
	if receiver is TypedCall {
		if use != .call { return none }
		return MemberReceiver(receiver.result?)
	}
	if receiver is Callable {
		if use != .call { return none }
		return receiver.result(w)
	}
	if receiver !is TypeReceiver { return none }
	typ := receiver.ValueType
	if use == .call { return MemberReceiver(typ) }
	if use !in [.typed, .construct] { return none }
	if use == .construct && !w.constructible(typ) { return none }
	return MemberReceiver(typ)
}

fn (s ReceiverScope) implicit(value ValueType,
	name string) ?BoundDefinition {
	if value.shape.dereferenced().head() != .nominal { return none }
	head := value.nominal()?
	root := MemberBase{s.world.member_scope(head.owner)?, value.arguments}
	query := MemberQuery{ kind: .method, access: .implicit, name: name }
	reach := if name == '==' { MemberReach.direct } else { .promoted }
	method := query.search(s.world, root, reach).member?
	owner := method.id.owner
	item := s.world.item(owner)?
	arity := match name {
		'next' { 0 }
		'[]=' { 2 }
		else { 1 }
	}
	if item.formals.len != arity { return none }
	args := method.arguments
	if args == none && item.parameters?.names.len > 0 { return none }
	if args != none && args.types.any(it == none) { return none }
	return method
}

fn (s ReceiverScope) project_type(typ ValueType, use ValueUse) ?ValueType {
	index := use in [.index, .application, .checked_index]
	if index {
		method := s.implicit(typ, '[]')
		if method != none { return method.result(s.world) }
	}
	w := s.world
	nominal := typ.nominal() or { return typ.project(use) }
	if nominal.kind != .alias || use == .address {
		return typ.project(use)
	}
	base := w.representation(typ, .value)?
	if !index || base.shape.head() != .reference {
		return base.project(use)
	}
	pointee := base.project(.dereference)?
	target := w.representation(pointee, .value)?
	return match target.shape.head() {
		.array, .fixed_array, .map { target.project(use) }
		else { pointee }
	}
}

fn (s ReceiverScope) members(receiver MemberReceiver,
	role hir.ReferenceKind) ?MemberLookup {
	w := s.world
	mut typ := receiver.subject_type()?
	head := typ.head
	open := head is SymbolId && typ.shape.dereferenced().head() == .nominal
	if open { typ = w.bound(head as SymbolId)? }
	instance := receiver is ValueType
	owner := if instance {
		s.member_owner(typ)
	} else {
		if typ.shape.dereferenced().head() != .nominal { return none }
		typ.nominal()
	}
	use := MemberUse.from(receiver, role, owner)?
	fields := use.access in [.initializer, .layout]
	view := if fields { TypeView.initializer } else { .receiver }
	mut base := w.representation(typ, view)
	if fields && base?.nominal()?.kind != .aggregate { return none }
	root := if owner != none {
		MemberBase{w.member_scope(owner.owner)?, typ.arguments}
	} else {
		none
	}
	promote := instance || role == .field
	reach := if promote { MemberReach.promoted } else { .aliases }
	if open { base = none }
	lookup := MemberLookup{
		MemberUse: use
		world:     w
		root:      root
		module_id: s.member_module(typ)
		reach:     reach
		base:      base
	}
	if root == none && lookup.container() == none { return none }
	return lookup
}
