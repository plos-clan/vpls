module resolve

import modules.ast { Children, TypeRef }
import modules.hir {
	Body,
	BodyLowering,
	ReferenceId,
	Item,
	DeclarationHeader,
	ItemId,
	Span,
	TypeCheck,
}
import modules.syntax { Element }
import modules.vfs { FileId }

struct DispatchFacts {
mut:
	uses      []&Conformance
	instances []Invocation
	outputs   []Witness
	calls     []BoundUse
	keys      []ItemId
}

fn (f &DispatchFacts) cache_cost() uint {
	mut bytes := sizeof(DispatchFacts)
	bytes += uint(f.keys.cap) * sizeof(ItemId)
	bytes += uint(f.uses.cap) * sizeof(&Conformance)
	bytes += uint(f.instances.cap) * sizeof(Invocation)
	bytes += uint(f.outputs.cap) * sizeof(Witness)
	return bytes + uint(f.calls.cap) * sizeof(BoundUse)
}

fn (a &DispatchFacts) same_roots(b &DispatchFacts) bool {
	if a.calls != b.calls || a.instances != b.instances { return false }
	if a.uses.len != b.uses.len { return false }
	for slot, proof in a.uses {
		other := b.uses[slot]
		if !proof.matches(other.expected, other.actual) { return false }
	}
	return true
}

struct DispatchScan {
	ContractResolver
mut:
	query    &DispatchQuery
	bodies   BodyLowering
	buffer   BindingBuffer
	flow     FlowBuffer
	active   BodyCalls
	row      DispatchFacts
	covered  hir.BodyRanges
	checked  map[&Body]&BoundBody
	extra    []TypeCheck
	carriers map[&Item]bool
}

fn (mut q DispatchScan) file(id FileId) !DispatchFacts {
	file := q.world.scope(id) or { return error('missing source') }
	source := file.body_source() or { return error('missing bodies') }
	root := source.syntax_region(hir.BodyId(0), q.world.control)!
	span := Span{root.start, root.end}
	q.row = DispatchFacts{}
	q.covered.clear()
	file.index.walk(root, q.world.control, mut q, span)!
	q.row.outputs = []
	return q.row
}

fn (mut q DispatchScan) visit(header DeclarationHeader, owner ItemId) ! {
	if q.covered.covers(header.syntax.start) { return }
	q.inspect(DispatchCall{ owner: owner }, header.syntax)!
}

fn (mut q DispatchScan) expand(mut call CallMemo) !DispatchFacts {
	q.row = DispatchFacts{}
	q.inspect(call.DispatchCall, none)!
	q.world.control.poll(0)!
	call.facts = q.row
	return q.row
}

fn (mut q DispatchScan) inspect(call DispatchCall, node ?Element,
	returned ?[]ReturnValue) ! {
	owner := call.owner
	file := q.world.scope(owner.file) or { return }
	item := file.index.item(owner) or { return }
	if item.modifiers.has(.conditional) { return }
	if node != none && item.is_template() { return }
	if node != none {
		clause := node.lookup(.implements_clause)
		if clause != none { q.explicit(clause, owner) }
	}
	input := file.body_query(owner)
	plan := if input.base != none {
		input.base.body
	} else if saved := q.query.templates[item] {
		saved
	} else {
		source := input.source or { return }
		id := hir.BodyId(owner.ordinal)
		region := node or { source.syntax_region(id, q.world.control)! }
		q.bodies.body(region, owner) or { return }
	}
	if node == none { q.query.templates[item] = plan }
	if node != none { q.covered << plan.range }
	q.bind(input, call, plan, returned)!
}

fn (mut q DispatchScan) bind(unit BodyQuery, call DispatchCall,
	body &Body, returned ?[]ReturnValue) ! {
	file := unit.FileScope
	effects := body.effects or { return }
	args := call.arguments
	if call.input != none && call.input.slot is CallbackInput {
		q.callbacks(file, body, call.input)
		return
	}
	if body.inputs.len == 0 && args == none { return }
	context := TypeContext.from(file.index, body.owner)
	static_types := call.input == none && returned == none
	item := file.index.item(body.owner) or { return }
	template := body.specializes(item)
	open := static_types && template
	focus := args == none && body.owner.file == q.query.file
	mut base := unit.base
	if open && base == none { base = q.checked[body] or { none } }
	if base == none && (open || focus) {
		ready := unit.analyze(body, context, template)
		base = ready
		if open { q.checked[body] = ready }
	}
	sites := if open && base != none { base.open } else { []bool{} }
	binder := if args == none && base != none && !base.control {
		base.binder(file, context)
	} else {
		q.buffer.binder(file, body, context, args)
	}
	mut run := DispatchRun{
		ValueFlow:    ValueFlow{&binder, &q.flow}
		static_types: static_types
		sites:        sites
		BodyEffects:  *effects
		scan:         &q
	}
	run.visit(call.input, returned)!
}

fn (mut q DispatchScan) callbacks(file FileScope, body &Body,
	input &ArgumentValue) {
	slot := input.slot as CallbackInput
	table := body.effects or { return }.callbacks or { return }
	key := q.key_value(slot.key)
	active := table.select(key) or { q.match_keys(file, body, key) }
	for id in active {
		b := ReferenceCursor{body, id}.bind(file, none)
		next := CallbackInput{b.callback_key(body.key(id)), slot.index}
		arg := &ArgumentValue{input.Witness, next}
		call := q.callback(&b, id, arg) or { continue }
		q.row.instances << Invocation{ call: call }
	}
}

fn (mut q DispatchScan) key_value(key CallbackKey) hir.CollectionKey {
	if key is string { return key }
	if key is hir.KeyForm { return key }
	return q.literal(key as ItemId) or { return hir.KeyForm.dynamic }
}

fn (mut q DispatchScan) literal(owner ItemId) ?string {
	q.row.keys << owner
	source := q.world.scope(owner.file)?.body_source()?
	id := hir.BodyId(owner.ordinal)
	node := source.syntax_region(id, q.world.control) or { return none }
	expr := node.after(.assign)?.only_node()?
	return hir.Literal.key(expr)
}

fn (mut q DispatchScan) match_keys(file FileScope, body &Body,
	key hir.CollectionKey) []ReferenceId {
	table := body.effects or { return [] }.callbacks or { return [] }
	mut possible := []ReferenceId{}
	for entry in table.unresolved {
		b := ReferenceCursor{body, entry.id}.bind(file, none)
		candidate := q.key_value(b.callback_key(entry.key))
		if candidate == key { return [entry.id] }
		if candidate is hir.KeyForm { possible << entry.id }
	}
	return possible
}

fn (mut q DispatchScan) callback(b &BodyBinder, id ReferenceId,
	arg &ArgumentValue) ?DispatchCall {
	if owner := b.constant(id) { return DispatchCall{owner, none, arg} }
	index := (arg.slot as CallbackInput).index
	value := b.value(id)?
	if value !is Callable { return none }
	method := value as Callable
	params := method.parameters(q.world)?
	if !q.accepts(params.type_at(index)?, arg.Witness) { return none }
	bound := arg.Witness.argument(method, index)
	return DispatchCall{method.owner, method.arguments, bound}
}

fn (mut q DispatchScan) specialize(args &Substitution) {
	if proofs := args.proofs { q.row.uses << proofs.uses }
	if args.extent == none { return }
	item := q.world.item(args.owner) or { return }
	if !item.is_template() { return }
	q.row.instances << Invocation{ call: DispatchCall.generic(args) }
}

fn (mut q DispatchScan) explicit(clause Element, owner ItemId) {
	env := q.world.type_scope(owner, none, .template) or { return }
	kind := NominalKind.owner(env.context.item()) or { return }
	actual := Nominal{owner, kind}.template(env.context.index)
	for typ in Children.new[TypeRef](clause) {
		hint := hir.TypeHint.parse(typ) or { continue }
		expected := env.instantiate(hint) or { continue }
		q.observe(expected, actual)
	}
}

fn (mut q DispatchScan) accepts(want ValueType, proof Witness) bool {
	actual := proof.actual()
	if proof.path.len == 0 || q.world.interface_type(want) != none {
		return q.observe(want, actual)
	}
	pair := TypePair{q.world, want, actual}
	return pair.assign(.argument) != .mismatch
}

fn (mut q DispatchScan) observe(want ValueType, value ValueType) bool {
	typ := q.world.interface_type(want) or { return false }
	shape := value.shape.dereferenced()
	fit := shape.strip(typ.shape) or { return false }
	if !fit.known { return false }
	candidate := ValueType{ ...value, shape: fit.remainder }
	actual := q.world.concrete(candidate) or { return false }
	spec := ValueType{ ...typ, shape: hir.nominal_shape }
	q.row.uses << q.verify(spec, actual) or { return false }
	return true
}

fn (mut q DispatchScan) carries(value ValueType) bool {
	base := q.world.representation(value, .receiver) or { return false }
	head := base.nominal() or { return false }
	if head.kind != .aggregate { return head.kind == .interface_type }
	item := q.world.item(head.owner) or { return false }
	if cached := q.carriers[item] { return cached }
	found := q.carries_interface(base)
	q.carriers[item] = found
	return found
}

fn (q &DispatchScan) carries_interface(first ValueType) bool {
	mut pending := [first]
	mut seen := map[&Item]bool{}
	for pending.len > 0 {
		value := pending.pop()
		typ := q.world.representation(value, .receiver) or { continue }
		if typ.head is hir.SymbolId { return true }
		head := typ.nominal() or { continue }
		if head.kind == .interface_type { return true }
		if head.kind != .aggregate { continue }
		index := q.world.scope(head.owner.file) or { continue }.index
		item := index.item(head.owner) or { continue }
		if item in seen { continue }
		seen[item] = true
		if q.carriers[item] { return true }
		if item in q.carriers { continue }
		fields := q.world.fields(head.template(index)) or { continue }
		for field in fields { pending << field.typ }
	}
	return false
}
