module resolve

import modules.hir { BodyEffects, Ids, ReferenceId, TypeCheck }

struct DispatchFrame {
	tail   Ids[ReferenceId]
	fields ?FieldLoop
}

struct DispatchRun {
	BodyEffects
	ValueFlow
	static_types bool
	sites        []bool
mut:
	scan  &DispatchScan
	stack []DispatchFrame
}

fn (mut r DispatchRun) visit(input ?&ArgumentValue,
	returned ?[]ReturnValue) ! {
	r.buffer.values.clear()
	r.buffer.writes.clear()
	if seed := input {
		root := seed.origin(r.binder) or { return }
		r.associate(root, seed.Witness)
	}
	if outputs := returned {
		for seed in outputs { r.associate(seed.at, seed.value) }
	}
	mut region := r.binder.body.uses()
	values := r.binder.values
	if values is &BoundBody { return r.effects(region, values.BodyCalls) }
	for {
		mut rest := region
		control := r.evaluate(mut rest)
		r.binder.world.control.poll(0)!
		r.effects(region.taken(rest), r.scan.active)!
		region = r.resume(control, mut rest) or { break }
	}
}

fn (mut r DispatchRun) resume(control ?ReferenceId,
	mut rest Ids[ReferenceId]) ?Ids[ReferenceId] {
	if id := control {
		ref := r.binder.body.reference(id)
		if ref.kind == .comptime_branch { return r.branch(id, mut rest) }
		loop := FieldLoop.from(r.binder, id, mut rest) or { return rest }
		r.stack << DispatchFrame{rest, loop}
	}
	if r.stack.len == 0 { return none }
	frame := r.stack.pop()
	mut loop := frame.fields or { return frame.tail }
	field := loop.fields.next() or { return frame.tail }
	loop.output.value = field
	r.stack << DispatchFrame{frame.tail, loop}
	return loop.body
}

fn (mut r DispatchRun) branch(id ReferenceId,
	mut rest Ids[ReferenceId]) Ids[ReferenceId] {
	body := r.binder.body
	test := body.branch(id)
	match_type := r.matches(test) or { return rest }
	active := body.split_scope(body.reference(id).scope, mut rest)
	if match_type == test.invert { return rest }
	if other := test.alternative { body.split_scope(other, mut rest) }
	r.stack << DispatchFrame{ tail: rest }
	return active
}

fn (r DispatchRun) matches(test hir.BranchTest) ?bool {
	b := r.binder
	subject := b.value(test.subject)?
	if subject is bool && test.pattern == none { return subject }
	pattern := test.pattern?
	typ := subject.subject_type()?
	if typ.head is hir.SymbolId { return none }
	value := b.world.representation(typ, .value)?
	if pattern is string { return value.in_group(pattern) }
	want := b.tested(pattern as hir.TestedType)?
	expected := b.world.representation(want, .value)?
	if expected.head is hir.SymbolId { return none }
	if value.same(expected) { return true }
	head := expected.nominal() or { return false }
	if head.kind != .interface_type { return false }
	if expected.shape.head() != .nominal { return none }
	contract := b.world.contract(head.owner, expected.arguments)?
	return contract.implementation(value, none) != none
}

fn (mut r DispatchRun) evaluate(mut refs Ids[ReferenceId]) ?ReferenceId {
	b := r.binder
	mut active := &r.scan.active
	active.instances.clear()
	active.calls.clear()
	for {
		id := refs.next()?
		if b.world.control.checkpoint(id.index) { return none }
		kind := b.body.reference(id).kind
		if kind in [.field_iteration, .comptime_branch] { return id }
		open := r.sites.len > 0 && r.sites[id.index]
		mut slot := b.output(id)
		if !open && slot == none && !kind.implicit_call() { continue }
		if slot != none { slot.value = none }
		target := active.evaluate(b, id) or { continue }
		if open { r.bind(id, target) }
	}
	return none
}

fn (mut r DispatchRun) effects(region Ids[ReferenceId],
	sites &BodyCalls) ! {
	b := r.binder
	if r.static_types {
		for args in sites.instances { r.scan.specialize(args) }
	}
	for i, check in r.checks {
		b.world.control.poll(i)!
		id := check.site() or { continue }
		if !region.includes(id) { continue }
		r.apply(check)!
	}
	for id in sites.calls {
		value := b.value(id) or { continue }
		callee := value as Callable
		if r.static_types { r.invoke(callee, id, none) }
		if r.buffer.values.len > 0 { r.receiver(id, callee) }
	}
	for test in b.body.bounds {
		if !region.includes(test.subject) { continue }
		actual, want := b.type_test(test) or { continue }
		if r.static_types && r.scan.observe(actual, want) { continue }
		r.prove(test.subject, actual, want, none)
	}
}

fn (mut r DispatchRun) receiver(id ReferenceId, callee Callable) {
	if callee.unbound { return }
	body := r.binder.body
	ref := body.reference(body.origin(id))
	root := ref.parent(body) or { return }
	for proof in r.proofs(root) {
		target := r.scan.method(callee, proof.actual()) or { continue }
		if proof.path.len == 0 && target.arguments == none { continue }
		input := &ArgumentValue{proof, ReceiverInput{}}
		r.invoke(target, id, input)
	}
}

fn (mut r DispatchRun) bind(id ReferenceId, target ReferenceTarget) {
	body := r.binder.body
	range := body.reference_range(id) or { return }
	kind := body.reference(id).occurrence(body)
	use := hir.Occurrence{body.owner.file, range, kind}
	mut calls := &r.scan.row.calls
	if target is hir.SymbolId && target.kind == .declaration {
		calls << BoundUse{target, use}
	}
	if target is MemberSet {
		for symbol in target { calls << BoundUse{symbol, use} }
	}
}

fn (mut r DispatchRun) apply(check TypeCheck) ! {
	r.assignment(check)
	for r.scan.extra.len > 0 {
		r.binder.world.control.poll(r.scan.extra.len)!
		next := r.scan.extra.pop()
		r.assignment(next)
	}
	dest := check.expected.source
	if dest is hir.Write { r.write(dest) }
}

fn (mut r DispatchRun) assignment(check TypeCheck) {
	b := r.binder
	expected := b.expected_type(check.expected) or {
		r.indirect(check)
		return
	}
	actual := b.instance(check.actual) or {
		check.expand(b.body, mut r.scan.extra)
		return
	}
	if check.actual !is hir.ValueOrigin { return }
	id := check.actual.reference() or { return }
	r.prove(id, actual, expected, check.expected.source)
}

fn (mut r DispatchRun) indirect(check TypeCheck) {
	arg := check.expected.source
	if arg !is hir.ArgumentSlot { return }
	b := r.binder
	ref := arg.callee.reference() or { return }
	root := b.body.origin(ref)
	owner := b.constant(root) or { return }
	slot := CallbackInput{b.callback_key(b.body.key(root)), arg.index}
	at := check.site() or { return }
	mut values := r.proofs(at)
	if values.len == 0 && r.static_types {
		actual := b.instance(check.actual) or { return }
		values = [Witness{ value: actual }]
	}
	for proof in values {
		input := &ArgumentValue{proof, slot}
		call := DispatchCall{ owner: owner, input: input }
		r.scan.row.instances << Invocation{ call: call }
	}
}

fn (mut r DispatchRun) prove(id ReferenceId, actual ValueType,
	expected ValueType, dest ?hir.TypeSource) {
	for proof in r.proofs(id) {
		if !r.scan.accepts(expected, proof) { continue }
		if dest != none { r.forward(dest, proof) }
	}
	if !r.static_types { return }
	if !r.scan.observe(expected, actual) { return }
	if dest != none { r.forward(dest, Witness{ value: actual }) }
}

fn (mut r DispatchRun) forward(dest hir.TypeSource, proof Witness) {
	b := r.binder
	if dest is hir.FieldIndex {
		field := b.field_at(dest) or { return }
		r.initialize(dest.receiver, field.id, proof)
		return
	}
	if dest is hir.Write {
		r.associate(dest.target, proof)
		return
	}
	if dest is hir.ValueOrigin {
		id := dest.reference() or { return }
		mut path := FieldPath{}
		base := path.trace(b, id)
		r.associate(base, path.store(proof) or { return })
		return
	}
	if dest is hir.FieldUpdate {
		step := proof.path[proof.path.len - 1] or { return }
		field := step.id
		item := b.world.item(field.owner) or { return }
		if item.names[field.slot] in dest.replaced { return }
		r.associate(dest.receiver, proof)
		return
	}
	if dest is hir.ResultSlot {
		if dest.arity == 1 { r.scan.row.outputs << proof }
		return
	}
	if dest !is hir.ArgumentSlot { return }
	ref := dest.callee.reference() or { return }
	callee := b.projected(dest.callee) or { return }
	if callee is TypeReceiver {
		r.associate(ref, proof)
		return
	}
	if callee !is Callable { return }
	input := proof.argument(callee, dest.index)
	r.invoke(callee, ref, input)
}

fn (mut r DispatchRun) invoke(callee Callable, ref ReferenceId,
	input ?&ArgumentValue) {
	b := r.binder
	args := callee.arguments
	if args != none && args.extent == none { return }
	call := DispatchCall{callee.owner, args, input}
	result := b.world.value_type(call.owner, call.arguments)
	tracked := result != none && r.scan.carries(result)
	if !tracked && input == none { return }
	output := if tracked {
		ReturnSite{b.body.owner, ref}
	} else {
		none
	}
	r.scan.row.instances << Invocation{call, output}
}
