module resolve

import modules.hir { ItemId, ReferenceId }
import modules.vfs { FileId }

type DispatchDomain = map[vfs.FileId]bool

fn (files &DispatchDomain) touches(call DispatchCall) bool {
	if call.owner.file in files { return true }
	mut args := call.arguments or { return false }
	mut stack := []&Substitution{}
	for {
		if files.intersects(args, mut stack) { return true }
		if stack.len == 0 { return false }
		args = stack.pop()
	}
	return false
}

fn (files &DispatchDomain) intersects(args &Substitution,
	mut nested []&Substitution) bool {
	for entry in args.types {
		value := entry or { continue }
		head := value.nominal() or { continue }
		if head.owner.file in files { return true }
		if child := value.arguments { nested << child }
	}
	return false
}

struct ReturnValue {
	at    ReferenceId
	value Witness
}

struct Caller {
	owner ItemId
	frame int
mut:
	received WitnessTable[int]
	pending  []ReturnValue
}

struct ReturnUse {
	caller &Caller
	at     ReferenceId
}

struct DispatchWork {
	DispatchScan
	index  &DispatchIndex
	domain DispatchDomain
	shared ?SharedDispatch
	focus  ?int
mut:
	relations Conformances
	hits      []BoundUse
	reads     Buckets[FileId, int]
	seen      map[&Conformance]bool
	pending   []Expansion[&CallMemo]
	calls     CallCache
	waiting   Buckets[&CallMemo, ReturnUse]
	answers   WitnessTable[&CallMemo]
	ready     []&Caller
}

fn (mut q DispatchWork) analyze(roots []FileId) ! {
	mut index := q.index
	for id in roots {
		q.world.control.poll(0)!
		row := q.prior_file(id) or { q.file(id)! }
		index.files[id] = row
		q.reads[id] = []int{}
		q.include(row, -1)!
	}
	for frame := 0; frame < q.pending.len; frame++ {
		q.world.control.poll(frame)!
		mut call := q.pending[frame].value
		owner := call.owner
		q.reads[owner.file] << owner.ordinal
		row := call.facts or { q.expand(mut call)! }
		q.include(row, frame)!
		if frame + 1 < q.pending.len { continue }
		for q.ready.len > 0 { q.resume()! }
	}
}

fn (q &DispatchWork) prior_file(id FileId) ?DispatchFacts {
	if row := q.index.files[id] { return row }
	prior := q.shared?
	if id in prior.changed { return none }
	return prior.index.files[id] or { none }
}

fn (q &DispatchWork) prior_call(key u64, call DispatchCall) ?&CallMemo {
	if row := q.index.calls.find(key, call) { return row }
	if call.input != none { return none }
	prior := q.shared?
	row := prior.index.calls.find(key, call)?
	if prior.changed.touches(call) { return none }
	return row
}

fn (mut q DispatchWork) include(row &DispatchFacts, frame int,
	replay ?&Caller) ! {
	q.hits << row.calls
	for id in row.keys { q.reads[id.file] << id.ordinal }
	for i, use in row.uses {
		q.world.control.poll(i)!
		q.check(use, frame)
	}
	mut caller := replay
	for request in row.instances {
		callee := q.enqueue(request.call, frame) or { continue }
		site := request.output or { continue }
		if caller != none && caller.owner != site.owner { caller = none }
		active := caller or { &Caller{ owner: site.owner, frame: frame } }
		caller = active
		q.listen(callee, ReturnUse{active, site.at})
	}
	if frame < 0 || row.outputs.len == 0 { return }
	call := q.pending[frame].value
	for value in row.outputs { q.publish(call, value) }
}

fn (q &DispatchWork) interested(typ ValueType) bool {
	module_id := q.focus or { return true }
	head := typ.nominal() or { return false }
	w := q.world
	if w.slots[head.owner.file].module == module_id { return true }
	root := w.member_scope(head.owner) or { return false }
	base := MemberBase{root, typ.arguments}
	parents := w.promoted(base, .methods) or { return false }
	for parent in parents {
		owner := w.facts.members.scopes[parent.slot].owner
		if w.slots[owner.file].module == module_id { return true }
	}
	return false
}

fn (mut q DispatchWork) enqueue(call DispatchCall, parent int) ?&CallMemo {
	if input := call.input {
		if !q.interested(input.value) { return none }
	} else if !q.domain.touches(call) {
		return none
	}
	key := call.bucket()
	if known := q.calls.find(key, call) { return known }
	if args := call.arguments {
		if !args.expands(q.pending, parent) { return none }
	}
	memo := q.prior_call(key, call) or { &CallMemo{ DispatchCall: call } }
	q.calls.add(key, memo)
	q.pending << Expansion[&CallMemo]{memo, parent}
	return memo
}

fn (mut q DispatchWork) check(use &Conformance, parent int) {
	if use in q.seen { return }
	q.seen[use] = true
	for pair in use.pairs {
		q.relations.record(pair)
		args := pair.args or { continue }
		q.enqueue(DispatchCall.generic(args), parent) or { continue }
	}
}

fn (mut q DispatchWork) listen(call &CallMemo, next ReturnUse) {
	q.waiting.add(call, next)
	known := q.answers[call] or { return }
	for value in known.items { q.deliver(next, value) }
}

fn (mut q DispatchWork) publish(call &CallMemo, value Witness) {
	if !q.interested(value.value) { return }
	if !q.answers.include(call, value) { return }
	targets := q.waiting[call] or { return }
	for next in targets { q.deliver(next, value) }
}

fn (mut q DispatchWork) deliver(next ReturnUse, value Witness) {
	mut caller := next.caller
	if !caller.received.include(next.at.index, value) { return }
	if caller.pending.len == 0 { q.ready << caller }
	caller.pending << ReturnValue{next.at, value}
}

fn (mut q DispatchWork) resume() ! {
	q.world.control.poll(0)!
	mut caller := q.ready.pop()
	frame := caller.frame
	owner := caller.owner
	if frame < 0 { q.reads[owner.file] << owner.ordinal }
	args := if frame < 0 { none } else { q.pending[frame].value.arguments }
	call := DispatchCall{owner, args, none}
	q.row = DispatchFacts{}
	q.inspect(call, none, caller.pending)!
	caller.pending.clear()
	q.include(q.row, frame, caller)!
}
