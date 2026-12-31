module resolve

import hash { wyhash64_c }
import modules.hir { ItemId }
import modules.vfs { FileId }

struct ReceiverInput {}

type CallbackKey = string | hir.KeyForm | hir.ItemId

struct CallbackInput {
	key   CallbackKey
	index int
}

type InputSlot = int | ReceiverInput | CallbackInput

struct ArgumentValue {
	Witness
	slot InputSlot
}

fn (arg ArgumentValue) origin(b &BodyBinder) ?hir.ReferenceId {
	slot := arg.slot
	if slot is int {
		origin := b.index.origin(b.body.owner)?
		param := origin.formals[slot] or { return none }
		start := origin.signature.start + param.name.start
		local := b.body.local_sites.at(start)?
		return b.body.types.get(local.id)?.reference()
	}
	for id in b.body.declarations() {
		if b.body.local(id).kind != .receiver { continue }
		return b.body.types.get(id)?.reference()
	}
	return none
}

fn (a ArgumentValue) key(seed u64) u64 {
	pos := match a.slot {
		int { a.slot + 1 }
		ReceiverInput { 0 }
		CallbackInput { a.slot.index + 1 }
	}
	mut key := a.Witness.key(wyhash64_c(seed, u64(pos)))
	if a.slot is CallbackInput {
		term := a.slot.key
		if term is string { key = hash.sum64_string(term, key) }
		if term is ItemId { key = wyhash64_c(key, term.hash()) }
	}
	return key
}

struct DispatchCall {
	owner     ItemId
	arguments ?&Substitution
	input     ?&ArgumentValue
}

fn DispatchCall.generic(args &Substitution) DispatchCall {
	return DispatchCall{args.owner, args, none}
}

fn (s DispatchCall) bucket() u64 {
	mut key := s.owner.hash()
	if input := s.input { key = input.key(key) }
	if args := s.arguments { key = wyhash64_c(key, args.key) }
	return key
}

fn (call DispatchCall) matches(other DispatchCall) bool {
	if call.owner != other.owner { return false }
	if input := call.input {
		argument := other.input or { return false }
		if input.slot != argument.slot { return false }
		if input.Witness != argument.Witness { return false }
	} else if other.input != none {
		return false
	}
	left := call.arguments or { return other.arguments == none }
	right := other.arguments or { return false }
	return left.compare(right) == .compatible
}

struct ReturnSite {
	owner ItemId
	at    hir.ReferenceId
}

struct Invocation {
	call   DispatchCall
	output ?ReturnSite
}

fn (a Invocation) == (b Invocation) bool {
	return a.output == b.output && a.call.matches(b.call)
}

@[heap]
struct CallMemo {
	DispatchCall
mut:
	facts ?DispatchFacts
}

fn (c &CallMemo) changed(changes map[FileId]map[int]bool) bool {
	if c.owner.ordinal in changes[c.owner.file] { return true }
	facts := c.facts or { return false }
	return facts.keys.any(it.ordinal in changes[it.file])
}

fn (c &CallMemo) cache_cost() uint {
	mut bytes := sizeof(CallMemo) - sizeof(DispatchFacts)
	if input := c.input {
		bytes += sizeof(ArgumentValue)
		bytes += uint(input.path.cap) * sizeof(StoredField)
	}
	if facts := c.facts { bytes += facts.cache_cost() }
	return bytes
}

type CallCache = Buckets[u64, &CallMemo]

fn (m &CallCache) cache_cost() uint {
	mut bytes := uint(m.len) * (sizeof(u64) + sizeof([]&CallMemo))
	for _, calls in m {
		bytes += uint(calls.cap) * sizeof(&CallMemo)
		for call in calls { bytes += call.cache_cost() }
	}
	return bytes
}

fn (m &CallCache) find(key u64, call DispatchCall) ?&CallMemo {
	rows := m[key] or { return none }
	for row in rows {
		if row.matches(call) { return row }
	}
	return none
}
