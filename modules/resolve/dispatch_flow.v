module resolve

import hash { wyhash64_c }
import modules.hir { Body, ReferenceId, SymbolId, Write }

struct StoredField {
	id       SymbolId
	receiver ValueType
}

fn (a StoredField) == (b StoredField) bool {
	return a.id == b.id && a.receiver.same(b.receiver)
}

struct Witness {
	value ValueType
	path  []StoredField
}

fn (a Witness) == (b Witness) bool {
	return a.value.same(b.value) && a.path == b.path
}

fn (w &Witness) key(seed u64) u64 {
	mut key := w.value.key(seed)
	for field in w.path {
		id := field.id.owner.hash() + u64(field.id.slot)
		key = field.receiver.key(wyhash64_c(key, id))
	}
	return key
}

fn (w &Witness) actual() ValueType {
	if w.path.len == 0 { return w.value }
	return w.path.last().receiver
}

fn (w Witness) argument(c Callable, index int) &ArgumentValue {
	if !c.unbound { return &ArgumentValue{w, index} }
	if index == 0 { return &ArgumentValue{w, ReceiverInput{}} }
	return &ArgumentValue{w, index - 1}
}

struct WitnessSet {
mut:
	slots map[u64][]int
	items []Witness
}

fn (mut s WitnessSet) insert(w Witness) bool {
	key := w.key(0)
	if s.slots[key].any(s.items[it] == w) { return false }
	s.slots[key] << s.items.len
	s.items << w
	return true
}

type WitnessTable[K] = map[K]&WitnessSet

fn (mut t WitnessTable[K]) include[K](key K, w Witness) bool {
	mut set := t[key] or {
		fresh := &WitnessSet{}
		t[key] = fresh
		fresh
	}
	return set.insert(w)
}

type FieldPath = []StoredField

fn (mut path FieldPath) enter(w &World, id SymbolId, typ ValueType) ? {
	index := w.scope(id.owner.file)?.index
	owner := index.id(index.item(id.owner)?.parent)
	base := w.representation(typ, .receiver)?
	head := base.nominal()?
	if head.owner == owner {
		path << StoredField{id, typ}
		return
	}
	root := MemberBase{w.member_scope(head.owner)?, base.arguments}
	parents := w.promoted(root, .fields)?
	scopes := w.facts.members.scopes
	mut at := -1
	for i, parent in parents {
		if scopes[parent.slot].owner == owner { at = i }
	}
	if at < 0 { return none }
	mut field := id
	for at >= 0 {
		step := parents[at]
		parent := scopes[step.slot].Nominal
		holder := ValueType{parent, hir.nominal_shape, step.arguments}
		path << StoredField{field, holder}
		field = step.field.symbol()
		at = step.parent
	}
	path << StoredField{field, typ}
}

fn (mut path FieldPath) trace(b &BodyBinder, id ReferenceId) ReferenceId {
	mut root := id
	for {
		ref := b.body.reference(root)
		if ref.kind !in [.value, .write, .field] { break }
		base := ref.parent(b.body) or { break }
		receiver := b.member_receiver(ref) or { break }
		owner := receiver.subject_type() or { break }
		query := b.member(ref, receiver) or { break }
		member := query.select(ref.name, .resolve).member or { break }
		if member.kind != .field { break }
		path.enter(b.world, member.id, owner) or { break }
		root = base
	}
	return root
}

fn (p FieldPath) includes(path []StoredField) bool {
	offset := path.len - p.len
	if offset < 0 { return false }
	for i, field in p {
		if path[offset + i].id != field.id { return false }
	}
	return true
}

fn (path FieldPath) select(values []Witness) []Witness {
	if path.len == 0 { return values }
	mut found := []Witness{}
	for proof in values {
		if !path.includes(proof.path) { continue }
		last := proof.path.len - path.len
		found << Witness{proof.value, proof.path[..last]}
	}
	return found
}

fn (p FieldPath) store(proof Witness) ?Witness {
	if p.len == 0 { return proof }
	if p.any(it in proof.path) { return none }
	mut path := []StoredField{cap: proof.path.len + p.len}
	path << proof.path
	path << p
	return Witness{proof.value, path}
}

struct ValueWrite {
	Write
	first int
}

struct ValueHistory {
	path FieldPath
mut:
	values []ValueType
	writes []ValueWrite
}

fn (h &ValueHistory) collect(id ?int, path []StoredField,
	mut set WitnessSet) {
	mut first, mut next := 0, 0
	if i := id {
		first = h.writes[i].first
		next = i + 1
	}
	last := if end := h.writes[next] { end.first } else { h.values.len }
	for value in h.values[first..last] {
		set.insert(Witness{value, path})
	}
}

type Storage = []ValueHistory

fn (mut cells Storage) put(w Witness, change ?Write) {
	for mut slot in cells {
		if slot.path != w.path { continue }
		slot.values << w.value
		return
	}
	mut cell := ValueHistory{ path: w.path, values: [w.value] }
	if edit := change { cell.writes << ValueWrite{edit, 0} }
	cells << cell
}

fn (mut cells Storage) assign(change Write, path FieldPath,
	updates ?&WitnessSet) {
	for mut slot in cells {
		if !path.includes(slot.path) { continue }
		slot.writes << ValueWrite{change, slot.values.len}
	}
	next := updates or { return }
	for proof in next.items {
		stored := path.store(proof) or { continue }
		cells.put(stored, change)
	}
}

fn (cells Storage) at(b &Body, id ReferenceId, path FieldPath) []Witness {
	site := b.reference_range(id) or { return [] }
	mut values := WitnessSet{}
	for cell in cells {
		if !path.includes(cell.path) { continue }
		fields := cell.path[..cell.path.len - path.len]
		state := b.reaching(cell.writes, id, site.start)
		cell.collect(state.definite, fields, mut values)
		for i in state.choices { cell.collect(i, fields, mut values) }
	}
	return values.items
}

struct FlowBuffer {
mut:
	values WitnessTable[int]
	writes map[int]Storage
}

struct ValueFlow {
	binder &BodyBinder
mut:
	buffer &FlowBuffer
}

fn (mut f ValueFlow) write(change Write) {
	b := f.binder
	id := change.target
	mut path := FieldPath{}
	base := path.trace(b, id)
	local, initial := b.body.binding(base) or { return }
	mut cells := f.buffer.writes[local] or {
		mut state := Storage{}
		for proof in f.proofs(initial) { state.put(proof) }
		state
	}
	updates := if set := f.buffer.values[id.index] { set } else { none }
	cells.assign(change, path, updates)
	f.buffer.writes[local] = cells
}

fn (mut f ValueFlow) associate(id ReferenceId, proof Witness) {
	f.buffer.values.include(id.index, proof)
}

fn (mut f ValueFlow) initialize(base ReferenceId, field SymbolId,
	proof Witness) {
	b := f.binder
	owner := b.value(base) or { return }.subject_type() or { return }
	mut path := FieldPath{}
	path.enter(b.world, field, owner) or { return }
	f.associate(base, path.store(proof) or { return })
}

fn (f &ValueFlow) proofs(id ReferenceId) []Witness {
	values := f.buffer.values
	if values.len == 0 { return [] }
	b := f.binder
	mut ref := id
	mut path := FieldPath{}
	for {
		root := path.trace(b, ref)
		if set := values[root.index] { return path.select(set.items) }
		initial, local := b.value_source(root) or { return [] }
		ref = initial
		slot := local or { continue }
		history := f.buffer.writes[slot] or { continue }
		return history.at(b.body, root, path)
	}
	return []
}
