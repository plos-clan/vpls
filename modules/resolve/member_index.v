module resolve

import modules.ast { DeclarationKind }
import modules.hir { Index, Item, ItemId }
import modules.task { Control }
import modules.sequence { SortedStrings }

struct MemberScope {
	Nominal
mut:
	names   ?&MemberNames
	parents ?[]EmbeddedScope = []EmbeddedScope{}
}

struct MemberBase {
	slot      int
	arguments ?&Substitution
}

struct MemberEntry {
	definition Definition
	previous   ?int
}

struct MemberNames {
mut:
	entries  map[string]int
	variants []MemberEntry
	names    SortedStrings
	complete bool = true
}

fn (mut s MemberNames) append(name string, definition Definition) {
	key := definition.kind.member_name(name)
	previous := if slot := s.entries[key] { ?int(slot) } else { none }
	s.entries[key] = s.variants.len
	s.variants << MemberEntry{definition, previous}
}

fn (mut names MemberNames) embedded(kind NominalKind, index &Index, slot int) {
	item := index.surface.items[slot]
	if kind != .aggregate || item.names.len != 1 { return }
	id := index.declaration(index.id(slot), 0) or { return }
	decl := Definition{id, .field, item.modifiers | .exported}
	names.append(item.names[0], decl)
}

fn (mut names MemberNames) method(world &World, owner ItemId, receiver ItemId) {
	caller := world.scope(owner.file) or { return }
	index := caller.index
	item := index.item(owner) or { return }
	hint := item.method or { return }
	context := TypeContext.from(index, owner) or { return }
	receiver_type := hint.receiver.TypeName
	declared_type := caller.type_name(context, receiver_type)
	if declared_type !is Definition { return }
	if declared_type.id.owner != receiver { return }
	mut flags := item.modifiers
	if hint.kind == .parameterized { flags.set(.parameterized) }
	kind := if hint.kind == .static_function {
		DeclarationKind.function
	} else {
		DeclarationKind.method
	}
	for ordinal, name in item.names {
		id := index.declaration(owner, ordinal) or { continue }
		names.append(name, Definition{id, kind, flags})
	}
}

fn (mut s MemberNames) collect(prefixes [2]string, mut keys []string) {
	s.names.load_keys(s.entries)
	for prefix in prefixes {
		keys << s.names.prefixed(prefix)
		if prefix == '' { break }
	}
}

fn (mut s MemberNames) include_containers(index &Index, control Control) ? {
	for i, slot in index.surface.container_methods {
		if control.checkpoint(i) { return none }
		item := &index.surface.items[slot]
		for ordinal, name in item.names {
			symbol := index.declaration(index.id(slot), ordinal) or { continue }
			s.append(name, Definition{symbol, .method, item.modifiers})
		}
	}
}

fn (s &MemberNames) select[T](query &T, world &World) MemberSelection {
	restricted := query.access in [.selector, .type_value, .initializer]
	if !s.complete { return uncertain_member }
	mut selected := MemberSelection{}
	first := s.entries[query.name] or { return selected }
	mut next := ?int(first)
	for step := 0; ; step++ {
		slot := next or { break }
		if world.control.checkpoint(step) { return uncertain_member }
		variant := s.variants[slot]
		next = variant.previous
		entry := variant.definition
		if query.kind != entry.kind { continue }
		fit := query.bind(world, entry) or { continue }
		private := restricted && !entry.modifiers.has(.exported)
		owner := entry.id.owner.file
		visible := !private || world.slots[owner].module == query.module_id
		active := !entry.modifiers.has(.conditional) && fit.rank != .unknown
		member := BoundDefinition{entry, fit.bindings}
		found := if visible && active { ?BoundDefinition(member) } else { none }
		selected = selected.merge(MemberSelection{fit.rank, found})
	}
	return selected
}

enum Promotion {
	fields
	methods
	names
}

@[flag]
enum MemberVisit as u8 {
	selected
	expanded
}

struct Promoted {
	MemberBase
	field  ItemId
	parent int
}

struct MemberPlan {
	root  MemberBase
	slots []Promoted
}

struct EmbeddedScope {
	source int
	target int
	field  ItemId
}

struct Embedding {
	EmbeddedScope
	parent ?&Substitution
	from   int
}

@[heap]
struct MemberIndex {
mut:
	scopes     []MemberScope
	slots      map[&Item]int
	plans      [3]?MemberPlan
	containers ?&MemberNames
}

fn (mut m MemberIndex) validate_embeddings(first int) {
	count := m.scopes.len - first
	mut parents := [][]int{len: count}
	mut pending := []int{len: count}
	mut ready := []int{}
	for slot in 0 .. count {
		edges := m.scopes[first + slot].parents or { continue }
		for edge in edges {
			child := edge.target - first
			if child >= 0 { parents[child] << slot }
			blocked := m.scopes[edge.target].parents == none
			pending[slot] += int(child >= 0 || blocked)
		}
		if pending[slot] == 0 { ready << slot }
	}
	for ready.len > 0 {
		leaf := ready.pop()
		for parent in parents[leaf] {
			pending[parent]--
			if pending[parent] == 0 { ready << parent }
		}
	}
	for slot, dependencies in pending {
		if dependencies > 0 { m.scopes[first + slot].parents = none }
	}
}

fn (w &World) promoted(root MemberBase, mode Promotion) ?[]Promoted {
	mut m := w.facts.members
	if plan := m.plans[int(mode)] {
		if plan.root == root { return plan.slots }
	}
	scope := &m.scopes[root.slot]
	edges := scope.parents?
	if edges.len == 0 { return [] }
	interfaces := mode != .fields || scope.kind == .interface_type
	mut seen := []MemberVisit{len: m.scopes.len}
	mut pending := edges.map(Embedding{it, root.arguments, -1})
	mut slots := []Promoted{}
	for step := 0; pending.len > 0; step++ {
		if w.control.checkpoint(step) { return none }
		edge := pending.pop()
		if seen[edge.source].has(.selected) { continue }
		seen[edge.source].set(.selected)
		target := &m.scopes[edge.target]
		if target.kind == .interface_type && !interfaces { continue }
		value := w.value_type(edge.field, edge.parent)?
		base := MemberBase{edge.source, value.arguments}
		slots << Promoted{base, edge.field, edge.from}
		source := &m.scopes[edge.source]
		if mode == .methods && source.kind == .alias { continue }
		if seen[edge.target].has(.expanded) { continue }
		seen[edge.target].set(.expanded)
		parents := target.parents?
		if parents.len == 0 { continue }
		args := w.representation(value, .receiver)?.arguments
		from := slots.len - 1
		for parent in parents { pending << Embedding{parent, args, from} }
	}
	m.plans[int(mode)] = MemberPlan{root, slots}
	return slots
}

fn (w &World) container_methods() ?&MemberNames {
	mut members := w.facts.members
	if cached := members.containers { return cached }
	mut names := &MemberNames{}
	for slot in 0 .. w.ids.len {
		if w.control.checkpoint(0) { return none }
		index := w.inputs.candidate(slot, .methods) or { continue }
		names.include_containers(index, w.control)?
	}
	members.containers = names
	return names
}

fn (w &World) member_scope(owner ItemId) ?int {
	mut members := w.facts.members
	first := members.scopes.len
	root := w.register_scope(owner)?
	if root < first { return root }
	mut linked := false
	for current := first; current < members.scopes.len; current++ {
		if w.control.checkpoint(current) { break }
		edges := w.embeddings(members.scopes[current])
		members.scopes[current].parents = edges
		if parents := edges { linked = linked || parents.len > 0 }
	}
	if linked { members.validate_embeddings(first) }
	if !w.control.checkpoint(0) { return root }
	for i in first .. members.scopes.len {
		added := members.scopes[i].owner
		source := w.scope(added.file)?
		key := source.index.item(added)?
		members.slots.delete(key)
	}
	members.scopes.trim(first)
	return none
}

fn (w &World) register_scope(owner ItemId) ?int {
	file := w.scope(owner.file)?
	item := file.index.item(owner)?
	mut members := w.facts.members
	if slot := members.slots[item] { return slot }
	kind := NominalKind.owner(item)?
	slot := members.scopes.len
	members.scopes << MemberScope{ Nominal: Nominal{owner, kind} }
	members.slots[item] = slot
	return slot
}

fn (w &World) scope_names(slot int) ?&MemberNames {
	mut members := w.facts.members
	scope := members.scopes[slot]
	if names := scope.names { return names }
	file := w.scope(scope.owner.file)?
	index := file.index
	owner := index.slot(scope.owner)?
	receiver := &index.surface.items[owner]
	methods := w.symbols(file.module)?.receiver_methods(receiver)
	mut names := &MemberNames{
		variants: []MemberEntry{cap: methods.len}
	}
	names.entries.reserve(u32(methods.len))
	for i in index.children(owner, w.control) {
		item := &index.surface.items[i]
		if NominalKind.owner(item) != none { continue }
		if item.kind == .embedded_type {
			names.embedded(scope.kind, index, i)
			continue
		}
		Definition.collect(mut names, index, i)
	}
	for i, method in methods {
		if w.control.checkpoint(i) { return none }
		names.method(w, method, scope.owner)
	}
	if w.control.checkpoint(0) { return none }
	members.scopes[slot].names = names
	return names
}

fn (w &World) embeddings(scope MemberScope) ?[]EmbeddedScope {
	file := w.scope(scope.owner.file)?
	index := file.index
	parent := index.slot(scope.owner)?
	mut edges := []EmbeddedScope{}
	for i in index.children(parent, w.control) {
		item := &index.surface.items[i]
		if item.kind != .embedded_type { continue }
		if item.names.len != 1 || item.modifiers.has(.conditional) {
			return none
		}
		edge := w.embedding(index.id(i), scope.kind)?
		edges << edge
	}
	return edges
}

fn (world &World) embedding(owner ItemId, parent NominalKind) ?EmbeddedScope {
	typ := world.value_type(owner, none)?
	direct := typ.nominal()?
	source := world.register_scope(direct.owner)?
	if parent == .interface_type {
		if direct.kind != .interface_type || typ.shape.head() != .nominal {
			return none
		}
		return EmbeddedScope{source, source, owner}
	}
	if parent != .aggregate { return none }
	base := world.representation(typ, .receiver)?
	if base.shape.head() != .nominal { return none }
	target := base.nominal()?
	if target.kind != .aggregate && direct.kind != .interface_type {
		return none
	}
	slot := world.register_scope(target.owner)?
	return EmbeddedScope{source, slot, owner}
}
