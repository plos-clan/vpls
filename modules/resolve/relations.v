module resolve

import modules.vfs { FileId }
import arrays
import modules.hir { ItemId, SymbolId }
import modules.lexer { Identifier }
import modules.sequence { deduplicate }

pub enum HierarchyDirection {
	supertypes
	subtypes
}

struct TypeCatalog {
mut:
	interfaces []int
	concrete   []ValueType
	indirect   []int
	methods    Buckets[string, int]
	fields     Buckets[string, int]
}

fn TypeCatalog.load(world &World) !&TypeCatalog {
	mut facts := world.facts
	if catalog := facts.catalog { return catalog }
	mut catalog := &TypeCatalog{}
	for file in world.ids {
		world.control.poll(0)!
		scope := world.scope(file) or { continue }
		catalog.index(scope)!
	}
	world.control.poll(0)!
	facts.catalog = catalog
	facts.bytes += catalog.cache_cost()
	return catalog
}

fn (c &TypeCatalog) cache_cost() uint {
	mut bytes := sizeof(TypeCatalog)
	bytes += uint(c.concrete.cap) * sizeof(ValueType)
	bytes += uint(c.interfaces.cap + c.indirect.cap) * sizeof(int)
	return bytes + c.methods.storage_bytes() + c.fields.storage_bytes()
}

fn (mut c TypeCatalog) index(file FileScope) ! {
	w := file.world
	index := file.index
	symbols := w.symbols(file.module) or { return error('request cancelled') }
	for slot, item in index.surface.items {
		w.control.poll(slot)!
		typ := symbols.declared_type(index, slot) or { continue }
		if typ.kind == .interface_type {
			c.interfaces << w.member_scope(typ.owner) or { continue }
			continue
		}
		c.concrete << typ.template(index)
		methods := symbols.receiver_methods(&item)
		c.index_members(file, slot, methods)!
	}
}

fn (mut c TypeCatalog) index_members(file FileScope, slot int,
	methods []ItemId) ! {
	w := file.world
	provider := c.concrete.len - 1
	value := c.concrete[provider]
	mut indirect := value.head.alias_owner() != none
	index := file.index
	for i in index.children(slot, w.control) {
		item := &index.surface.items[i]
		if item.modifiers.has(.conditional) { continue }
		if item.kind == .embedded_type { indirect = true }
		if item.kind != .field_declaration { continue }
		for name in item.names { c.fields[name] << provider }
	}
	for i, method in methods {
		w.control.poll(i)!
		decl := w.item(method) or { continue }
		name := decl.names[0] or { continue }
		c.methods[Identifier.unescape(name)] << provider
	}
	if indirect { c.indirect << provider }
}

fn (c &TypeCatalog) matching(member &Requirement) []int {
	if member.kind == .field { return c.fields[member.name] }
	return c.methods[member.name]
}

struct TypeMatches {
	slots   []int
	generic bool
}

fn (c &TypeCatalog) candidates(contract &InterfaceContract) TypeMatches {
	if contract.members.len == 0 {
		all := []int{len: c.concrete.len, init: index}
		return TypeMatches{ slots: all }
	}
	mut direct := []int{}
	mut generic := false
	for i, member in contract.members {
		rows := c.matching(&member)
		if i == 0 || rows.len < direct.len { direct = rows[..] }
		generic = generic || rows.any(c.concrete[it].arguments != none)
	}
	if direct.len == 0 { return TypeMatches{c.indirect, generic} }
	mut ids := arrays.merge(direct, c.indirect)
	deduplicate(mut ids)
	return TypeMatches{ids, generic}
}

@[noinit]
pub struct HierarchyType {
	world &World
	typ   Nominal
}

pub fn (root HierarchyType) related(direction HierarchyDirection) ![]ItemId {
	ids := match direction {
		.supertypes { root.supertypes()! }
		.subtypes { root.subtypes()! }
	}
	root.world.control.poll(0)!
	return ids
}

fn (root HierarchyType) supertypes() ![]ItemId {
	w := root.world
	members := w.facts.members
	if root.typ.kind == .interface_type {
		slot := w.member_scope(root.typ.owner) or { return [] }
		parents := members.scopes[slot].parents or { return [] }
		return parents.map(members.scopes[it.target].owner)
	}
	types := TypeCatalog.load(w)!
	file := w.scope(root.typ.owner.file) or { return [] }
	value := root.typ.template(file.index)
	mut matches := []int{}
	mut inherited := map[int]bool{}
	for slot in types.interfaces {
		w.control.poll(0)!
		scope := members.scopes[slot]
		contract := w.contract(scope.owner, none) or { continue }
		if contract.implementation(value, none) == none { continue }
		matches << slot
		parents := scope.parents or { continue }
		for edge in parents { inherited[edge.target] = true }
	}
	mut ids := []ItemId{cap: matches.len}
	for slot in matches {
		if slot !in inherited { ids << members.scopes[slot].owner }
	}
	return ids
}

fn (root HierarchyType) subtypes() ![]ItemId {
	if root.typ.kind != .interface_type { return [] }
	w := root.world
	owner := root.typ.owner
	contract := w.contract(owner, none) or { return [] }
	slot := w.member_scope(owner) or { return [] }
	types := TypeCatalog.load(w)!
	mut children := []InterfaceContract{}
	mut results := []ItemId{}
	for child in types.interfaces {
		w.control.poll(0)!
		scope := w.facts.members.scopes[child]
		parents := scope.parents or { continue }
		if !parents.any(it.target == slot) { continue }
		proof := w.contract(scope.owner, none) or { continue }
		children << proof
		results << scope.owner
	}
	results << contract.direct(children)!
	return results
}

pub fn (w &World) hierarchy_type(owner ItemId) ?HierarchyType {
	file := w.scope(owner.file)?
	slot := file.index.slot(owner)?
	typ := w.symbols(file.module)?.declared_type(file.index, slot)?
	return HierarchyType{w, typ}
}

@[noinit]
pub struct RenameCheck {
	FileScope
	symbol SymbolId
	item   &hir.Item
pub:
	original string
	updated  Identifier
}

pub fn RenameCheck.new(world &World, symbol SymbolId,
	name Identifier) !RenameCheck {
	owner := symbol.owner
	file := world.scope(owner.file) or { return error('missing file') }
	item := file.index.item(owner) or { return error('stale declaration') }
	original := item.names[symbol.slot]
	check := RenameCheck{file, symbol, item, original, name}
	check.validate()!
	return check
}

pub fn (check &RenameCheck) scope(id FileId) ! {
	if check.original == check.updated.text { return }
	item := check.item
	if item.parent >= 0 && id != check.index.file { return }
	file := check.world.scope(id) or { return error('missing rename input') }
	name := check.updated.name
	member := item.parent >= 0 || item.method != none
	if member && file.module == check.module {
		items := file.index.surface.items
		text := check.updated.text
		taken := items.any(text in it.names && item.shares_namespace(it))
		if taken { return error('name already declared in the same scope') }
	}
	if member { return }
	visible := file.lookup(Identifier.unescape(check.original))
	if visible !is Definition || visible.id != check.symbol { return }
	if file.lookup(name) != missing_name {
		return error('rename would conflict with a visible declaration')
	}
}

fn (check &RenameCheck) validate() ! {
	world := check.world
	item := check.item
	method := item.method
	if method == none && item.kind != .field_declaration {
		if item.parent >= 0 { return }
		if check.original == check.updated.text { return }
		names := world.symbols(check.module) or { return error('no scope') }
		if check.updated.name !in names.entries { return }
		return error('name already declared in the same scope')
	}
	if method != none && method.kind == .static_function { return }
	receiver := check.receiver()!
	for slot in 0 .. world.ids.len {
		world.control.poll(0)!
		decls := world.inputs.candidate(slot, .interfaces) or { continue }
		check.requirements(decls, receiver)!
	}
}

fn (check &RenameCheck) receiver() !ItemId {
	item := check.item
	if item.parent >= 0 { return check.index.id(item.parent) }
	method := item.method or { return error('unnamed field owner') }
	name := Identifier.unescape(method.receiver.name)
	found := check.lookup(name)
	if found !is Definition { return error('unresolved method receiver') }
	return found.id.owner
}

fn (check &RenameCheck) requirements(index &hir.Index, receiver ItemId) ! {
	for other in index.surface.items {
		if other.parent < 0 || check.original !in other.names { continue }
		parent := index.surface.items[other.parent]
		if parent.kind != .interface_declaration { continue }
		check.requirement(index.id(other.parent), receiver)!
	}
}

fn (check &RenameCheck) requirement(owner ItemId, receiver ItemId) ! {
	world := check.world
	contract := world.contract(owner, none) or {
		return error('unresolved interface contract')
	}
	if world.hierarchy_type(receiver) == none {
		return error('unresolved member receiver')
	}
	types := TypeCatalog.load(world)!
	selection := check.symbol
	for slot in types.candidates(&contract).slots {
		world.control.poll(0)!
		value := types.concrete[slot]
		if contract.implementation(value, selection) == none { continue }
		return error('interface contracts require coordinated renames')
	}
}
