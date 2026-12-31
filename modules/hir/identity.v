module hir

import hash { wyhash64_c }
import modules.syntax { Tree, Element }
import modules.vfs { FileId }
import modules.task { Control }

@[heap; noinit]
pub struct DeclarationFile {
pub:
	file FileId @[required]
}

pub type Generation = &DeclarationFile

@[noinit]
pub struct ItemId {
	Generation
pub:
	ordinal int
}

pub fn (id ItemId) hash() u64 {
	return wyhash64_c(u64(id.file), u64(id.ordinal))
}

pub fn (id ItemId) symbol() SymbolId {
	return SymbolId{.declaration, 0, id}
}

pub fn (a ItemId) == (other ItemId) bool {
	same := voidptr(a.Generation) == voidptr(other.Generation)
	return same && a.ordinal == other.ordinal
}

pub fn (a ItemId) < (other ItemId) bool {
	if a.file != other.file { return a.file < other.file }
	return a.ordinal < other.ordinal
}

pub type BodyId = int

@[noinit]
pub struct RegionOwner {
pub:
	item ItemId
	body BodyId
}

pub struct ItemChildren {
	items   []Item
	parent  int
	control Control
mut:
	cursor int
}

pub fn (mut c ItemChildren) next() ?int {
	for c.cursor < c.items.len {
		slot := c.cursor
		if c.control.checkpoint(slot) { return none }
		parent := c.items[slot].parent
		if parent < c.parent { return none }
		c.cursor++
		if parent == c.parent { return slot }
	}
	return none
}

@[heap; noinit]
pub struct Index {
	Generation
pub:
	surface Surface
}

pub fn (i &Index) id(slot int) ItemId {
	assert slot >= 0 && slot < i.surface.items.len
	return ItemId{i.Generation, slot + 1}
}

pub fn (i &Index) slot(id ItemId) ?int {
	if voidptr(id.Generation) != voidptr(i.Generation) { return none }
	return id.ordinal - 1
}

pub fn (i &Index) item(id ItemId) ?&Item {
	slot := i.slot(id)?
	return &i.surface.items[slot]
}

pub fn (i &Index) origin(id ItemId) ?&Origin {
	slot := i.slot(id)?
	return &i.surface.origins[slot]
}

pub fn (i &Index) children(parent int, control Control) ItemChildren {
	return ItemChildren{i.surface.items, parent, control, parent + 1}
}

pub fn (i &Index) same_declarations(other &Index) bool {
	return voidptr(i.Generation) == voidptr(other.Generation)
}

pub fn (i &Index) enclosing(region Span) ?ItemId {
	mut slot := i.surface.first_at(region.start + 1) - 1
	for slot >= 0 {
		origin := &i.surface.origins[slot]
		if origin.range.contains(region) { return i.id(slot) }
		slot = i.surface.items[slot].parent
	}
	return none
}

pub fn (i &Index) owner(region Span) ?RegionOwner {
	mut slot := i.enclosing(region)?.ordinal - 1
	mut owner := ?RegionOwner(none)
	for slot >= 0 {
		current := slot
		slot = i.surface.items[current].parent
		if i.surface.region_origin(current) == none { continue }
		item := if inner := owner { inner.item } else { i.id(current) }
		owner = RegionOwner{item, BodyId(current + 1)}
	}
	return owner
}

pub fn (i &Index) declaration_at(owner ItemId, point Span) ?DefinitionLink {
	origin := i.origin(owner)?
	item := i.item(owner)?
	for slot, selection in origin.selections(.declaration) {
		if !selection.contains(point) { continue }
		if item.names[slot] == '_' { return none }
		symbol := SymbolId{.declaration, slot, owner}
		target := DefinitionTarget{origin.range, symbol, selection}
		return DefinitionLink{selection, target}
	}
	return none
}

@[inline]
pub fn (i &Index) declaration(owner ItemId, slot int) ?SymbolId {
	item := i.item(owner)?
	if slot < 0 || slot >= item.names.len { return none }
	return SymbolId{.declaration, slot, owner}
}

pub fn (i &Index) definition(symbol SymbolId) ?DefinitionTarget {
	origin := i.origin(symbol.owner)?
	selection := origin.selection(symbol.kind, symbol.slot)?
	return DefinitionTarget{origin.range, symbol, selection}
}

pub fn (i &Index) parameter(owner ItemId, slot int) ?SymbolId {
	parameters := i.item(owner)?.parameters?
	if slot < 0 || slot >= parameters.names.len { return none }
	return SymbolId{.parameter, slot, owner}
}

pub fn (index &Index) header_refs(owner ItemId, tree &Tree) ?HeaderRefs {
	slot := index.slot(owner)?
	span := index.surface.origins[slot].range
	node := span.exact(tree, index.surface.items[slot].kind)?
	return HeaderRefs.lower(DeclarationHeader{node})
}

pub fn (index &Index) revise(before &Tree, after &Tree) &Index {
	surface := index.surface.revise(before, after)
	prior_items := index.surface.SharedDeclarations
	if voidptr(surface.SharedDeclarations) != voidptr(prior_items) {
		return &Index{&DeclarationFile{index.file}, surface}
	}
	origins := surface.origins
	prior := index.surface.origins
	if origins.data == prior.data && origins.len == prior.len { return index }
	return &Index{index.Generation, surface}
}

pub fn (index &Index) lower(root Element, control Control) !Region {
	mut work := BodyLowering{ control: control }
	return work.region(index, root, {})
}

pub fn (index &Index) walk(root Element, control Control,
	mut query DeclarationVisitor, span Span) !BodyId {
	mut id := BodyId(0)
	mut nodes := root.walk()
	first := index.surface.first_at(span.start)
	last := index.surface.first_at(span.end + int(span.end == root.end))
	for slot in first .. last {
		control.poll(0)!
		range := index.surface.origins[slot].range
		if range.end > root.end { continue }
		kind := index.surface.items[slot].kind
		whole := range == Span{root.start, root.end}
		if whole && kind == root.kind { id = BodyId(slot + 1) }
		node := nodes.at_offset(range.start, kind) or { continue }
		query.visit(DeclarationHeader{node}, index.id(slot))!
	}
	if root.kind != .root && id == 0 {
		return error('syntax region does not belong to declaration index')
	}
	control.poll(0)!
	return id
}

pub fn (index &Index) fragment_body(root Element, start int, at int,
	control Control) ?&Body {
	mut buffer := BodyLowering{ control: control }
	mut walk := root.walk()
	for {
		node := walk.enclosing(at, at)?
		if SurfaceNode.of(node.kind) != .region { continue }
		offset := start + node.start
		slot := index.surface.first_at(offset)
		origin := index.surface.origins[slot] or { continue }
		if origin.range.start != offset { continue }
		if index.surface.items[slot].kind != node.kind { continue }
		if body := buffer.body(node, index.id(slot)) { return body }
	}
	return none
}

pub fn (index &Index) script(root Element, control Control) ?&Body {
	mut lowering := BodyLowering{ control: control }
	owner := ItemId{ Generation: index.Generation }
	return lowering.body(root, owner)
}

@[heap; noinit]
pub struct IndexRevision {
	file FileId
	tree &Tree
mut:
	ready ?&Index
}

pub enum DeclarationSet {
	globals
	methods
	interfaces
	foreign
}

pub fn (mut v IndexRevision) candidate(set DeclarationSet) ?&Index {
	if ready := v.ready { return ready }
	root := v.tree.root()
	present := match set {
		.globals { root.contains(.global_binding) }
		.methods { root.contains(.receiver) }
		.interfaces { root.contains(.interface_declaration) }
		.foreign { v.tree.source.contains_u8(`C`) }
	}
	if !present { return none }
	return v.index()
}

pub fn (mut v IndexRevision) index() &Index {
	if index := v.ready { return index }
	index := &Index{&DeclarationFile{v.file}, Surface.lower(v.tree)}
	v.ready = index
	return index
}

pub fn (mut v IndexRevision) next(tree &Tree) &IndexRevision {
	if voidptr(v.tree) == voidptr(tree) { return &v }
	index := v.index().revise(v.tree, tree)
	return &IndexRevision{v.file, tree, index}
}

pub struct Registry {
pub:
	file FileId @[required]
mut:
	current ?&IndexRevision
}

pub fn (mut r Registry) capture(tree &Tree) &IndexRevision {
	input := if mut previous := r.current {
		previous.next(tree)
	} else {
		&IndexRevision{r.file, tree, none}
	}
	r.current = input
	return input
}

pub fn (mut r Registry) revise(tree &Tree) &Index {
	mut input := r.capture(tree)
	return input.index()
}

pub fn (mut r Registry) source(tree &Tree) !Region {
	index := r.revise(tree)
	return index.lower(tree.root())!
}
