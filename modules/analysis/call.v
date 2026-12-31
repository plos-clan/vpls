module analysis

import modules.ast { Argument, Invocation }
import modules.hir { Occurrence, Origin, ParameterSite, Span, SymbolId }
import modules.sequence { sort_unique }
import modules.text
import modules.resolve { InferredType, TypeLabels }
import modules.vfs { FileId, View }

@[noinit]
pub struct Signature {
	Description
pub:
	parameters []ParameterSite
	active     ?u32
}

@[noinit]
pub struct CallSite {
	view     View
	offset   int
	argument int
}

pub fn (site CallSite) signature(project &Project) ?Signature {
	input := project.source(site.view.id)?
	if voidptr(input.view.text) != voidptr(site.view.text) {
		return none
	}
	link := project.definition(site.view.id, site.offset)?
	decl := project.declared(link.target.symbol)?
	if !decl.item.is_function() { return none }
	parameters := decl.origin.formals
	description := decl.describe(.header)
	mut active := ?u32(none)
	if parameters.len > 0 {
		active = u32(int_min(site.argument, parameters.len - 1))
	}
	return Signature{description, parameters, active}
}

pub struct ParameterHint {
pub:
	offset   int
	label    string
	function SymbolId @[required]
	slot     int
}

fn ParameterHint.label_for(arg Argument, name string) ?string {
	if name in ['', '_'] { return none }
	mut value := arg.value
	for value.kind in [.argument, .group_expression] {
		value = value.children().only_node()?
	}
	if value.kind in [.error, .missing] { return none }
	if value.kind != .name { return name }
	token := value.children().first_token()?
	return if token.matches(name) { none } else { name }
}

pub type Inlay = ParameterHint | resolve.InferredType

pub fn (hint Inlay) symbol() ?SymbolId {
	return match hint {
		InferredType { hint.typ }
		ParameterHint { hint.function }
	}
}

pub fn (hint Inlay) selection(origin &Origin) ?Span {
	if hint is ParameterHint {
		site := origin.formals[hint.slot] or { return none }
		start := origin.signature.start + site.name.start
		return Span{start, start + hint.label.len}
	}
	symbol := (hint as resolve.InferredType).typ?
	return origin.selection(symbol.kind, symbol.slot)
}

struct InlayHints {
mut:
	types TypeLabels @[required]
	items []Inlay
}

fn (mut h InlayHints) region(region &BoundRange) ! {
	control := region.project.world.control
	range := region.range
	h.types.collect(&region.source, range, mut h.items)!
	mut walk := region.root.walk()
	for step := 0; ; step++ {
		control.poll(step)!
		walk.skip_siblings(range.start)
		node := walk.next() or { break }
		if node.start >= range.end { break }
		if node.kind != .call_expression { continue }
		call := Invocation.cast(node) or { continue }
		h.arguments(call, region)
	}
	control.poll(0)!
}

fn (mut h InlayHints) arguments(call Invocation, region &BoundRange) {
	name := call.callee.name() or { return }
	site := region.source.names.symbol_at(name.start) or { return }
	id := site.id
	if id.kind != .declaration { return }
	source := region.project.source(id.owner.file) or { return }
	origin := source.index().origin(id.owner) or { return }
	formals := origin.formals
	if formals.len == 0 { return }
	header := origin.signature.text(source.view.text.content)
	range := region.range
	for arg in call.inputs() {
		child := arg.value
		if child.start >= range.end { break }
		if child.start < range.start { continue }
		if child.kind in [.field_initializer, .token] { continue }
		formal := formals[arg.slot] or { break }
		word := formal.name.text(header)
		label := ParameterHint.label_for(arg, word) or { continue }
		h.items << ParameterHint{child.start, label, id, arg.slot}
	}
}

fn (mut h InlayHints) finish() []Inlay {
	for i in 1 .. h.items.len {
		if h.items[i - 1].offset <= h.items[i].offset { continue }
		h.items.sort(a.offset < b.offset)
		break
	}
	return h.items
}

pub struct CallGroup {
pub:
	function Declaration
	document &text.Snapshot @[required]
pub mut:
	sites []Span
}

pub enum CallDirection {
	incoming
	outgoing
}

pub struct CallHierarchy {
pub:
	root      Declaration   @[required]
	direction CallDirection @[required]
mut:
	slots  map[FileId]map[int]int
	groups []CallGroup
}

fn (mut h CallHierarchy) record(project &Project, id SymbolId, site Span) {
	if id.kind != .declaration { return }
	owner := id.owner
	if slot := h.slots[owner.file][owner.ordinal] {
		h.groups[slot].sites << site
		return
	}
	target := project.declared(id) or { return }
	if !target.item.is_function() { return }
	caller := if h.direction == .incoming { target } else { h.root }
	h.slots[owner.file][owner.ordinal] = h.groups.len
	h.groups << CallGroup{target, caller.source.view.text, [site]}
}

pub fn (mut h CallHierarchy) collect(project &Project) ! {
	if h.direction == .outgoing { return h.callees(project) }
	found := project.declaration_references(h.root.symbol)
	project.world.control.poll(0)!
	for group in found.by_file() { h.callers(project, group)! }
}

fn (mut h CallHierarchy) callees(project &Project) ! {
	world := project.world
	root := h.root
	bound := root.source.bind(root.range, world)!
	known := bound.names.within(root.range)
	for i in 0 .. known.len() {
		world.control.poll(i)!
		site := known.at(i)
		if site.id.kind != .call { continue }
		h.record(project, site.id.symbol, site.selection)
	}
	for site in bound.dependent {
		if site.body.owner != root.symbol.owner { continue }
		use := site.body.reference(site.id)
		if use.occurrence(site.body) != .call { continue }
		point := site.selection
		targets := project.members(site)
		for symbol in targets { h.record(project, symbol, point) }
	}
	world.control.poll(0)!
}

fn (mut h CallHierarchy) callers(project &Project, uses []Occurrence) ! {
	source := project.source(uses[0].file) or { return }
	index := source.index()
	for i, use in uses {
		project.world.control.poll(i)!
		if use.kind != .call { continue }
		owner := index.owner(use.range) or { continue }
		h.record(project, owner.item.symbol(), use.range)
	}
}

pub fn (mut h CallHierarchy) finish() []CallGroup {
	for mut group in h.groups { sort_unique(mut group.sites) }
	if h.direction == .outgoing {
		h.groups.sort(a.sites[0].start < b.sites[0].start)
	}
	return h.groups
}
