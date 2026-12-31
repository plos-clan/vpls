module analysis

import modules.hir { BodyId, Occurrence, Occurrences, SymbolId }
import modules.ast { ReferenceName }
import modules.project { ModuleInputs }
import modules.vfs { FileId, View }
import modules.resolve {
	BindingBuffer,
	BindingFacts,
	DispatchIndex,
	DispatchMap,
	DispatchQuery,
}

@[flag]
enum MemberDispatch {
	dependent
	shared
}

@[noinit]
pub struct References {
	Occurrences
	dispatch MemberDispatch
}

struct ReferenceMemo {
	symbol  SymbolId
	found   References
	pending map[FileId]bool
}

struct NamedRegions {
	project &Project
	decl    Declaration
	name    string
}

fn (q &NamedRegions) files() []FileId {
	world := q.project.world
	file := q.decl.symbol.owner.file
	if q.decl.item.kind == .global_binding { return world.file_ids(none) }
	if q.decl.item.module_local() { return world.file_ids(file) }
	return world.consumers(file)
}

struct ReferenceProbe {
	first ?int
mut:
	deferred bool
}

@[noinit]
pub struct ReferencePlan {
	member bool
	name   ?ReferenceName
mut:
	calls      DispatchQuery
	candidates map[FileId]ReferenceProbe
}

pub fn ReferencePlan.new(decl Declaration,
	name ?ReferenceName) &ReferencePlan {
	calls := DispatchQuery{ file: decl.symbol.owner.file }
	return &ReferencePlan{decl.item.is_member(), name, calls, {}}
}

pub fn (mut q ReferencePlan) dispatch(p &Project,
	test ?FileId) !&DispatchMap {
	mut index := if test == none { p.dispatches } else { &DispatchIndex{} }
	return q.calls.collect(p.world, mut index, test)
}

pub fn (mut q ReferencePlan) expands(inputs ModuleInputs,
	prior ?&DispatchMap, mut files Files) !bool {
	if prior != none && q.calls.file in prior.covered { return false }
	if q.name == none { return true }
	if !q.member { return false }
	for group in inputs {
		if group.files.any(q.needs(it, mut files)!) { return true }
	}
	return false
}

fn (mut q ReferencePlan) needs(id FileId, mut files Files) !bool {
	if known := q.candidates[id] { return known.deferred }
	view := files.store.view(id)!
	q.first(view) or { return false }
	found := files.source(view)!.templates()
	q.candidates[id].deferred = found
	return found
}

pub fn (mut q ReferencePlan) first(view View) ?int {
	if seen := q.candidates[view.id] { return seen.first }
	name := q.name?
	hit := name.find(view.text.content, 0)
	q.candidates[view.id] = ReferenceProbe{ first: hit }
	return hit
}

struct ReferenceSearch {
	NamedRegions
	plan ?&ReferencePlan
mut:
	bindings BindingBuffer
	entries  []Occurrence
	dispatch MemberDispatch
}

enum RegionSearch {
	direct
	templates
}

fn (mut q ReferenceSearch) scan(file FileId, scope RegionSearch) {
	control := q.project.world.control
	if control.checkpoint(0) { return }
	source := q.project.source(file) or { return }
	content := source.view.text.content
	name := ReferenceName(q.name)
	mut hit := if mut plan := q.plan {
		plan.first(source.view) or { return }
	} else {
		name.find(content, 0) or { return }
	}
	if scope == .templates && !source.templates() { return }
	index := source.index()
	surface := &index.surface
	mut walk := source.queries.tree(0).walk()
	mut end := 0
	for slot in 0 .. surface.items.len {
		if control.checkpoint(slot) { return }
		range := surface.origins[slot].range
		if range.end <= hit || range.start < end { continue }
		origin := surface.region_origin(slot) or { continue }
		end = range.end
		hit = origin.next_use(content, name, hit) or { return }
		if hit >= end { continue }
		template := surface.items[slot].is_template()
		skip := scope == .templates && !template
		if skip && !range.text(content).contains('$for') { continue }
		id := BodyId(slot + 1)
		ready := source.prepare_body(id, mut walk, control) or { continue }
		q.region(ready, scope)
		if ready.region.id == 0 { return }
	}
}

fn (mut r ReferenceSearch) candidates(area PreparedRegion) !BindingFacts {
	world := r.project.world
	if cached := area.entry.value.bound {
		if cached.in_world(world) != none { return *cached }
	}
	return r.bindings.candidates(world, area.region, r.name)
}

fn (mut r ReferenceSearch) region(area PreparedRegion,
	scope RegionSearch) {
	facts := r.candidates(area) or { return }
	for use in facts.dependent {
		if use.targets.len != 0 { continue }
		if use.body.reference(use.id).identifier() != r.name { continue }
		r.dispatch.set(.dependent)
		id := use.body.owner.file
		if mut plan := r.plan { plan.candidates[id].deferred = true }
		break
	}
	if scope == .templates { return }
	if facts.occurrences(r.decl.symbol, mut r.entries) {
		r.dispatch.set(.shared)
	}
}

fn (mut r ReferenceSearch) instances(only ?FileId) {
	if !r.decl.item.is_member() { return }
	p := r.project
	if !r.dispatch.has(.dependent) && only != none { return }
	symbol := r.decl.symbol
	file := symbol.owner.file
	cached := p.dispatches.cached(p.world, file)
	if cached == none && !r.needed() { return }
	mut plan := r.plan or { ReferencePlan.new(r.decl) }
	index := cached or { plan.dispatch(p) or { return } }
	r.dispatch.set(.dependent)
	if index.usages(symbol, mut r.entries) { r.dispatch.set(.shared) }
}

fn (mut r ReferenceSearch) needed() bool {
	if r.dispatch.has(.dependent) { return true }
	world := r.project.world
	known := r.files()
	all := world.file_ids()
	if known.len == all.len { return false }
	mut seen := map[FileId]bool{}
	for id in known { seen[id] = true }
	for id in all {
		if id in seen { continue }
		r.scan(id, .templates)
		if r.dispatch.has(.dependent) { return true }
	}
	return false
}

fn (s Source) templates() bool {
	if s.index().surface.has_templates { return true }
	return s.view.text.content.contains('$for')
}
