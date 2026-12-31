module analysis

import modules.vfs { FileId }
import modules.project as build
import modules.ast { ImportSummary }
import modules.hir { Body, BodyId, Region, Span }
import modules.parser { Parse, ParseBuffer }
import modules.resolve { BindingFacts, BoundBody, RangeBindings, World }
import modules.storage { Cache }
import modules.task { Control }
import modules.syntax { Element, Tree, Walk }

type RegionEntry = storage.CacheEntry[RegionMemo]

struct ParsedRegion {
	tree &Tree
	file ?&Parse
}

struct RegionMemo {
	id    BodyId
	owner &Regions
mut:
	epoch     u64
	parsed    ?ParsedRegion
	header    ?hir.HeaderRefs
	prepared  ?&Region
	evaluated ?&BoundBody
	bound     ?&BindingFacts
	display   ?&RangeBindings
}

fn (m &RegionMemo) bindings(world &World) ?RangeBindings {
	if bound := m.bound {
		if bound.valid(world) { return bound.RangeBindings }
	}
	cached := m.display?
	return if cached.valid(world) { *cached } else { none }
}

fn (v &RegionMemo) cache_cost() uint {
	mut cost := sizeof(RegionEntry)
	if types := v.header {
		cost += uint(types.sites.cap) * sizeof(hir.NameSite[string])
		for site in types.sites { cost += uint(site.id.len) }
	}
	if evaluated := v.evaluated {
		cost += evaluated.cache_cost()
		if v.prepared == none { cost += evaluated.body.cache_cost() }
	}
	if bound := v.bound {
		cost += sizeof(BindingFacts) + bound.cache_cost()
	}
	if display := v.display { cost += display.cache_cost() }
	if parsed := v.parsed { cost += parsed.tree.packed_bytes() }
	prepared := v.prepared or { return cost }
	for body in prepared.bodies { cost += body.cache_cost() }
	return cost
}

fn (v RegionMemo) retained(limit uint) ?RegionMemo {
	if limit == 0 || v.prepared == none { return none }
	if v.cache_cost() <= limit { return none }
	mut reduced := RegionMemo{ ...v, bound: none }
	if v.bound != none && reduced.cache_cost() <= limit { return reduced }
	if v.parsed == none && v.header == none { return none }
	reduced.prepared = none
	return if reduced.cache_cost() <= limit { reduced } else { none }
}

struct PreparedRegion {
	region &Region
	entry  &RegionEntry
}

@[heap]
struct Regions {
	variant  ?build.SourceFile
	syntax   &Parse @[required]
	parsing  &ParseBuffer = &ParseBuffer{ limit: 1024 * 1024 }
	revision &hir.IndexRevision @[required]
mut:
	published ?&Parse
	imports   ?&ImportSummary
	epoch     u64
	slots     map[BodyId]&RegionEntry
	cache     ?&Cache[RegionMemo]
}

fn (mut q Regions) input(parsed &Parse) {
	if parsed.entry != .file { return }
	previous := q.parsed()
	if previous != none && voidptr(previous) == voidptr(parsed) { return }
	mut query := q.query(BodyId(0))
	q.epoch++
	query.value.parsed = ParsedRegion{parsed.tree, parsed}
	query.changed()
}

fn (q &Regions) bodies(epoch u64, control Control) !map[int]&Body {
	mut previous := map[int]&Body{}
	for _, entry in q.slots {
		control.poll(0)!
		memo := &entry.value
		if memo.epoch != epoch { continue }
		if facts := memo.evaluated { previous[int(memo.id)] = facts.body }
		region := entry.value.prepared or { continue }
		for body in region.bodies { previous[body.owner.ordinal] = body }
	}
	return previous
}

fn (q &Regions) cached(id BodyId) ?&RegionEntry {
	mut entry := q.slots[id] or { return none }
	entry.touch()
	return entry
}

fn (q &Regions) prepared(key BodyId) ?PreparedRegion {
	for id in [key, BodyId(0)]! {
		entry := q.cached(id) or { continue }
		if region := entry.value.prepared { return PreparedRegion{region, entry} }
	}
	return none
}

fn (q &Regions) parsed() ?&Parse {
	return q.cached(BodyId(0))?.value.parsed?.file
}

fn (q &Regions) tree(id BodyId) &Tree {
	if full := q.parsed() { return full.tree }
	if file := q.published { return file.tree }
	if id == 0 { return q.syntax.tree }
	entry := q.cached(id) or { return q.syntax.tree }
	body := entry.value.parsed or { return q.syntax.tree }
	return body.tree
}

fn (mut q Regions) query(id BodyId) &RegionEntry {
	if entry := q.cached(id) { return entry }
	mut cache := q.cache or {
		q.discard(none)
		&Cache[RegionMemo]{}
	}
	value := RegionMemo{ id: id, owner: q }
	entry := cache.insert(value, .evictable)
	q.slots[id] = entry
	return entry
}

fn (mut q Regions) discard(keep ?BodyId) {
	if q.slots.len == 0 { return }
	mut slots := q.slots.move()
	for id, mut entry in slots {
		if keep == ?BodyId(id) {
			q.slots[id] = entry
		} else {
			entry.remove()
		}
	}
}

fn (mut q Regions) detach(imports ?&ImportSummary) {
	q.imports = imports
	q.published = none
	q.discard(none)
	q.cache = none
}

fn (mut q Regions) remove(id BodyId) {
	mut entry := q.slots[id] or { return }
	entry.remove()
	q.slots.delete(id)
}

struct BoundRange {
	project &Project
	source  RangeBindings
	root    Element
	range   Span
}

struct RegionBuffers {
	index &hir.Index
mut:
	slot     int
	bodies   hir.BodyLowering
	bindings resolve.BindingBuffer
}

fn (mut b RegionBuffers) matches(node Element) bool {
	surface := &b.index.surface
	origins := surface.origins
	for b.slot < origins.len {
		if origins[b.slot].range.end > node.start { break }
		b.slot++
	}
	if b.slot == origins.len { return false }
	if surface.items[b.slot].kind != node.kind { return false }
	return origins[b.slot].range == Span{node.start, node.end}
}

fn (mut b RegionBuffers) bind(q &RangeQuery, node Element) !RangeBindings {
	mut queries := q.input.queries
	world := q.project.world
	id := BodyId(b.slot + 1)
	if entry := queries.cached(id) {
		if prior := entry.value.bindings(world) { return prior }
	}
	region := b.bodies.region(b.index, node, {})!
	bound := b.bindings.bind(world, &region)!
	facts := bound.RangeBindings
	cache := queries.cache or { return facts }
	limit := queries.parsing.limit
	if cache.cost >= limit { return facts }
	cost := facts.cache_cost() + sizeof(RegionEntry)
	if cost > limit - cache.cost { return facts }
	mut entry := queries.query(id)
	entry.value.display = &facts
	entry.changed()
	return facts
}

struct RangeQuery {
	project &Project
	input   Source
	range   Span
mut:
	walk    Walk
	buffers ?&RegionBuffers
}

fn RangeQuery.open(project &Project, id FileId, span Span) !RangeQuery {
	input := project.source(id) or { return error('missing source') }
	root := input.select_region(input.query_id(span)!)
	limit := input.queries.parsing.limit
	bytes := uint(input.view.text.content.len)
	large := root.tree.packed_bytes() + bytes > limit
	if !large || root.kind != .root {
		walk := Walk.single(root)
		return RangeQuery{project, input, span, walk, none}
	}
	bodies := hir.BodyLowering{ control: project.world.control }
	buffers := &RegionBuffers{ index: input.index(), bodies: bodies }
	return RangeQuery{project, input, span, root.walk(), buffers}
}

fn (mut q RangeQuery) next() ?Element {
	if q.range.start == q.range.end { return none }
	control := q.project.world.control
	for step := 0; ; step++ {
		if control.checkpoint(step) { return none }
		q.walk.skip_siblings(q.range.start)
		node := q.walk.next()?
		if node.start >= q.range.end { return none }
		mut regions := q.buffers or { return node }
		if node.kind in [.token, .unparsed_body] { return node }
		if !regions.matches(node) { continue }
		q.walk.skip_children(node)
		return node
	}
	return none
}

fn (mut q RangeQuery) bind(node Element) !BoundRange {
	world := q.project.world
	input := q.input
	root := input.expand(node, world.control)!
	portion := Span{int_max(node.start, q.range.start), q.range.end}
	if q.buffers != none && root.kind == .root {
		q.walk.skip_children(input.queries.syntax.tree.root())
		q.buffers = none
	}
	source := if mut buffers := q.buffers {
		buffers.bind(&q, root)!
	} else {
		input.bind(root, world)!.RangeBindings
	}
	return BoundRange{q.project, source, root, portion}
}

fn (mut q RangeQuery) highlight[T](node Element, mut output T) ! {
	if node.kind == .token {
		kind := HighlightKind.lexical(node.token)
		if kind == .none { return }
		span := Span{node.start, node.end}
		return output.write(Highlight{ range: span, kind: kind })
	}
	region := q.bind(node)!
	range := region.range
	source := region.source
	names := source.names.within(range)
	mut query := HighlightQuery{q.project, q.input.index(), names, 0}
	mut walk := region.root.walk()
	walk.skip_before(range.start)
	control := region.project.world.control
	for step := 0; ; step++ {
		control.poll(step)!
		token := walk.seek(.token) or { break }
		if token.start >= range.end { break }
		if token.end <= range.start { continue }
		highlight := query.highlight(token)
		if highlight.kind != .none { output.write(highlight)! }
	}
}
