module resolve

import modules.hir { Item, ItemId, SymbolId, Occurrence }
import modules.sequence { sort_unique }
import modules.vfs { FileId }

type Buckets[K, T] = map[K][]T

fn (b &Buckets[K, T]) storage_bytes[K, T]() uint {
	mut bytes := uint(b.len) * (sizeof(K) + sizeof([]T))
	for _, row in b { bytes += uint(row.cap) * sizeof(T) }
	return bytes
}

fn (mut b Buckets[K, T]) add[K, T](key K, value T) {
	mut group := b[key] or { []T{} }
	group << value
	b[key] = group
}

fn (mut b Buckets[K, T]) normalize[K, T]() {
	for _, mut group in b { sort_unique[T](mut group) }
}

type Relations[K, T] = map[K]map[int][]T

fn (edges &Relations[K, T]) cost[K, T]() uint {
	mut bytes := uint(0)
	for _, row in edges {
		bytes += uint(row.len) * (sizeof(int) + sizeof([]T))
		for _, values in row { bytes += uint(values.cap) * sizeof(T) }
	}
	return bytes
}

fn (mut e Relations[K, T]) record[K, T](key K, slot int, value T) {
	e[key][slot] << value
}

fn (e &Relations[K, T]) related[K, T](key K, slot int) []T {
	row := &e[key] or { return [] }
	return row[slot] or { [] }
}

fn (e &Relations[K, T]) include[K, T](key K, mut b Buckets[int, T]) {
	row := e[key] or { return }
	for slot, items in row { b[slot] << items }
}

@[heap; noinit]
pub struct FileDispatch {
	providers Buckets[int, hir.ItemId]
pub:
	members   Buckets[int, hir.SymbolId]
	contracts Buckets[int, hir.ItemId]
}

pub fn FileDispatch.from(owner ItemId, maps []&DispatchMap) &FileDispatch {
	mut providers := Buckets[int, hir.ItemId]{}
	mut members := Buckets[int, hir.SymbolId]{}
	mut contracts := Buckets[int, hir.ItemId]{}
	for m in maps {
		m.interfaces.include(owner.Generation, mut contracts)
		m.providers.include(owner.Generation, mut providers)
		m.targets.include(owner.file, mut members)
	}
	contracts.normalize()
	members.normalize()
	return &FileDispatch{providers, members, contracts}
}

pub fn (f &FileDispatch) cache_cost() uint {
	sites := f.contracts.storage_bytes() + f.providers.storage_bytes()
	return sizeof(FileDispatch) + sites + f.members.storage_bytes()
}

@[heap]
pub struct DispatchMap {
	Conformances
	Instances
	inputs Buckets[FileId, int]
pub:
	covered map[FileId]bool
}

pub fn (m &DispatchMap) cache_cost() uint {
	mut bytes := sizeof(DispatchMap) + m.inputs.storage_bytes()
	bytes += uint(m.covered.len) * (sizeof(FileId) + sizeof(bool))
	bytes += m.interfaces.cost() + m.providers.cost()
	return bytes + m.callers.cache_cost() + m.targets.cost()
}

pub fn (m &DispatchMap) affected(id FileId, edits ?map[int]bool) bool {
	bodies := m.inputs[id] or { return false }
	return edits == none || bodies.any(it in edits)
}

pub fn (c &DispatchMap) usages(id SymbolId, mut items []Occurrence) bool {
	if id.owner.file !in c.covered { return false }
	start := items.len
	c.callers.collect(id, mut items)
	for use in items[start..] {
		if c.members(use.file, use.range.start).len > 1 { return true }
	}
	return false
}

@[heap]
pub struct DispatchIndex {
mut:
	files    map[FileId]DispatchFacts
	calls    CallCache
	results  map[int]&DispatchMap
	pending  map[FileId]DispatchFacts
	retained uint
	expanded uint
}

pub fn (mut c DispatchIndex) trim_results(limit uint) uint {
	if c.retained == 0 { c.retained = c.result_cost() }
	if c.retained <= limit { return c.retained }
	c = DispatchIndex{}
	return 0
}

fn (c &DispatchIndex) result_cost() uint {
	mut bytes := uint(0)
	for _, file in c.files { bytes += file.cache_cost() }
	for _, file in c.pending { bytes += file.cache_cost() }
	for _, result in c.results { bytes += result.cache_cost() }
	return bytes
}

pub fn (mut c DispatchIndex) trim_calls(limit uint) uint {
	if c.expanded == 0 { c.expanded = c.calls.cache_cost() }
	if c.expanded <= limit { return c.expanded }
	c.calls.move()
	c.expanded = 0
	return 0
}

pub fn (c &DispatchIndex) cached(w &World, id FileId) ?&DispatchMap {
	if c.pending.len > 0 { return none }
	slot := w.slots[id] or { return none }
	result := c.results[slot.module] or { return none }
	if id !in result.covered { return none }
	return result
}

fn (mut c DispatchIndex) invalidate(id FileId, edits ?map[int]bool) {
	for slot, result in c.results {
		if result.affected(id, edits) { c.results.delete(slot) }
	}
}

pub fn (c &DispatchIndex) revised[T](prior &World,
	sources []T) &DispatchIndex {
	if c.files.len == 0 { return &DispatchIndex{} }
	mut changed := map[FileId]map[int]bool{}
	for source in sources {
		id := source.file_id()
		previous := prior.input[T](id) or { continue }
		edits := source.changed_bodies(previous)
		if edits.len > 0 { changed[id] = edits }
	}
	if changed.len == 0 { return c }
	mut next := &DispatchIndex{
		files:   c.files.clone()
		results: c.results.clone()
		pending: c.pending.clone()
	}
	for id, edits in changed {
		next.invalidate(id, edits)
		next.pending[id] = next.files[id] or { continue }
		next.files.delete(id)
	}
	for key, rows in c.calls {
		if !rows.any(it.changed(changed)) { next.calls[key] = rows }
	}
	if next.results.len == 0 { next.pending.clear() }
	return next
}

fn (mut c DispatchIndex) refresh(mut scan DispatchScan) ! {
	for id, before in c.pending {
		after := scan.file(id)!
		c.files[id] = after
		if !before.same_roots(after) { c.invalidate(id, none) }
	}
	c.pending.clear()
}

struct DispatchContext {
	world &World
	index &DispatchIndex
}

struct SharedDispatch {
	index   &DispatchIndex
	changed DispatchDomain
}

pub struct DispatchQuery {
pub:
	file FileId @[required]
mut:
	templates map[&Item]&hir.Body
	contexts  []DispatchContext
}

fn (q &DispatchQuery) share(w &World) ?SharedDispatch {
	for i := q.contexts.len - 1; i >= 0; i-- {
		ctx := q.contexts[i]
		changed := w.changes_since(ctx.world) or { continue }
		return SharedDispatch{ctx.index, changed}
	}
	return none
}

pub fn (mut q DispatchQuery) collect(world &World,
	mut index DispatchIndex, test ?FileId) !&DispatchMap {
	if ready := index.cached(world, q.file) { return ready }
	index.retained = 0
	index.expanded = 0
	bodies := hir.BodyLowering{ mode: .checked, control: world.control }
	resolver := ContractResolver{ world: world }
	mut scan := DispatchScan{
		ContractResolver: resolver
		bodies:           bodies
		query:            &q
	}
	if index.pending.len > 0 {
		index.refresh(mut scan)!
		if ready := index.cached(world, q.file) { return ready }
	}
	files := world.consumers(q.file)
	mut domain := DispatchDomain{}
	domain.reserve(u32(files.len))
	for file in files { domain[file] = true }
	mut covered := map[FileId]bool{}
	interested := world.slots[q.file].module
	spec := world.interfaces(q.file)
	for file in world.file_ids(q.file) {
		if spec || !world.interfaces(file) { covered[file] = true }
	}
	roots := if id := test { [id] } else { files }
	mut work := DispatchWork{
		shared:       q.share(world)
		DispatchScan: scan
		index:        &index
		domain:       domain
		focus:        if spec { none } else { interested }
	}
	work.analyze(roots)!
	world.control.poll(0)!
	instances := Instances.index(mut work.hits)
	result := &DispatchMap{work.relations, instances, work.reads, covered}
	index.calls = work.calls.move()
	index.results[interested] = result
	if test == none { q.contexts << DispatchContext{world, &index} }
	return result
}
