module analysis

import modules.storage { Cache }
import modules.hir
import modules.project { Membership, Module, ModuleInputs }
import modules.vfs { FileId, View }

enum CacheLayer {
	results
	lookups
	calls
}

struct ProjectQuery {
	modules ModuleInputs
mut:
	snapshot    &Project
	verified_at u64
}

fn ProjectQuery.capture(mut files Files, inputs ModuleInputs,
	base ?&Project) !ProjectQuery {
	value := files.snapshot(inputs, base)!
	return ProjectQuery{inputs, value, value.revision}
}

fn (mut q ProjectQuery) refresh(mut files Files) !&Project {
	files.poll(0)!
	changes := files.store.changes(q.verified_at)
	if !changes.complete { return error('project inputs were released') }
	q.snapshot.world = q.snapshot.world.with_control(files.Control)
	if q.verified_at == changes.revision { return q.snapshot }
	mut sources := []Source{}
	for id in changes {
		files.poll(0)!
		previous := q.snapshot.world.input[Source](id) or { continue }
		view := files.store.view(id)!
		if voidptr(view.text) == voidptr(previous.view.text) { continue }
		sources << files.source(view)!
	}
	if sources.len > 0 {
		value := q.snapshot.refresh(changes.revision, sources)!
		files.poll(0)!
		q.snapshot = value
	}
	q.verified_at = changes.revision
	return q.snapshot
}

fn (mut q ProjectQuery) trim(limit uint, layer CacheLayer) uint {
	mut p := q.snapshot
	if layer == .results { return p.dispatches.trim_results(limit) }
	if layer == .calls { return p.dispatches.trim_calls(limit) }
	used := p.world.trim(limit)
	memo := p.occurrences or { return used }
	uses := uint(memo.found.items.cap) * sizeof(hir.Occurrence)
	pending := uint(memo.pending.len) * (sizeof(FileId) + sizeof(bool))
	if uses + pending <= limit - used { return used + uses + pending }
	p.occurrences = none
	return used
}

@[heap]
struct DependencyScope {
	Membership = project.empty_membership
mut:
	file        ?FileId
	verified_at u64
	structure   u64
}

fn (s &DependencyScope) includes(store &vfs.Store, id FileId) !bool {
	if id in s.owners { return true }
	return s.admits(store.uri(id)!, .dependencies)
}

type ProjectEntry = storage.CacheEntry[ProjectMemo]

struct ProjectMemo {
	ProjectQuery
	root  FileId
	scope &DependencyScope
}

fn (m &ProjectMemo) cache_cost() uint {
	world := m.snapshot.world
	mut bytes := uint(world.file_ids().len) * sizeof(Source)
	for id in world.file_ids(m.root) {
		source := world.input[Source](id) or { continue }
		bytes += source.queries.syntax.tree.packed_bytes()
	}
	return bytes
}

fn (mut m ProjectMemo) overhead(files &Files) ?uint {
	changes := files.store.changes(m.verified_at)
	if !changes.complete { return none }
	mut bytes := uint(0)
	if colors := m.snapshot.file_colors {
		bytes = uint(colors.items.cap) * sizeof(ColorLiteral)
	}
	mut current := true
	for id in changes {
		source := m.snapshot.world.input[Source](id) or { continue }
		current = false
		if cached := files.files[id] {
			if cached.value.matches(source.view) { continue }
		}
		bytes += uint(source.view.text.content.len)
	}
	if current { m.verified_at = changes.revision }
	return bytes
}

@[heap; noinit]
pub struct Projects {
	files &Files
mut:
	scope      &DependencyScope = &DependencyScope{}
	workspaces []ProjectQuery
	projects   map[FileId]&ProjectEntry
	cache      &Cache[ProjectMemo] = &Cache[ProjectMemo]{}
pub mut:
	structure u64
}

pub fn Projects.new(files &Files) &Projects {
	return &Projects{ files: files }
}

pub fn (d &Projects) modules() Membership {
	return d.scope.Membership
}

pub fn (mut d Projects) install(input Membership, file ?FileId) bool {
	changed := d.scope.Membership != input
	if changed { d.scope = &DependencyScope{ Membership: input } }
	if file != none {
		d.scope.file = file
		d.scope.verified_at = d.files.store.changes(0).revision
		d.scope.structure = d.structure
	}
	if changed && input.owners.len == 0 {
		d.prune(d.cache.latest)
		d.files.pin(d.owned_inputs())
	}
	return changed
}

pub fn (mut d Projects) needs_discovery(input FileId) !bool {
	mut scope := d.scope_for(input) or { return true }
	d.scope = scope
	if scope.structure != d.structure { return true }
	file := scope.file or { return true }
	store := d.files.store
	if file != input && (scope.focus != '' || !store.is_open(file)) {
		return true
	}
	changes := store.changes(scope.verified_at)
	if scope.verified_at == changes.revision { return false }
	owner := scope.owners[input] or { return true }
	if !changes.complete { return true }
	snapshot := d.cached(owner.root) or { return true }
	for id in changes {
		changed := store.open_state_changed_since(id, scope.verified_at)
		if changed && scope.includes(store, id)! { return true }
		if id !in scope.owners { continue }
		source := snapshot.source(id) or { return true }
		current := store.view(id) or { return true }
		if !d.files.imports_unchanged(source, current)! { return true }
	}
	scope.verified_at = changes.revision
	return false
}

fn (d &Projects) scope_for(id FileId) ?&DependencyScope {
	current := d.scope
	if file := current.file {
		if current.same_module(file, id) { return current }
	}
	if entry := d.projects[id] { return entry.value.scope }
	for root, entry in d.projects {
		scope := entry.value.scope
		if scope.same_module(root, id) { return scope }
	}
	return none
}

pub fn (p &Projects) cached(root FileId) ?&Project {
	memo := p.projects[root] or { return none }
	return memo.value.snapshot
}

pub fn (mut d Projects) project(view View) !&Project {
	d.files.poll(0)!
	mut root := view.id
	if owner := d.scope.owners[view.id] { root = owner.root }
	mut previous := d.cache.latest
	if mut entry := d.projects[root] {
		same := voidptr(entry.value.scope) == voidptr(d.scope)
		if same { return d.refresh(mut entry) }
		previous = entry
	}
	prior := if memo := previous { memo.value.snapshot } else { none }
	inputs := if scope := d.scope.owners[view.id] {
		d.scope.groups[scope.context]
	} else {
		ModuleInputs([Module[FileId]{view.uri, [view.id]}])
	}
	query := ProjectQuery.capture(mut d.files, inputs, prior)!
	d.remove(root)
	memo := ProjectMemo{query, root, d.scope}
	d.projects[root] = d.cache.insert(memo, .evictable)
	d.prune(d.cache.latest)
	d.files.pin(d.owned_inputs())
	return query.snapshot
}

pub fn (mut d Projects) workspace(inputs ModuleInputs,
	base ?&Project) !&Project {
	if mut entry := d.cache.latest {
		if entry.value.modules == inputs { return d.refresh(mut entry) }
	}
	return d.contexts([inputs], base)![0]
}

pub fn (mut d Projects) contexts(inputs []ModuleInputs,
	base ?&Project) ![]&Project {
	mut results := []&Project{cap: inputs.len}
	if inputs.len == 0 { return results }
	for i, modules in inputs {
		if i >= d.workspaces.len { break }
		mut query := &d.workspaces[i]
		if query.modules != modules { break }
		results << query.refresh(mut d.files)!
	}
	ready := results.len
	if ready == inputs.len && ready == d.workspaces.len { return results }
	d.workspaces.trim(ready)
	for modules in inputs[ready..] {
		query := ProjectQuery.capture(mut d.files, modules, base)!
		d.workspaces << query
		results << query.snapshot
	}
	d.files.pin(d.owned_inputs())
	return results
}

fn (mut d Projects) refresh(mut entry ProjectEntry) !&Project {
	revision := entry.value.snapshot.revision
	value := entry.value.refresh(mut d.files)!
	if value.revision != revision { entry.changed() }
	entry.touch()
	return value
}

fn (mut d Projects) remove(key FileId) {
	mut entry := d.projects[key] or { return }
	entry.remove()
	d.projects.delete(key)
}

pub fn (mut d Projects) retain_open() {
	if d.files.store.open_count() == 0 {
		d = Projects{ files: d.files, structure: d.structure }
		d.files.clear()
		return
	}
	d.workspaces = []ProjectQuery{}
	d.prune(none)
	d.files.retain(d.owned_inputs())
}

fn (mut d Projects) prune(requested ?&ProjectEntry) {
	opened := d.files.store.open_files()
	target := if entry := requested { entry.value.root } else { none }
	mut retired := []FileId{}
	for root, entry in d.projects {
		if target == ?FileId(root) { continue }
		scope := entry.value.scope
		prior := target != none && scope.same_module(root, target)
		current := target != none && d.scope.same_module(root, target)
		keep := opened.any(scope.same_module(root, it))
		if prior || current || !keep { retired << root }
	}
	for key in retired { d.remove(key) }
}

fn (p &Projects) owned_inputs() map[FileId]bool {
	mut inputs := map[FileId]bool{}
	inputs.reserve(u32(p.scope.owners.len))
	mut retained := []bool{len: p.scope.groups.len}
	for root, entry in p.projects {
		memo := &entry.value
		memo.modules.retain(mut inputs)
		if voidptr(memo.scope) != voidptr(p.scope) { continue }
		scope := p.scope.owners[root] or { continue }
		retained[scope.context] = true
	}
	for query in p.workspaces { query.modules.retain(mut inputs) }
	for id in p.files.store.open_files() {
		inputs[id] = true
		owner := p.scope.owners[id] or { continue }
		if retained[owner.context] { continue }
		p.scope.groups[owner.context].retain(mut inputs)
		retained[owner.context] = true
	}
	return inputs
}

pub fn (mut p Projects) trim() []string {
	limit := p.files.cache_limit()
	mut left := limit
	for tier in [CacheLayer.results, .lookups, .calls]! {
		for mut q in p.workspaces { left -= q.trim(left, tier) }
		for _, mut e in p.projects { left -= e.value.trim(left, tier) }
	}
	if p.projects.len < 2 { return p.files.trim() }
	last := p.cache.cutoff(limit, p.files) or {
		return p.files.trim()
	}
	for {
		entry := p.cache.oldest or { break }
		p.remove(entry.value.root)
		if entry.value.root == last.value.root { break }
	}
	p.files.pin(p.owned_inputs())
	return p.files.trim()
}
