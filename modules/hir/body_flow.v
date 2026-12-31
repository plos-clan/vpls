module hir

import modules.sequence { partition_point }

@[noinit]
pub struct ScopeId {
	index int @[required]
}

pub const root_scope = ScopeId{0}

struct Join {
mut:
	first ScopeId = root_scope
	last  ScopeId = root_scope
	paths int
}

struct LexicalScope {
	parent   ScopeId
	boundary ScopeId
	function int
mut:
	argument ?int
	interval Span
	join     int = -1
	exits    bool
}

type LexicalScopes = []LexicalScope

fn (mut b BodyDetails) fork(first ScopeId, alternative ?ScopeId) {
	slot := b.joins.len
	b.scopes[first.index].join = slot
	if other := alternative { b.scopes[other.index].join = slot }
	b.joins << Join{first, alternative or { first }, 2}
}

fn (mut scopes LexicalScopes) index_subtrees(mut joins []Join) {
	scopes[0].interval = Span{0, 1}
	if scopes.len == 1 { return }
	mut sizes := []int{len: scopes.len, init: 1}
	for i := scopes.len - 1; i > 0; i-- {
		inner := &scopes[i]
		parent := inner.parent.index
		sizes[parent] += sizes[i]
		if !inner.exits { continue }
		if inner.function != scopes[parent].function { continue }
		if inner.join >= 0 { joins[inner.join].paths-- }
		if inner.join >= 0 && joins[inner.join].paths > 0 { continue }
		scopes[parent].exits = true
	}
	for i in 1 .. scopes.len {
		parent := scopes[i].parent.index
		outer := scopes[parent].interval
		start := outer.end
		scopes[parent].interval = Span{outer.start, start + sizes[i]}
		scopes[i].interval = Span{start, start + 1}
	}
}

pub fn (b &Body) contains(outer ScopeId, inner ScopeId) bool {
	parent := b.scopes[outer.index].interval
	return parent.contains(b.scopes[inner.index].interval)
}

pub struct Reaching {
pub:
	definite ?int
	choices  []int
}

struct Coverage {
mut:
	closed ScopeId = root_scope
	paths  int
}

struct ReadPoint {
	body  &Body
	scope ScopeId
mut:
	seen []Coverage
}

fn (mut r ReadPoint) accept(id ReferenceId) ?bool {
	b := r.body
	mut scope := b.reference(id).scope
	mut certain := true
	for {
		if b.contains(scope, r.scope) { return certain }
		current := scope
		entry := b.scopes[current.index]
		if entry.exits { return none }
		scope = entry.parent
		if entry.function != b.scopes[scope.index].function { return none }
		if entry.join < 0 { continue }
		join := b.joins[entry.join]
		first := b.scopes[join.first.index].interval.start
		last := b.scopes[join.last.index].interval.end
		arms := Span{first, last}
		if arms.contains(b.scopes[r.scope.index].interval) { return none }
		if r.seen.len == 0 { r.seen = []Coverage{len: b.joins.len} }
		mut active := &r.seen[entry.join]
		if active.closed == current { return none }
		if !certain { continue }
		active.closed = current
		active.paths++
		certain = active.paths == join.paths
	}
	return none
}

pub fn (b &Body) reaching[T](history []T, ref ReferenceId,
	at int) Reaching {
	before := fn (w T, pos int) bool { return w.end <= pos }
	stop := partition_point(history, at, before)
	mut read := ReadPoint{b, b.reference(ref).scope, []}
	mut choices := []int{}
	for i := stop - 1; i >= 0; i-- {
		certain := read.accept(history[i].target) or { continue }
		if certain { return Reaching{i, choices} }
		choices << i
	}
	return Reaching{none, choices}
}
