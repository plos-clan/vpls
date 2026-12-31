module hir

import arrays { stable_sort }
import modules.sequence { partition_point }

@[noinit]
pub struct LocalId {
	index int @[required]
}

pub fn (a LocalId) < (other LocalId) bool {
	return a.index < other.index
}

pub fn (id LocalId) symbol(owner ItemId) SymbolId {
	return SymbolId{.local, id.index, owner}
}

@[noinit]
pub struct Ids[T] {
	end int
mut:
	next int
}

pub fn (mut i Ids[T]) next() ?T {
	if i.next == i.end {
		return none
	}
	id := T{ index: i.next }
	i.next++
	return id
}

pub fn (i Ids[T]) taken(rest Ids[T]) Ids[T] {
	return Ids[T]{rest.next, i.next}
}

pub fn (i Ids[T]) includes(id T) bool {
	return id.index >= i.next && id.index < i.end
}

pub enum LocalKind as u8 {
	pattern
	parameter
	receiver
	variable
	iterator
	receive
	reflection
	type_name
	type_parameter
	guard
	capture
	implicit
	contextual
}

fn (kind LocalKind) label() string {
	return match kind {
		.receive { 'receive binding' }
		.reflection { 'reflection binding' }
		.type_name { 'local type' }
		.type_parameter { 'type parameter' }
		.guard { 'guard binding' }
		.implicit { 'implicit binding' }
		else { kind.str() }
	}
}

@[noinit]
pub struct Local {
pub:
	name    string
	scope   ScopeId
	visible int
	kind    LocalKind
	mutable bool
}

fn (l Local) capture_reference() ?ReferenceId {
	if l.kind != .capture { return none }
	return ReferenceId{l.visible - 1}
}

struct SparseEntry[K, V] {
	id    K
	value V
}

@[noinit]
pub struct SparseMap[K, V] {
mut:
	entries []SparseEntry[K, V]
}

fn (mut m SparseMap[K, V]) append(id K, value V) {
	assert m.entries.len == 0 || m.entries.last().id < id
	m.entries << SparseEntry[K, V]{id, value}
}

pub fn (m &SparseMap[K, V]) get(id K) ?V {
	before := fn (entry SparseEntry[K, V], key K) bool { return entry.id < key }
	slot := partition_point(m.entries, id, before)
	entry := m.entries[slot] or { return none }
	return if entry.id == id { entry.value } else { none }
}

fn (m &SparseMap[K, V]) cost() uint {
	return uint(m.entries.cap) * sizeof(SparseEntry[K, V])
}

pub struct InputRange {
	scope ScopeId
pub:
	range Span
}

struct BodyDetails {
mut:
	scopes      LexicalScopes
	joins       []Join
	operands    []ExpectedType
	projections []ValueUse
	annotations SparseMap[ReferenceId, TypeShape]
	signatures  SparseMap[LocalId, Span]
	bindings    []ArgumentBinding
	captures    ?SparseMap[LocalId, LocalId]
	evidence    []ValueInput
	operations  []Operation
pub:
	locals       []Local
	references   []Reference
	actuals      SparseMap[ReferenceId, InputRange]
	applications SparseMap[ReferenceId, TypeArguments]
	patterns     SparseMap[ReferenceId, ReferenceUse]
	bounds       []TypeGuard
	types        SparseMap[LocalId, ValueOrigin]
}

pub enum ArgumentBinding as u8 {
	unknown
	array
	ordinary
}

pub struct ArgumentSite {
pub:
	slot    int
	binding ArgumentBinding
}

enum NameUse {
	lookup
	type_name
	value
}

pub struct BodyEffects {
	keys SparseMap[ReferenceId, CollectionKey]
pub:
	checks    []TypeCheck
	callbacks ?&Callbacks
}

fn (e &BodyEffects) cache_cost() uint {
	mut bytes := sizeof(BodyEffects) + e.keys.cost()
	bytes += uint(e.checks.cap) * sizeof(TypeCheck)
	table := e.callbacks or { return bytes }
	bytes += sizeof(Callbacks)
	bytes += uint(table.keys.len) * (sizeof(string) + sizeof(int))
	bytes += uint(table.entries.cap) * sizeof(ReferenceId)
	return bytes + uint(table.unresolved.cap) * sizeof(CallbackEntry)
}

@[heap; noinit]
pub struct Body {
	BodyDetails
	names LocalNames
pub:
	local_sites     SiteRanges[LocalId]
	reference_sites SiteRanges[ReferenceId]
	owner           ItemId
	range           Span
	inputs          BodyInputs
	shorthand       []ReferenceId
	effects         ?&BodyEffects
}

fn (mut body Body) bind_captures() {
	mut captures := SparseMap[LocalId, LocalId]{}
	for id in body.declarations() {
		use := body.local(id).capture_reference() or { continue }
		mut parent := body.resolve(use) or { continue }
		captured := body.local(parent).kind == .capture
		if captured { parent = captures.get(parent) or { continue } }
		captures.append(id, parent)
	}
	body.captures = captures
}

pub fn (b &Body) cache_cost() uint {
	mut bytes := uint(b.locals.cap) * sizeof(Local)
	bytes += uint(b.names.cap) * sizeof(ScopedLocal)
	bytes += uint(b.inputs.words.cap) * sizeof(InputWord)
	bytes += uint(b.scopes.cap) * sizeof(LexicalScope)
	bytes += uint(b.joins.cap) * sizeof(Join)
	bytes += uint(b.references.cap) * sizeof(Reference)
	bytes += uint(b.operands.cap) * sizeof(ExpectedType)
	bytes += uint(b.evidence.cap) * sizeof(ValueInput)
	bytes += uint(b.projections.cap) * sizeof(ValueUse)
	bytes += b.types.cost() + uint(b.shorthand.cap) * sizeof(ReferenceId)
	if captures := b.captures { bytes += captures.cost() }
	bytes += b.signatures.cost() + b.annotations.cost()
	bytes += b.actuals.cost() + uint(b.operations.cap) * sizeof(Operation)
	bytes += b.patterns.cost() + b.applications.cost()
	bytes += uint(b.bounds.cap) * sizeof(TypeGuard)
	if effects := b.effects {
		bytes += effects.cache_cost()
	}
	for entry in b.applications.entries {
		bytes += uint(entry.value.terms.cap) * sizeof(TypeArgument)
	}
	return bytes + b.local_sites.cost() + b.reference_sites.cost()
}

pub fn (b &Body) argument_site(local Local) ?ArgumentSite {
	if local.kind != .contextual { return none }
	slot := b.scopes[local.scope.index].argument?
	rule := b.bindings[slot] or { ArgumentBinding.unknown }
	return ArgumentSite{slot, rule}
}

pub fn (b &Body) bind_arguments[T](mut resolver T) &Body {
	count := b.shorthand.len
	mut view := Body{ ...b, captures: none }
	view.bindings = []ArgumentBinding{cap: count}
	for slot in 0 .. count {
		view.bindings << resolver.classify(&view, slot)
	}
	if b.captures != none && b.captures.entries.len > 0 {
		view.bind_captures()
	}
	return &view
}

pub fn (b &Body) key(id ReferenceId) CollectionKey {
	b.applications.get(id) or { return KeyForm.direct }
	effects := b.effects or { return KeyForm.dynamic }
	return effects.keys.get(id) or { KeyForm.dynamic }
}

pub fn (b &Body) local(id LocalId) Local {
	return b.locals[id.index]
}

pub fn (b &Body) reference(id ReferenceId) Reference {
	return b.references[id.index]
}

pub fn (b &Body) reference_range(id ReferenceId) ?Span {
	ref := b.reference(id)
	if ref.kind != .element_call { return b.reference_sites.selection(id) }
	callee := ReferenceId{ref.slot}
	return b.reference_sites.selection(callee)
}

pub fn (b &Body) specializes(item &Item) bool {
	return item.is_template() || b.locals.any(it.kind == .reflection)
}

pub fn (b &Body) uses() Ids[ReferenceId] {
	return Ids[ReferenceId]{ end: b.references.len }
}

pub fn (b &Body) split_scope(scope ScopeId,
	mut refs Ids[ReferenceId]) Ids[ReferenceId] {
	start := refs.next
	for refs.next < refs.end {
		child := b.references[refs.next]
		if !b.contains(scope, child.scope) { break }
		refs.next++
	}
	return Ids[ReferenceId]{refs.next, start}
}

pub fn (b &Body) declarations() Ids[LocalId] {
	return Ids[LocalId]{ end: b.locals.len }
}

pub fn Body.at(bodies []&Body, id ItemId) ?&Body {
	start := partition_point(bodies, id, fn (item &Body, key ItemId) bool {
		return item.owner < key
	})
	if start == bodies.len || bodies[start].owner != id {
		return none
	}
	return bodies[start]
}

pub fn (b &Body) projections(origin ValueOrigin) []ValueUse {
	uses := b.projections[origin.start..origin.end]
	if uses.len == 0 || uses[0] != .dereference { return uses }
	root := origin.reference() or { return uses }
	id := b.resolve(root) or { return uses }
	local := b.local(id)
	input := local.kind in [.receiver, .parameter]
	return if input && local.mutable { uses[1..] } else { uses }
}

pub fn (body &Body) original(id LocalId) ?LocalId {
	mut local := id
	for {
		use := body.local(local).capture_reference() or { return local }
		if captures := body.captures { return captures.get(local) }
		local = body.resolve(use)?
	}
	return none
}

pub fn (body &Body) names_at(id ReferenceId) NameScope {
	ref := body.reference(id)
	use := match ref.kind {
		.type_name, .signature_type { NameUse.type_name }
		.value, .write, .callee {
			if ref.unqualified() { NameUse.value } else { .lookup }
		}
		else { NameUse.lookup }
	}
	return NameScope{body, ref.scope, id.index, use}
}

pub fn (b &Body) branch(id ReferenceId) BranchTest {
	return b.operations[b.reference(id).slot] as BranchTest
}

pub fn (body &Body) formula(id ReferenceId) ?Formula {
	ref := body.references[id.index] or { return none }
	if ref.kind != .computed { return none }
	op := body.operations[ref.slot]
	inputs := body.actuals.get(id)?
	return Formula{op, inputs.range}
}

pub fn (body &Body) argument_names(id ReferenceId) ?NameScope {
	inputs := body.actuals.get(id)?
	return NameScope{body, inputs.scope, id.index, .value}
}

fn (body &Body) value_binding(id ReferenceId) ?LocalId {
	local := body.resolve(id)?
	if body.local(local).kind == .type_parameter { return none }
	return local
}

pub fn (body &Body) resolve(id ReferenceId) ?LocalId {
	ref := body.reference(id)
	if !ref.unqualified() { return none }
	names := body.names_at(id)
	return names.binding(names.visible(ref.name)?)
}

pub fn (b &Body) binding(ref ReferenceId) ?(int, ReferenceId) {
	local := b.original(b.resolve(ref)?)?
	source := b.types.get(local)?.reference()?
	if source.index >= ref.index { return none }
	return local.index, source
}

pub fn (b &Body) origin(id ReferenceId) ReferenceId {
	mut ref := id
	for {
		_, parent := b.binding(ref) or { break }
		ref = parent
	}
	return ref
}

pub fn (body &Body) definition_at(offset int) ?LocalMatch {
	site := body.local_sites.at(offset) or {
		reference := body.reference_sites.at(offset)?
		id := body.resolve(reference.id)?
		NameSite[LocalId]{id, reference.selection}
	}
	original := body.original(site.id)?
	if body.local(original).kind == .pattern { return none }
	local := LocalSource{body, original}
	return local.at(site.selection)
}

pub fn (b &Body) call_inputs(id ReferenceId) ?[]ValueInput {
	return b.arguments(b.actuals.get(id)?.range)
}

pub fn (b &Body) arguments(range Span) []ValueInput {
	return b.evidence[range.start..range.end]
}

pub fn (b &Body) annotation(id ReferenceId) TypeShape {
	return b.annotations.get(id) or { nominal_shape }
}

@[noinit]
pub struct NameScope {
	body  &Body
	scope ScopeId
	at    int
	use   NameUse
}

pub fn (s NameScope) binding(first LocalEntry) ?LocalId {
	if first.duplicate { return none }
	local := s.body.local(first.id)
	if local.kind in [.type_name, .type_parameter] { return first.id }
	if s.use == .type_name { return none }
	boundary := s.body.scopes[s.scope.index].boundary
	return if local.scope.index < boundary.index { none } else { first.id }
}

pub fn (s NameScope) visible(name &string) ?LocalEntry {
	return s.body.names.group(*name).visible(s)
}

pub fn (s NameScope) completions(prefix string, limit int) Candidates {
	if s.use != .value || limit <= 0 { return Candidates{} }
	names := s.body.names
	start := names.lower_bound(prefix)
	mut candidates := []Candidate{cap: int_min(limit, names.len - start)}
	mut slot := start
	for slot < names.len {
		name := names[slot].local.name
		if !name.starts_with(prefix) { break }
		group := names.group_at(slot)
		slot += group.len
		entry := group.visible(s) or { continue }
		local := s.binding(entry) or { continue }
		kind := s.body.local(local).kind
		if kind in [.type_name, .type_parameter] { continue }
		if kind in [.reflection, .pattern, .contextual] { continue }
		if kind == .capture && s.body.original(local) == none { continue }
		if candidates.len == limit {
			return Candidates{candidates, true}
		}
		candidates << Candidate{ name: name, kind: .variable }
	}
	return Candidates{candidates, false}
}

@[noinit]
pub struct SiteRanges[T] {
	first int
	slots []int
pub:
	ordered []NameSite[T]
}

fn SiteRanges.indexed[T](mut sites []NameSite[T]) SiteRanges[T] {
	if sites.len == 0 { return SiteRanges[T]{} }
	first := sites[0].id.index
	width := sites.last().id.index - first + 1
	if !NameSite.order(mut sites) && width == sites.len {
		return SiteRanges[T]{ first: first, ordered: sites }
	}
	mut slots := []int{len: width}
	for slot, site in sites { slots[site.id.index - first] = slot }
	return SiteRanges[T]{first, slots, sites}
}

pub fn (s &SiteRanges[T]) selection(id T) ?Span {
	index := id.index - s.first
	slot := s.slots[index] or { index }
	site := s.ordered[slot] or { return none }
	return if site.id.index == id.index { site.selection } else { none }
}

pub fn (s SiteRanges[T]) at(offset int) ?NameSite[T] {
	return NameSite.at(s.ordered, offset)
}

fn (s &SiteRanges[T]) cost() uint {
	sites := uint(s.ordered.cap) * sizeof(NameSite[T])
	return sites + uint(s.slots.cap) * sizeof(int)
}

pub struct NameSite[T] {
pub:
	id        T    @[required]
	selection Span @[required]
}

pub fn NameSite.order[T](mut sites []T) bool {
	mut moves := 0
	for slot in 1 .. sites.len {
		site := sites[slot]
		mut at := slot
		for at > 0 {
			previous := sites[at - 1]
			if previous.selection.start <= site.selection.start { break }
			sites[at] = previous
			at--
		}
		if at == slot { continue }
		sites[at] = site
		moves += slot - at
		if moves < sites.len { continue }
		stable_sort(mut sites, fn (left T, right T) bool {
			return left.selection.start < right.selection.start
		})
		return true
	}
	return moves > 0
}

pub fn NameSite.first_at[T](sites []T, offset int) int {
	return partition_point(sites, offset, fn (site T, at int) bool {
		return site.selection.end <= at
	})
}

pub fn NameSite.at[T](sites []T, offset int) ?T {
	start := NameSite.first_at(sites, offset)
	site := sites[start] or { return none }
	return if offset < site.selection.start { none } else { site }
}
