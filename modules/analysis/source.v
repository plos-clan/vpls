module analysis

import modules.ast { Call, ImportSegment, TokenCursor }
import modules.task { Control }
import modules.project as build
import modules.hir { BodyId, SymbolId, Span, NameSite, HeaderReference }
import modules.syntax { Element, Walk }
import modules.text { Encoding, Range }
import modules.vfs { FileId, View }
import modules.resolve { World, BoundBody, SourceBindings }

type RegionTarget = hir.BodyId | Span | syntax.Element

pub interface LocalProjects {
mut:
	project(view View) !&Project
}

@[noinit]
pub struct Source {
	queries &Regions @[required]
pub:
	view View @[required]
}

pub fn (s Source) file_id() FileId {
	return s.view.id
}

pub fn (s Source) index() &hir.Index {
	mut revision := s.queries.revision
	return revision.index()
}

pub fn (s Source) variant() ?build.SourceFile {
	return s.queries.variant
}

pub fn (s Source) declarations() &hir.IndexRevision {
	return s.queries.revision
}

fn (s Source) revise(content string, control Control) !Source {
	view := s.view.with_content(content)!
	mut buffer := s.queries.parsing
	base := s.queries.syntax
	parsed := buffer.revise(base, content, control)!
	mut before := s.queries.revision
	revision := before.next(parsed.tree)
	queries := &Regions{
		variant:  s.queries.variant
		syntax:   parsed
		revision: revision
		parsing:  buffer
	}
	return Source{queries, view}
}

fn (s Source) query_id(target RegionTarget) !BodyId {
	if target is Element && target.kind == .root { return BodyId(0) }
	range := match target {
		BodyId { return target }
		Element { Span{target.start, target.end} }
		Span { target }
	}
	length := s.view.text.content.len
	start, end := range.start, range.end
	if start < 0 || end < start || end > length {
		return error('query range outside source')
	}
	if target is Span && start == 0 && end == length { return BodyId(0) }
	at := if start == length && start > 0 { start - 1 } else { start }
	owner := s.index().owner(Span{at, end}) or { return BodyId(0) }
	return owner.body
}

fn (s Source) select_region(id BodyId) Element {
	tree := s.queries.tree(id)
	if id == 0 { return tree.root() }
	mut walk := tree.walk()
	return s.index().surface.region_node(id, mut walk) or { tree.root() }
}

fn (s Source) region(selection RegionTarget, control Control) !Element {
	control.poll(0)!
	id := s.query_id(selection)!
	node := s.select_region(id)
	expanded := s.expand(node, control)!
	if expanded.kind == .root { return expanded }
	if voidptr(expanded.tree) == voidptr(node.tree) { return expanded }
	mut queries := s.queries
	mut entry := queries.query(id)
	entry.value.parsed = ParsedRegion{expanded.tree, none}
	entry.changed()
	return expanded
}

pub fn (s Source) syntax_region(id BodyId, control Control) !Element {
	node := s.region(id, control)!
	if node.kind != .root || id == 0 { return node }
	return s.select_region(id)
}

pub fn (s Source) evaluated(id BodyId) ?&BoundBody {
	entry := s.queries.cached(id)?
	return entry.value.evaluated
}

pub fn (s Source) retain_body(facts &BoundBody) {
	mut owner := s.queries
	cache := owner.cache or { return }
	limit := owner.parsing.limit
	id := BodyId(facts.body.owner.ordinal)
	if cache.cost >= limit && id !in owner.slots { return }
	if owner.prepared(BodyId(0)) != none { return }
	mut entry := owner.query(id)
	if entry.value.prepared == none { entry.value.epoch = owner.epoch }
	entry.value.evaluated = facts
	entry.changed()
}

fn (s Source) expand(node Element, control Control) !Element {
	outline := s.queries.syntax
	if outline.entry == .file || voidptr(node.tree) != voidptr(outline.tree) {
		return node
	}
	if !node.contains(.unparsed_body) { return node }
	mut scratch := s.queries.parsing
	source := s.view.text.content
	if node.kind !in [.root, .unparsed_body] {
		fragment := scratch.source(node.borrowed_text(), .file, control)!
		if child := fragment.declaration_in(node) { return child }
	}
	complete := scratch.source(source, .file, control)!
	mut queries := s.queries
	queries.input(complete)
	return complete.tree.root()
}

pub fn (s Source) changed_bodies(before Source) map[int]bool {
	current := s.index().surface
	previous := before.index().surface
	old, content := before.view.text.content, s.view.text.content
	mut changed := map[int]bool{}
	for slot, origin in current.origins {
		prior := previous.origins[slot].range
		span := origin.range
		if span.same_content(prior, content, old) { continue }
		changed[slot + 1] = true
	}
	return changed
}

pub fn (s Source) local(offset int, projects ?LocalProjects,
	control Control) ?Resolved {
	if control.checkpoint(0) { return none }
	point := Span{offset, offset}
	index := s.index()
	owner := index.owner(point)?
	if index.declaration_at(owner.item, point) != none { return none }
	if s.header(owner.item, point) != none { return none }
	prepared := s.prepare(owner.body, control) or { return none }
	mut body := hir.Body.at(prepared.region.bodies, owner.item) or {
		prepared.region.enclosing(point)?
	}
	if body.shorthand.len > 0 && projects != none {
		mut provider := projects
		project := provider.project(s.view) or { return none }
		body = project.world.argument_scope(body)?
	}
	local := body.definition_at(offset)?
	if body.local(local.site.id).kind == .type_parameter { return none }
	return Resolved{local, s}
}

pub fn (s Source) range(span Span, encoding Encoding) !Range {
	return s.view.text.range(span.start, span.end, encoding)
}

fn (s Source) header(owner hir.ItemId, point Span) ?HeaderReference {
	index := s.index()
	origin := index.origin(owner)?
	if !origin.signature.contains(point) { return none }
	mut queries := s.queries
	mut query := queries.query(BodyId(owner.ordinal))
	refs := query.value.header or {
		found := index.header_refs(owner, queries.syntax.tree)?
		query.value.header = found
		query.changed()
		found
	}
	site := NameSite.at(refs.sites, point.start)?
	return HeaderReference{index, owner, site}
}

fn (s Source) prepare(site RegionTarget, check Control,
	mode ?hir.BodyMode) !PreparedRegion {
	check.poll(0)!
	key := s.query_id(site)!
	if ready := s.queries.prepared(key) { return ready }
	if site is Element { return s.lower(site, check, mode) }
	node := s.select_region(key)
	return s.lower(s.expand(node, check)!, check, mode)
}

fn (s Source) prepare_body(id BodyId, mut walk Walk,
	control Control) !PreparedRegion {
	if cached := s.queries.prepared(id) { return cached }
	index := s.index()
	tree := s.queries.syntax.tree
	node := index.surface.region_node(id, mut walk) or { tree.root() }
	return s.lower(s.expand(node, control)!, control)
}

fn (s Source) lower(node Element, control Control,
	mode ?hir.BodyMode) !PreparedRegion {
	mut owner := s.queries
	parse := owner.parsed()
	full := parse != none && voidptr(parse.tree) == voidptr(node.tree)
	epoch := if full { owner.epoch } else { u64(0) }
	mut work := hir.BodyLowering{ control: control }
	if node.kind != .root && mode != none { work.mode = mode }
	mut previous := if full && node.kind == .root && owner.slots.len > 1 {
		owner.bodies(epoch, control)!
	} else {
		map[int]&hir.Body{}
	}
	key := s.query_id(node)!
	if facts := s.evaluated(key) { previous[int(key)] = facts.body }
	region := work.region(s.index(), node, previous)!
	mut entry := owner.query(region.id)
	entry.value.epoch = epoch
	entry.value.prepared = &region
	entry.value.bound = none
	entry.value.display = none
	entry.changed()
	if region.id == 0 && owner.slots.len > 1 { owner.discard(BodyId(0)) }
	return PreparedRegion{&region, entry}
}

fn (source Source) bind(target RegionTarget, world &World) !SourceBindings {
	prepared := source.prepare(target, world.control, .checked)!
	mut queries := prepared.entry
	if cached := queries.value.bound {
		if bound := cached.in_world(world) { return bound }
	}
	bound := world.bind_source(prepared.region)!
	world.control.poll(0)!
	facts := bound.BindingFacts
	queries.value.bound = &facts
	queries.value.display = none
	queries.changed()
	return bound
}

pub fn (s Source) declaration(symbol SymbolId) ?Declaration {
	if symbol.kind != .declaration { return none }
	return Declaration.from(s, s.index().definition(symbol)?)
}

fn (s Source) remap(symbol SymbolId) ?Declaration {
	ordinal := symbol.owner.ordinal
	index := s.index()
	if ordinal <= 0 || ordinal > index.surface.items.len { return none }
	owner := index.id(ordinal - 1)
	return s.declaration(index.declaration(owner, symbol.slot)?)
}

pub fn (s Source) declaration_at(offset int) ?Declaration {
	point := Span{offset, offset}
	index := s.index()
	owner := index.enclosing(point)?
	link := index.declaration_at(owner, point)?
	return Declaration.from(s, link.target)
}

pub fn (s Source) call(offset int, control Control) ?CallSite {
	prepared := s.region(Span{offset, offset}, control) or { return none }
	call := Call.at(prepared, offset)?
	name := call.callee.name()?
	return CallSite{s.view, name.start, call.argument}
}

pub fn (s Source) module_path_at(offset int) ?ImportSegment {
	parsed := s.queries.syntax
	mut node := parsed.tree.root()
	for node.kind in [.root, .comptime_if, .comptime_block] {
		mut children := node.children()
		node = children.enclosing(offset - 1, offset)?
	}
	if node.kind != .import_declaration { return none }
	broken := parsed.lexical.any(it.start < offset && offset <= it.end)
	if broken { return none }
	return ImportSegment.at(node, offset)
}

pub fn (s Source) completion(at int, control Control) ?CompletionQuery {
	root := s.region(Span{at, at}, control) or { return none }
	input := CompletionInput{s, root, control}
	return input.at(at)
}

pub fn (source Source) completions(offset int, limit int,
	control Control) !Completions {
	control.poll(0)!
	source.view.text.position(offset, .utf8)!
	if limit <= 0 { return error('completion limit must be positive') }
	query := source.completion(offset, control) or {
		control.poll(0)!
		span := Span{offset, offset}
		site := CompletionSite{source.view, offset, span, false, .plain}
		return Completions{ CompletionSite: site }
	}
	return query.complete(none, limit)
}

pub fn (s Source) import_targets(selection Span,
	control Control) []CompletionQuery {
	root := s.region(selection, control) or { return [] }
	path := TokenCursor.at(root, selection.start) or { return [] }
	word := path.token
	if !word.token.is_word() || selection.end > word.end { return [] }
	mut queries := []CompletionQuery{cap: 2}
	input := CompletionInput{s, root, control}
	if direct := input.at(word.end) { queries << direct }
	mut rest := root.walk()
	rest.skip_children(word)
	dot := rest.token() or { return queries }
	if dot.token != .dot { return queries }
	member := rest.token() or { return queries }
	if !member.token.is_word() { return queries }
	if qualified := input.at(member.end) { queries << qualified }
	return queries
}
