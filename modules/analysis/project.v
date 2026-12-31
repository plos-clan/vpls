module analysis

import modules.lexer { Identifier }
import modules.text { Replacement }
import modules.project { Module }
import modules.resolve {
	DispatchIndex,
	FileDispatch,
	ProviderQuery,
	HierarchyType,
	RenameCheck,
	MemberSite,
	World,
	Diagnostics,
}
import modules.vfs { FileId }
import modules.hir {
	DefinitionLink,
	ItemId,
	SymbolId,
	Occurrence,
	Occurrences,
	Span,
}

pub type DefinitionSite = hir.DefinitionLink | resolve.MemberSite

@[noinit]
pub struct ImplementationQuery {
	Declaration
pub:
	owner        ItemId
	origin_range Span
}

pub struct TypeDeclaration {
	HierarchyType
	Declaration
}

@[heap; noinit]
pub struct Project {
mut:
	world       &World
	occurrences ?ReferenceMemo
	file_colors ?FileColors
	dispatches  &DispatchIndex = &DispatchIndex{}
pub:
	revision        u64
	declarations_at u64
}

pub fn Project.new(revision u64, inputs []Module[Source],
	previous ?&Project) !&Project {
	for input in inputs {
		mixed := input.files.any(it.view.revision != revision)
		if mixed { return error('mixed revisions') }
	}
	prior := if base := previous { ?&World(base.world) } else { none }
	world := World.new(inputs, prior)!
	return Project.indexed(world, revision)
}

fn Project.indexed(world &World, revision u64) &Project {
	return &Project{
		world:           world
		revision:        revision
		declarations_at: revision
	}
}

pub fn (p &Project) diagnostics(id FileId, file &File,
	previous ?&Diagnostics) !&Diagnostics {
	source := p.source(id) or { return error('diagnostic source missing') }
	if voidptr(file.text) != voidptr(source.view.text) {
		return error('diagnostic source changed')
	}
	return p.world.diagnostics(id, file.syntax, previous)
}

pub fn (p &Project) source(file FileId) ?Source {
	source := p.world.input[Source](file)?
	view := source.view.at_revision(p.revision)
	return Source{ ...source, view: view }
}

pub fn (p &Project) refresh(revision u64, sources []Source) !&Project {
	if revision < p.revision { return error('stale project revision') }
	mixed := sources.any(it.view.revision != revision)
	if mixed { return error('mixed revisions') }
	world := p.world.refresh(sources)!
	if !world.same_declarations(p.world) {
		return Project.indexed(world, revision)
	}
	return &Project{
		...p
		world:       world
		revision:    revision
		occurrences: p.reference_changes(sources)
		dispatches:  p.dispatches.revised(p.world, sources)
		file_colors: none
	}
}

fn (p &Project) named(file FileId, alias string, name string) ?Declaration {
	found := p.world.lookup(file, name, alias)
	if found !is resolve.Definition { return none }
	return p.declared(found.id)
}

pub fn (p &Project) declared(symbol SymbolId) ?Declaration {
	return p.source(symbol.owner.file)?.declaration(symbol)
}

pub fn (p &Project) definition_site(file FileId, offset int) ?DefinitionSite {
	if p.world.control.checkpoint(0) { return none }
	input := p.source(file)?
	point := Span{offset, offset}
	index := input.index()
	owner := index.owner(point)?
	if link := index.declaration_at(owner.item, point) { return link }
	if reference := input.header(owner.item, point) {
		return p.world.header_definition(reference)
	}
	source := input.bind(owner.body, p.world) or { return none }
	if link := source.definition_at(offset) { return link }
	return hir.NameSite.at(source.dependent, offset)
}

pub fn (p &Project) definition(file FileId, offset int) ?DefinitionLink {
	site := p.definition_site(file, offset)?
	if site is DefinitionLink { return site }
	member := site as MemberSite
	targets := p.members(member)
	if targets.len != 1 { return none }
	target := p.world.definition(targets[0])?
	return DefinitionLink{member.selection, target}
}

pub fn (p &Project) members(member MemberSite) []SymbolId {
	if member.targets.len > 0 { return member.targets }
	owner := member.body.owner
	decl := p.declared(owner.symbol()) or { return [] }
	mut query := ReferencePlan.new(decl)
	index := query.dispatch(p) or { return [] }
	return index.members(owner.file, member.selection.start)
}

pub fn (p &Project) hover(file FileId, offset int) ?Hover {
	link := p.definition(file, offset)?
	symbol := link.target.symbol
	source := p.source(symbol.owner.file)?
	if symbol.kind == .declaration {
		decl := Declaration.from(source, link.target)
		module_name := source.index().surface.module_name
		owner := source.view.id
		path := p.world.import_path(file, owner) or { module_name }
		return Hover{decl.describe(.members), link.source, path}
	}
	if symbol.kind == .parameter {
		name := link.target.selection.text(source.view.text.content)
		description := Description{ signature: 'type parameter ${name}' }
		return Hover{description, link.source, ''}
	}
	point := Span{offset, offset}
	bound := source.bind(point, p.world) or { return none }
	local := bound.semantics.local(symbol)?
	resolved := Resolved{hir.LocalMatch{local, link}, source}
	typ := bound.local_label(resolved.LocalMatch)
	return resolved.hover(typ)
}

pub fn (p &Project) type_definition(file FileId,
	offset int) ?DefinitionLink {
	link := p.definition(file, offset)?
	destination := p.world.type_destination(link.target)?
	if destination is hir.DefinitionTarget {
		return DefinitionLink{link.source, destination}
	}
	source := p.source(file)?
	bound := source.bind(Span{offset, offset}, p.world) or { return none }
	origin := destination as resolve.BodyType
	target := origin.at(&bound, link)?
	return DefinitionLink{link.source, target}
}

pub fn (p &Project) implementation_at(file FileId,
	offset int) ?ImplementationQuery {
	link := p.definition(file, offset)?
	decl := p.declared(link.target.symbol)?
	item := decl.item
	if item.kind == .interface_declaration {
		return ImplementationQuery{decl, decl.symbol.owner, link.source}
	}
	if item.kind != .interface_method || item.parent < 0 { return none }
	parent := decl.source.index().id(item.parent)
	return ImplementationQuery{decl, parent, link.source}
}

pub fn (p &Project) providers(mut query ProviderQuery, test ?FileId) ! {
	query.collect(p.world, test)!
}

pub fn (p &Project) implementations(q ImplementationQuery) ![]ItemId {
	mut providers := ProviderQuery{ owner: q.owner }
	providers.collect(p.world)!
	impls := providers.finish()
	id := q.symbol.owner
	if !impls.generic { return impls.targets(id) }
	mut query := ReferencePlan.new(q.Declaration)
	active := FileDispatch.from(id, [query.dispatch(p)!])
	return impls.targets(id, active)
}

pub fn (p &Project) type_declaration(owner ItemId) ?TypeDeclaration {
	typ := p.world.hierarchy_type(owner)?
	return TypeDeclaration{typ, p.declared(owner.symbol())?}
}

pub fn (p &Project) hierarchy_type(file FileId, offset int) ?TypeDeclaration {
	symbol := p.type_definition(file, offset)?.target.symbol
	if symbol.kind != .declaration { return none }
	return p.type_declaration(symbol.owner)
}

fn (p &Project) reference_changes(sources []Source) ?ReferenceMemo {
	memo := p.occurrences or { return none }
	if sources.len == 0 { return memo }
	if memo.found.dispatch.has(.dependent) { return none }
	mut pending := memo.pending.clone()
	for source in sources { pending[source.view.id] = true }
	return ReferenceMemo{ ...memo, pending: pending }
}

pub fn (mut p Project) references(file FileId, offset int) Occurrences {
	site := p.definition_site(file, offset) or { return hir.no_occurrences }
	return p.usages(site, none)
}

pub fn (mut p Project) usages(site DefinitionSite, only ?FileId) Occurrences {
	if site is MemberSite {
		mut uses := []Occurrence{}
		for id in p.members(site) {
			uses << p.declaration_references(id, only).items
		}
		return Occurrences.sorted(mut uses)
	}
	link := site as DefinitionLink
	symbol := link.target.symbol
	if symbol.kind == .declaration {
		return p.declaration_references(symbol, only).Occurrences
	}
	source := p.source(symbol.owner.file) or { return hir.no_occurrences }
	bound := source.bind(link.source, p.world) or {
		return hir.no_occurrences
	}
	mut hits := []Occurrence{}
	bound.occurrences(symbol, mut hits)
	if p.world.control.checkpoint(0) { return hir.no_occurrences }
	return Occurrences.sorted(mut hits).in_file(only)
}

pub fn (p &Project) external_uses(id FileId) !resolve.ReferenceIndex {
	source := p.source(id) or { return error('missing source') }
	bindings := source.bind(hir.BodyId(0), p.world)!
	return bindings.external()
}

pub fn (mut p Project) declaration_references(symbol SymbolId,
	only ?FileId, plan ?&ReferencePlan) References {
	memo := p.occurrences or { ReferenceMemo{ symbol: symbol } }
	reuse := p.occurrences != none && memo.symbol == symbol
	pending := memo.pending
	fresh := if id := only { id !in pending } else { pending.len == 0 }
	if reuse && fresh {
		return References{memo.found.in_file(only), memo.found.dispatch}
	}
	decl := p.declared(symbol) or { return References{} }
	mut changed := ?[]FileId(none)
	mut entries := []Occurrence{}
	if file := only {
		changed = [file]
	} else if reuse {
		changed = memo.pending.keys()
		entries = memo.found.items.filter(it.file !in memo.pending)
	}
	query := NamedRegions{p, decl, decl.name()}
	mut search := ReferenceSearch{
		NamedRegions: query
		entries:      entries
		plan:         plan
	}
	file := symbol.owner.file
	if changed == none || file in changed {
		search.entries << Occurrence{file, decl.selection, .declaration}
	}
	files := changed or { query.files() }
	for id in files { search.scan(id, .direct) }
	search.instances(only)
	if p.world.control.checkpoint(0) { return References{} }
	uses := Occurrences.sorted(mut search.entries).in_file(only)
	found := References{uses, search.dispatch}
	if only == none { p.occurrences = ReferenceMemo{symbol, found, {}} }
	return found
}

pub fn (p &Project) rename(symbol SymbolId, name Identifier) !References {
	decl := p.declared(symbol) or { return error('stale declaration') }
	decl.check_rename()!
	spelling := decl.item.names[symbol.slot]
	if hir.TypeClass.builtin(name.name) != none {
		return error('reserved type name')
	}
	if spelling[0].is_capital() != name.name[0].is_capital() {
		return error('rename must preserve V type and value naming')
	}
	check := RenameCheck.new(p.world, symbol, name)!
	found := p.declaration_references(symbol)
	if found.dispatch.has(.shared) {
		return error('member has multiple targets')
	}
	control := p.world.control
	control.poll(0)!
	if found.items.len == 0 { return error('no declaration occurrences') }
	mut preview := RenamePreview{
		NamedRegions: NamedRegions{p, decl, decl.name()}
		RenameCheck:  check
		expected:     []Occurrence{cap: found.items.len}
	}
	preview.verify(found)!
	return found
}

pub fn (p &Project) organize_imports(file FileId,
	parsed &File) ![]Replacement {
	source := p.source(file) or { return [] }
	section := ImportSection.read(source) or { return [] }
	mut analysis := ImportAnalysis{ project: p, file: file }
	return section.edits(mut analysis, parsed)
}

pub fn (p &Project) highlights[T](file FileId, range Span, mut output T) ! {
	mut query := RangeQuery.open(p, file, range)!
	for {
		node := query.next() or { return p.world.control.poll(0) }
		query.highlight(node, mut output)!
	}
}

pub fn (p &Project) inlay_hints(file FileId, range Span) ![]Inlay {
	mut query := RangeQuery.open(p, file, range)!
	labels := p.world.type_labels(file) or { return error('missing source') }
	mut hints := InlayHints{ types: labels }
	for {
		node := query.next() or { break }
		if node.kind != .token { hints.region(query.bind(node)!)! }
	}
	p.world.control.poll(0)!
	return hints.finish()
}
