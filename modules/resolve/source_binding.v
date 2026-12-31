module resolve

import modules.lexer { Identifier }
import modules.ast { DeclarationKind }
import modules.hir {
	Body,
	Region,
	Occurrence,
	Span,
	Index,
	ItemId,
	NameSite,
	SymbolId,
	DefinitionLink,
	DefinitionTarget,
	SymbolReference,
}
import modules.sequence { sort_unique, deduplicate, partition_point }
import modules.vfs { FileId }

@[noinit]
pub struct TypeContext {
	slot    int
	nearest ?int
pub:
	index &Index
}

pub fn TypeContext.from(index &Index, owner ItemId) ?TypeContext {
	first := index.slot(owner)?
	mut slot := first
	mut nearest := ?int(none)
	for slot >= 0 {
		item := index.surface.items[slot]
		parameters := item.parameters?
		if nearest == none && parameters.names.len > 0 { nearest = slot }
		slot = item.parent
	}
	return TypeContext{first, nearest, index}
}

fn (c TypeContext) parameter_names(prefix string, mut keys []string) {
	mut slot := c.nearest or { return }
	for slot >= 0 {
		item := c.index.surface.items[slot]
		slot = item.parent
		params := item.parameters or { break }
		for name in params.names {
			if name.starts_with(prefix) { keys << name }
		}
	}
}

fn (c TypeContext) item() &hir.Item {
	return &c.index.surface.items[c.slot]
}

fn (c TypeContext) parameter(name string) ?SymbolId {
	mut slot := c.nearest?
	for slot >= 0 {
		item := c.index.surface.items[slot]
		parameters := item.parameters?
		ordinal := parameters.names.index(name)
		if ordinal < 0 {
			slot = item.parent
			continue
		}
		return c.index.parameter(c.index.id(slot), ordinal)
	}
	return none
}

fn (c TypeContext) receiver_parameter(name string) bool {
	method := c.item().method or { return false }
	receiver := method.receiver
	if receiver.name == name && name.len == 1 { return true }
	return receiver.arguments.terms.any(it.qualifier == '' && it.name == name)
}

fn (c TypeContext) receiver_symbol(name string, file FileScope) ?SymbolId {
	if name.len != 1 || !name[0].is_capital() { return none }
	receiver := c.item().method?.receiver
	terms := receiver.arguments.terms
	for i in 0 .. receiver.arguments.arity {
		term := terms[i]
		if term.name != name || term.qualifier != '' { continue }
		typ := file.type_name(c, receiver.TypeName)
		if typ !is Definition { return none }
		id := typ.id.owner
		return file.world.scope(id.file)?.index.parameter(id, i)
	}
	return none
}

fn (context TypeContext) target(world &World,
	site hir.HeaderSite) ?DefinitionTarget {
	binding := context.binding(world, site)?
	if binding is SymbolId { return world.definition(binding) }
	return none
}

fn (context TypeContext) binding(world &World,
	site hir.HeaderSite) ?ReferenceTarget {
	file := world.scope(context.index.file)?
	spelling := site.id
	item := context.item()
	if item.kind == .import_declaration {
		edge := item.imported?
		target := file.module_for(edge)
		if target !is ModuleName { return none }
		name := Identifier.unescape(spelling)
		found := target.member(world, name)
		if found is Definition && found.importable() { return found.id }
		if !edge.complete { return none }
		if found is Definition { return InvalidImport(edge.alias) }
		if found == missing_name { return MissingExport{edge.path} }
		return none
	}
	hint := hir.TypeName.named(spelling)?
	name := hint.name
	if !site.attribute && hint.qualifier == '' {
		if symbol := context.parameter(name) { return symbol }
		if symbol := context.receiver_symbol(name, file) { return symbol }
		if hir.TypeClass.builtin(name) != none { return none }
	}
	found := file.type_name(context, hint)
	if site.attribute {
		if found !is Definition { return none }
		if !found.modifiers.has(.attribute) { return none }
		return found.id
	}
	if found is Definition {
		if found.is_type() { return found.id }
		return none
	}
	if found != missing_name { return none }
	if hint.qualifier != '' { return MissingExport{hint.qualifier} }
	if context.receiver_parameter(name) { return none }
	return MissingName.type_name
}

@[noinit]
pub struct BindingSites {
	values []NameSite[SymbolReference]
}

pub fn (s BindingSites) len() int {
	return s.values.len
}

pub fn (s BindingSites) at(index int) hir.NameSite[hir.SymbolReference] {
	return s.values[index]
}

pub fn (s BindingSites) symbol_at(offset int) ?NameSite[SymbolId] {
	site := NameSite.at(s.values, offset)?
	return NameSite[SymbolId]{site.id.symbol, site.selection}
}

pub fn (s BindingSites) within(range Span) BindingSites {
	if range.start >= range.end { return BindingSites{} }
	start := NameSite.first_at(s.values, range.start)
	before := fn (site NameSite[SymbolReference], end int) bool {
		return site.selection.start < end
	}
	end := partition_point(s.values, range.end, before)
	return BindingSites{s.values[start..end]}
}

fn (names BindingSites) collect(id SymbolId, file FileId,
	mut items []Occurrence) {
	for site in names.values {
		if site.id.symbol != id { continue }
		items << Occurrence{file, site.selection, site.id.kind}
	}
}

struct TypedLocal {
	kind hir.LocalKind
	typ  ValueType
}

@[noinit]
pub struct RangeBindings {
	declarations &DeclarationKey
	inferred     []NameSite[TypedLocal]
pub:
	names BindingSites
}

pub fn (b &RangeBindings) cache_cost() uint {
	width := sizeof(NameSite[SymbolReference])
	names := uint(b.names.values.cap) * width
	types := uint(b.inferred.cap) * sizeof(NameSite[TypedLocal])
	return names + types
}

pub fn (b &RangeBindings) valid(world &World) bool {
	key := world.facts.declarations
	return voidptr(b.declarations) == voidptr(key)
}

@[noinit]
pub struct BindingFacts {
	RangeBindings
pub:
	dependent []MemberSite
	semantics &Region @[required]
}

pub fn (b BindingFacts) occurrences(symbol SymbolId,
	mut uses []Occurrence) bool {
	file := b.semantics.index.file
	b.names.collect(symbol, file, mut uses)
	mut ambiguous := false
	for site in b.dependent {
		if symbol !in site.targets { continue }
		if site.targets.len > 1 { ambiguous = true }
		kind := site.body.reference(site.id).occurrence(site.body)
		uses << Occurrence{file, site.selection, kind}
	}
	return ambiguous
}

pub fn (b &BindingFacts) external() ReferenceIndex {
	file := b.semantics.index.file
	mut uses := []BoundUse{}
	for site in b.names.values {
		id := site.id.symbol
		if id.kind != .declaration || id.owner.file == file { continue }
		use := Occurrence{file, site.selection, site.id.kind}
		uses << BoundUse{id, use}
	}
	for site in b.dependent { site.external(mut uses) }
	sort_unique(mut uses)
	return ReferenceIndex(uses)
}

pub fn (b BindingFacts) cache_cost() uint {
	members := uint(b.dependent.cap) * sizeof(MemberSite)
	return b.RangeBindings.cache_cost() + members
}

pub fn (b BindingFacts) in_world(world &World) ?SourceBindings {
	if !b.valid(world) { return none }
	world.index_scope(b.semantics.index)?
	return SourceBindings{b, world}
}

@[noinit]
pub struct SourceBindings {
	BindingFacts
	world &World
}

pub fn (b &SourceBindings) definition_at(offset int) ?DefinitionLink {
	site := b.names.symbol_at(offset)?
	target := b.target(site.id)?
	return DefinitionLink{site.selection, target}
}

fn (b &SourceBindings) target(symbol SymbolId) ?DefinitionTarget {
	if symbol.kind != .local { return b.world.definition(symbol) }
	local := b.semantics.local(symbol)?
	selection := local.source.local_sites.selection(local.id)?
	return DefinitionTarget{selection, symbol, selection}
}

pub fn (b &SourceBindings) local_type(target DefinitionTarget) ?DefinitionTarget {
	if b.world.control.checkpoint(0) { return none }
	symbol := target.symbol
	source := b.semantics
	local := source.local(symbol)?
	kind := local.source.local(local.id).kind
	if kind in [.type_name, .type_parameter] { return target }
	site := NameSite.at(b.inferred, target.selection.start)?
	return b.world.definition(site.id.typ.head.symbol()?)
}

pub fn (b SourceBindings) local_label(local hir.LocalMatch) ?string {
	if local.site.has_explicit_type() { return none }
	site := NameSite.at(b.inferred, local.link.target.selection.start)?
	mut labels := b.world.type_labels(b.semantics.index.file)?
	return labels.format(site.id.typ)
}

pub fn (w &World) bind_source(source &Region) !SourceBindings {
	mut buffer := BindingBuffer{}
	return buffer.bind(w, source)
}

pub struct BindingBuffer {
mut:
	receivers ReceiverSlots
}

pub fn (mut buffer BindingBuffer) bind(world &World,
	source &Region) !SourceBindings {
	facts := buffer.candidates(world, source, '')!
	return SourceBindings{facts, world}
}

pub fn (mut scratch BindingBuffer) candidates(world &World,
	source &Region, name string) !BindingFacts {
	control := world.control
	file := world.index_scope(source.index) or {
		return error('body source belongs to a different world snapshot')
	}
	start, end := source.slots()
	mut count := end - start
	if name == '' {
		for body in source.bodies {
			count += body.locals.len + body.references.len
		}
	}
	mut binder := SourceBinder{
		buffer:    &scratch
		FileScope: file
		source:    source
		name:      name
		sites:     []NameSite[SymbolReference]{cap: count}
	}
	mut first, mut limit := 0, 0
	for slot in start .. end {
		control.poll(0)!
		range := source.index.surface.origins[slot].range
		if name == '' && range.start >= limit {
			NameSite.order(mut binder.sites[first..])
			first = binder.sites.len
			limit = range.end
		}
		binder.collect(slot)
		binder.declare(slot)
	}
	control.poll(0)!
	if name == '' {
		NameSite.order(mut binder.sites[first..])
		deduplicate(mut binder.sites)
		NameSite.order(mut binder.inferred)
		NameSite.order(mut binder.dependent)
	}
	names := BindingSites{binder.sites}
	key := world.facts.declarations
	facts := RangeBindings{key, binder.inferred, names}
	return BindingFacts{facts, binder.dependent, source}
}

fn (mut buffer BindingBuffer) binder(file FileScope, body &Body,
	context ?TypeContext, args ?&Substitution) BodyBinder {
	count := body.inputs.len
	if count > buffer.receivers.len {
		buffer.receivers = ReceiverSlots{ len: count }
	} else {
		for i in 0 .. count { buffer.receivers[i].value = none }
	}
	scope := ReceiverScope{file, args}
	binder := BodyBinder{scope, body, context, buffer.receivers, []}
	return binder.scoped()
}

struct SourceBinder {
	FileScope
	buffer &BindingBuffer
	name   string
	source &Region
mut:
	inferred  []NameSite[TypedLocal]
	dependent []MemberSite
	body      int
	fragment  int
	sites     []NameSite[SymbolReference]
}

fn (mut b SourceBinder) collect(slot int) {
	owner := b.index.id(slot)
	bodies := b.source.bodies
	has_body := b.body < bodies.len && bodies[b.body].owner == owner
	fragments := b.source.fragments
	types := b.fragment < fragments.len && fragments[b.fragment].owner == owner
	item := &b.index.surface.items[slot]
	if !has_body && !types && item.parameters == none { return }
	context := TypeContext.from(b.index, owner)
	if has_body {
		active := bodies[b.body]
		b.body++
		b.collect_body(active, context, item)
	}
	if types {
		refs := fragments[b.fragment].references
		b.fragment++
		if context != none { b.type_sites(refs, context) }
	}
	if context == none || b.name != '' { return }
	params := item.parameters or { return }
	for ordinal in 0 .. params.names.len {
		symbol := b.index.parameter(owner, ordinal) or { continue }
		target := b.world.definition(symbol) or { continue }
		b.sites << target.binding(target.selection, b.index.file)
	}
}

fn (mut out SourceBinder) collect_body(b &Body, context ?TypeContext,
	item &hir.Item) {
	name := out.name
	if name != '' && !b.references.any(it.identifier() == name) { return }
	file := out.FileScope
	template := b.specializes(item)
	binder := if b.effects == none {
		out.buffer.binder(file, b, context)
	} else {
		input := file.body_query(b.owner)
		facts := input.analyze(b, context, template)
		facts.binder(file, context)
	}
	binder.references(template, mut out)
	if name == '' { binder.locals(mut out) }
}

fn (mut b SourceBinder) reference(at ReferenceCursor,
	target ?ReferenceTarget, deferred bool) {
	body := at.body
	range := body.reference_range(at.id) or { return }
	use := body.reference(at.id)
	if target != none && target is SymbolId {
		access := use.occurrence(body)
		ref := target.occurrence(body, access) or { return }
		b.sites << NameSite[SymbolReference]{ref, range}
		return
	}
	if target != none && target is MemberSet {
		b.dependent << MemberSite{at, range, target}
	} else if deferred {
		b.dependent << MemberSite{at, range, []}
	}
}

fn (mut b SourceBinder) declare(slot int) {
	index := b.index
	item := index.surface.items[slot]
	if item.kind != .embedded_type {
		DeclarationKind.from(item.kind) or { return }
	}
	for ordinal, name in item.names {
		if name == '_' || !name.ends_with(b.name) { continue }
		symbol := index.declaration(index.id(slot), ordinal) or { continue }
		target := index.definition(symbol) or { continue }
		b.sites << target.binding(target.selection, index.file)
	}
}

fn (mut b SourceBinder) type_sites(references hir.HeaderRefs,
	context TypeContext) {
	for site in references.sites {
		if !site.id.ends_with(b.name) { continue }
		target := context.target(b.world, site) or { continue }
		b.sites << target.binding(site.selection, b.index.file)
	}
}
