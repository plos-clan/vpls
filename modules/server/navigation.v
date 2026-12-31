module server

import modules.hir {
	DefinitionLink,
	DefinitionTarget,
	SymbolId,
	Occurrences,
	Span,
}
import modules.analysis {
	CallDirection,
	CallHierarchy,
	Declaration,
	Project,
	Source,
}
import modules.lsp { DocumentHighlight, HierarchyFormat, PositionParams }
import modules.rpc { ArrayOutput, Fault, Payload }
import modules.text { Range }
import modules.resolve { HierarchyDirection }
import modules.sequence { sort_unique }
import modules.vfs { FileId, View }

const goto_declaration = 'textDocument/declaration'
const goto_type = 'textDocument/typeDefinition'
const goto_impl = 'textDocument/implementation'

enum Lookup {
	symbol
	typ
	implementation
}

const prepare_calls_method = 'textDocument/prepareCallHierarchy'
const incoming_calls_method = 'callHierarchy/incomingCalls'
const outgoing_calls_method = 'callHierarchy/outgoingCalls'
const supertypes_method = 'typeHierarchy/supertypes'

struct DocumentPosition {
	Source
	offset    int
	documents &Documents @[required]
}

fn (p DocumentPosition) local_binding() ?analysis.Resolved {
	projects := analysis.LocalProjects(p.documents)
	return p.Source.local(p.offset, projects, p.documents.files.Control)
}

fn (p DocumentPosition) resolve() !ProjectPosition {
	mut documents := p.documents
	project := documents.project(p.view)!
	return ProjectPosition{documents, project, p.view.id, p.offset}
}

fn (p DocumentPosition) occurrences(file ?FileId) !Occurrences {
	if local := p.local_binding() {
		control := p.documents.files.Control
		return local.site.occurrences(control)!.Occurrences
	}
	at := p.resolve()!
	if file != none && !p.index().surface.has_templates {
		site := at.site(.symbol) or { return hir.no_occurrences }
		return at.project.usages(site, file)
	}
	return at.occurrences(file)
}

fn (p DocumentPosition) origin[T](span Span) !Range {
	$if T is lsp.LocationLink {
		return p.Source.range(span, p.documents.encoding)
	}
	return Range{}
}

fn (d &Documents) declaration(id SymbolId) !Declaration {
	view := d.project_view(id.owner.file)!
	mut files := d.files
	source := files.source(view)!
	return source.declaration(id) or { return stale_target }
}

fn (d &Documents) locate[T](hit DefinitionTarget, origin Range) !T {
	view := d.project_view(hit.symbol.owner.file)!
	enc := d.encoding
	text := view.text
	name := hit.selection
	selection := text.range(name.start, name.end, enc)!
	$if T is lsp.LocationLink {
		span := hit.range
		mut full := selection
		if span != name { full = text.range(span.start, span.end, enc)! }
		return T{origin, view.uri, full, selection}
	} $else {
		return T{view.uri, selection}
	}
}

fn (p DocumentPosition) single[T](link DefinitionLink) !Payload {
	origin := p.origin[T](link.source)!
	hit := p.documents.locate[T](link.target, origin)!
	return Payload.from([hit]!)
}

fn DocumentPosition.navigate(mut s Session, call Call) !Payload {
	point := s.position(call.arguments[PositionParams]()!)!
	links := s.navigation
	query, support := match call.method {
		goto_declaration { Lookup.symbol, links.declaration }
		goto_type { Lookup.typ, links.type_definition }
		goto_impl { Lookup.implementation, links.implementation }
		else { Lookup.symbol, links.definition }
	}
	if support.link_support {
		return point.find[lsp.LocationLink](query)
	}
	return point.find[lsp.Location](query)
}

fn (point DocumentPosition) find[T](kind Lookup) !Payload {
	if kind == .implementation {
		at := point.resolve()!
		hits := at.implementations[T]()!
		return Payload.from(hits)
	}
	local := if kind == .symbol { point.local_binding() } else { none }
	if local != none { return point.single[T](local.link) }
	at := point.resolve()!
	site := at.site(kind) or { return Payload{} }
	if site is DefinitionLink { return point.single[T](site) }
	target := at.target(site) or { return Payload{} }
	decls := target.declarations()!
	if decls.len == 0 { return Payload{} }
	origin := point.origin[T](target.range)!
	d := point.documents
	mut hits := decls.map(d.locate[T](it.DefinitionTarget, origin)!)
	sort_unique(mut hits)
	return Payload.from(hits)
}

fn DocumentPosition.prepare(mut s Session, request Call) !Payload {
	point := s.position(request.arguments[PositionParams]()!)!
	d := point.documents
	at := point.resolve()!
	project, file := at.project, at.file
	format := HierarchyFormat{d.encoding, point.view.uri, request.Control}
	if request.method != prepare_calls_method {
		typ := project.hierarchy_type(file, at.offset) or { return Payload{} }
		return Payload.from([format.item(typ.Declaration)!])
	}
	site := at.site(.symbol) or { return Payload{} }
	target := at.target(site) or { return Payload{} }
	mut items := []lsp.HierarchyItem{}
	for decl in target.declarations()! {
		if !decl.item.is_function() { continue }
		local := project.source(decl.symbol.owner.file) != none
		uri := if local { format.anchor } else { decl.source.view.uri }
		context := HierarchyFormat{ ...format, anchor: uri }
		items << context.item(decl)!
	}
	if items.len == 0 { return Payload{} }
	return Payload.from(items)
}

fn DocumentPosition.hover(mut s Session, call Call) !Payload {
	p := s.position(call.arguments[PositionParams]()!)!
	mut documents := p.documents
	hover := if local := p.local_binding() {
		local.hover(local.inferred_type(documents))
	} else {
		project := documents.project(p.view)!
		project.hover(p.view.id, p.offset) or { return Payload{} }
	}
	range := p.Source.range(hover.range, documents.encoding)!
	format := s.hover_format
	contents := format.describe(hover.Description, hover.module_path)
	return Payload.from(lsp.Hover{contents, range})
}

fn DocumentPosition.signature(mut s Session, call Call) !Payload {
	point := s.position(call.arguments[PositionParams]()!)!
	source := point.Source
	site := source.call(point.offset, call.Control) or { return Payload{} }
	query := point.resolve()!
	signature := site.signature(query.project) or { return Payload{} }
	return Payload.from(s.signature_options.report(signature))
}

fn DocumentPosition.highlights(mut s Session, call Call) !Payload {
	point := s.position(call.arguments[PositionParams]()!)!
	found := point.occurrences(point.view.id)!
	items := found.items
	mut highlights := []DocumentHighlight{cap: items.len}
	mut cursor := point.view.text.cursor(point.documents.encoding)
	for item in items {
		span := item.range
		range := cursor.range_at(span.start, span.end)!
		highlights << DocumentHighlight.from(range, item.kind)
	}
	return Payload.from(highlights)
}

struct RelatedTypes {
	HierarchyQuery
	direction HierarchyDirection
mut:
	seen  map[FileId]map[int]bool
	items ArrayOutput
}

fn (mut r RelatedTypes) collect(project &Project) ! {
	root := project.type_declaration(r.target.symbol.owner) or { return }
	for owner in root.related(r.direction)! {
		r.control.poll(0)!
		if owner.ordinal in r.seen[owner.file] { continue }
		r.seen[owner.file][owner.ordinal] = true
		target := project.declared(owner.symbol()) or { continue }
		r.items.write(r.item(target)!)
	}
}

struct HierarchyQuery {
	HierarchyFormat
	target WorkspaceDeclaration
}

fn HierarchyQuery.request(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.HierarchyParams]()!
	node := params.validated() or {
		return Fault{.invalid_params, err.msg()}
	}
	mut d := &session.documents
	view := d.view(node.uri)!
	uri := node.data or { view.uri }
	anchor := if uri == view.uri { view } else { d.view(uri)! }
	mut project := d.project(anchor)!
	if project.source(view.id) == none { project = d.project(view)! }
	start := node.selection.start
	offset := view.text.offset(start, d.encoding) or { return Payload{} }
	at := ProjectPosition{d, project, view.id, offset}
	format := HierarchyFormat{d.encoding, anchor.uri, request.Control}
	query := HierarchyQuery.from(at, node, format) or { return Payload{} }
	return match request.method {
		incoming_calls_method { query.related_calls(.incoming) }
		outgoing_calls_method { query.related_calls(.outgoing) }
		supertypes_method { query.related_types(.supertypes) }
		else { query.related_types(.subtypes) }
	}
}

fn HierarchyQuery.from(at ProjectPosition, node lsp.HierarchyItem,
	format HierarchyFormat) ?HierarchyQuery {
	source := at.project.source(at.file)?
	decl := source.declaration_at(at.offset)?
	current := format.item(decl) or { return none }
	if current.HierarchySymbol != node.HierarchySymbol { return none }
	if current.range != node.range { return none }
	if current.selection != node.selection { return none }
	target := WorkspaceDeclaration{decl, at, decl.selection, none}
	return HierarchyQuery{format, target}
}

fn (q HierarchyQuery) related_calls(direction CallDirection) !Payload {
	root := q.target.Declaration
	if !root.item.is_function() { return Payload{} }
	mut calls := CallHierarchy{ root: root, direction: direction }
	if direction == .incoming {
		q.target.collect(.uses, mut calls)!
	} else if root.item.is_template() {
		q.target.collect(.dispatch, mut calls)!
	} else {
		calls.collect(q.target.at.project)!
	}
	groups := calls.finish()
	return match direction {
		.incoming { q.calls[lsp.IncomingCall](groups) }
		.outgoing { q.calls[lsp.OutgoingCall](groups) }
	}
}

fn (q HierarchyQuery) related_types(via HierarchyDirection) !Payload {
	mut result := RelatedTypes{ HierarchyQuery: q, direction: via }
	q.target.collect(.hierarchy, mut result)!
	return result.items.finish()
}
