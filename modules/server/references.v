module server

import modules.analysis { Declaration, DefinitionSite, Project }
import modules.hir { DefinitionLink, Occurrences }
import modules.project { Reachability }
import modules.resolve { MemberSite }
import modules.sequence { sort_unique }
import modules.vfs { FileId }
import modules.lsp { Location }
import modules.rpc { Payload }

enum ReferenceSet {
	all
	uses
}

fn ReferenceSet.request(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.ReferenceParams]()!
	point := session.position(params.PositionParams)!
	found := point.occurrences(none)!
	include := params.context.include_declaration
	set := if include { ReferenceSet.all } else { .uses }
	return Payload.from(set.locations(found, session.documents)!)
}

fn (set ReferenceSet) locations(all Occurrences,
	documents &Documents) ![]Location {
	mut locations := []Location{cap: all.items.len}
	for group in all.by_file() {
		view := documents.project_view(group[0].file)!
		mut cursor := view.text.cursor(documents.encoding)
		for use in group {
			if set == .uses && use.kind == .declaration { continue }
			range := cursor.range(use.range.start, use.range.end)!
			locations << Location{view.uri, range}
		}
	}
	sort_unique(mut locations)
	return locations
}

struct ProjectPosition {
	documents &Documents @[required]
	project   &Project
	file      FileId
	offset    int
}

fn (q ProjectPosition) site(lookup Lookup) ?DefinitionSite {
	if lookup == .typ {
		link := q.project.type_definition(q.file, q.offset)?
		return link
	}
	return q.project.definition_site(q.file, q.offset)
}

fn (q ProjectPosition) target(site DefinitionSite) ?WorkspaceDeclaration {
	if site is DefinitionLink {
		decl := q.project.declared(site.target.symbol)?
		return WorkspaceDeclaration{decl, q, site.source, none}
	}
	member := site as MemberSite
	owner := q.project.declared(member.body.owner.symbol())?
	return WorkspaceDeclaration{owner, q, member.selection, member}
}

fn (q ProjectPosition) contexts(read WorkspaceRead, uri string,
	via ?Reachability) ![]&Project {
	sets := read.graph.builds(uri, via)!
	if sets.len == 0 { return [q.project] }
	inputs := read.load(sets)!
	mut d := q.documents
	return d.projects.contexts(inputs, q.project)
}

fn (q ProjectPosition) references(set ReferenceSet) ![]Location {
	found := q.occurrences(none)!
	return set.locations(found, q.documents)
}

fn (q ProjectPosition) occurrences(file ?FileId) !Occurrences {
	site := q.site(.symbol) or { return hir.no_occurrences }
	target := q.target(site) or { return q.project.usages(site, file) }
	if target.member == none {
		search := target.search(.uses)!
		return search.occurrences(file)
	}
	mut uses := []hir.Occurrence{}
	for decl in target.declarations()! {
		at := q.focus(decl)!
		item := WorkspaceDeclaration{decl, at, target.range, none}
		uses << item.search(.uses)!.occurrences(file)!.items
	}
	return Occurrences.sorted(mut uses)
}

fn (q ProjectPosition) focus(decl Declaration) !ProjectPosition {
	file := decl.symbol.owner.file
	if q.project.source(file) != none { return q }
	mut d := q.documents
	view := d.project_view(file)!
	model := d.project(view)!
	return ProjectPosition{d, model, file, decl.selection.start}
}

fn (p ProjectPosition) implementations[T]() ![]T {
	mut d := p.documents
	source := p.project.source(p.file) or { return stale_target }
	uri := source.view.uri
	graph := d.graph or { &empty_workspace }
	mut projects := [p.project]
	if graph.membership(uri).slots.len > 1 {
		read := WorkspaceRead.open(mut d, .consumers)!
		projects = p.contexts(read, uri, none)!
	}
	point := DocumentPosition{source, p.offset, d}
	mut hits := []T{}
	for model in projects {
		at := ProjectPosition{ ...p, project: model }
		at.collect_providers(point, mut hits)!
	}
	sort_unique(mut hits)
	return hits
}

fn (p ProjectPosition) collect_providers[T](point DocumentPosition,
	mut hits []T) ! {
	query := p.project.implementation_at(p.file, p.offset) or { return }
	decl := query.Declaration
	target := WorkspaceDeclaration{decl, p, query.origin_range, none}
	origin := point.origin[T](target.range)!
	search := target.search(.hierarchy)!
	d := p.documents
	for id in search.providers(query)! {
		found := d.declaration(id.symbol())!
		hits << d.locate[T](found.DefinitionTarget, origin)!
	}
}

struct WorkspaceDeclaration {
	Declaration
	at     ProjectPosition
	range  hir.Span
	member ?MemberSite
}

fn (t WorkspaceDeclaration) declarations() ![]Declaration {
	member := t.member or { return [t.Declaration] }
	ids := if member.targets.len > 0 {
		member.targets
	} else {
		calls := t.search(.dispatch)!.bindings()!
		calls.members[t.range.start] or { return [] }
	}
	d := t.at.documents
	return ids.map(d.declaration(it)!)
}

fn (t WorkspaceDeclaration) search(scope SearchScope) !DeclarationSearch {
	mut d := t.at.documents
	local := scope == .uses && t.item.module_local()
	read := if local {
		WorkspaceRead.local(mut d)
	} else {
		WorkspaceRead.open(mut d, .consumers)!
	}
	d.search.refresh(d)
	graph := read.graph
	view := t.source.view
	in_graph := !local && graph.membership(view.uri).slots.len > 0
	same := t.at.file == view.id
	if !in_graph && !same {
		entry := d.search.cache.insert(FileSearch{ id: view.id }, .pinned)
		return DeclarationSearch{t, read, entry, local, none}
	}
	cache := d.search.file(view.id)
	mut extra := ?&Project(none)
	if !same && graph.membership(d.store.uri(t.at.file)!).slots.len == 0 {
		extra = t.at.project
	}
	return DeclarationSearch{t, read, cache, local, extra}
}

fn (t WorkspaceDeclaration) collect[T](scope SearchScope, mut result T) ! {
	q := t.search(scope)!
	projects, tests := q.builds(scope)!
	mut entry := q.cache
	entry.changed()
	for p in projects { result.collect(p)! }
	for test in tests { result.collect(test.snapshot(q.at)!)! }
	if extra := q.extra { result.collect(extra)! }
	q.at.documents.files.poll(0)!
}
