module server

import modules.analysis { Declaration, DefinitionSite, Project }
import modules.hir { Occurrences, DefinitionLink }
import modules.project { BuildConfig, Builds, Reachability }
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

fn (q ProjectPosition) references(set ReferenceSet) ![]Location {
	found := q.occurrences(none)!
	return set.locations(found, q.documents)
}

fn (q ProjectPosition) occurrences(file ?FileId) !Occurrences {
	site := q.site(.symbol) or { return hir.no_occurrences }
	target := q.target(site) or { return q.project.usages(site, file) }
	mut items := []hir.Occurrence{}
	builds := target.builds(SearchScope.uses)!
	for i in 0 .. builds.len() {
		snapshot := builds.project(i)!
		found := snapshot.usages(site, file)
		q.documents.files.poll(0)!
		if builds.len() == 1 { return found }
		items << found.items
	}
	return Occurrences.sorted(mut items)
}

enum SearchScope {
	uses
	hierarchy
}

struct WorkspaceBuilds {
	WorkspaceRead
	base   &Project
	symbol hir.SymbolId
	inputs []project.ModuleInputs
	local  []&Project
}

fn (b &WorkspaceBuilds) len() int {
	return b.inputs.len + b.local.len
}

fn (b WorkspaceBuilds) project(slot int) !&Project {
	mut documents := b.documents
	documents.files.poll(0)!
	if slot >= b.inputs.len { return b.local[slot - b.inputs.len] }
	snapshot := documents.projects.workspace(b.inputs[slot], b.base)!
	snapshot.declared(b.symbol) or { return error('stale declaration') }
	return snapshot
}

fn (b WorkspaceBuilds) collect[T](mut visitor T) ! {
	for slot in 0 .. b.len() { visitor.collect(b.project(slot)!)! }
	b.documents.files.poll(0)!
}

struct TestQuery {
	owner  FileId
	name   string
	config ?BuildConfig
}

struct TestMatches {
	TestQuery
mut:
	version WorkspaceVersion
	inputs  map[FileId]project.ModuleInputs
}

fn (mut m TestMatches) include(uri string, read &WorkspaceRead) ! {
	if !read.contains_name(uri, m.name)! { return }
	mut d := read.documents
	id := d.file(uri)!
	membership := read.membership(uri, m.config)!
	owner := membership.owners[m.owner] or { return }
	m.inputs[id] = membership.groups[owner.context]
}

struct MemberTargets {
	site MemberSite
mut:
	items []Declaration
}

fn (mut t MemberTargets) collect(p &Project) ! {
	for symbol in p.members(t.site).symbols {
		if t.items.any(it.symbol == symbol) { continue }
		t.items << p.declared(symbol) or { continue }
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
	mut targets := MemberTargets{ site: member }
	builds := t.builds(SearchScope.uses)!
	builds.collect(mut targets)!
	return targets.items
}

fn (t WorkspaceDeclaration) builds(search SearchScope) !WorkspaceBuilds {
	mut documents := t.at.documents
	base := t.at.project
	full := search == .hierarchy
	local := !full && t.local_search(base)
	mut read := WorkspaceRead{ documents: documents }
	mut sets := Builds{}
	if local {
		read = WorkspaceRead.local(mut documents)
	} else {
		read = WorkspaceRead.open(mut documents, .consumers)!
		reach := if full { none } else { Reachability.consumers }
		sets = read.graph.builds(t.source.view.uri, reach)!
	}
	inputs := read.load(sets)!
	mut projects := t.tests(read)!
	view := documents.project_view(t.at.file)!
	if sets.len == 0 || read.graph.membership(view.uri).slots.len == 0 {
		projects << base
	}
	return WorkspaceBuilds{read, base, t.symbol, inputs, projects}
}

fn (t WorkspaceDeclaration) tests(r WorkspaceRead) ![]&Project {
	mut d := r.documents
	uri := t.source.view.uri
	if d.folders.paths.len > 0 && !r.graph.owns(uri) { return [] }
	modules := d.projects.modules()
	query := TestQuery{t.symbol.owner.file, t.name(), modules.config}
	current := d.tests.version == WorkspaceVersion.of(d)
	if !current || query != d.tests.TestQuery {
		mut matches := TestMatches{ TestQuery: query }
		tests := modules.tests(uri, d.store.open_uris())!
		for test in tests { matches.include(test, &r)! }
		matches.version = WorkspaceVersion.of(d)
		d.tests = matches
	}
	mut projects := []&Project{cap: d.tests.inputs.len}
	for id, inputs in d.tests.inputs {
		if id == t.at.file { continue }
		d.synchronized(id)!
		projects << d.files.snapshot(inputs, t.at.project)!
	}
	return projects
}
