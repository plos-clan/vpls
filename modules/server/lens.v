module server

import modules.analysis { Outline, OutlineMode, Project, Symbol }
import modules.hir { DeclarationRole, ItemId }
import modules.lsp {
	CodeLens,
	DeferredLens,
	FileAnchor,
	LensData,
	LensKind,
	LensLocations,
	LensOptions,
	Location,
	RunnableAnchor,
}
import modules.rpc { ArrayOutput, Fault, Payload }
import modules.text { Range }
import modules.vfs { View }

struct FileLenses {
	View
	LensOptions
	entry ?DeclarationRole
}

fn FileLenses.from(session &Session, view View,
	has_entries bool) FileLenses {
	options := session.lenses
	local := FileLenses{view, options, none}
	if !has_entries { return local }
	if !options.runnables() && !options.references_to(.function) {
		return local
	}
	source := session.documents.workspace_source
	run := source.run_file(view.uri) or { return local }
	return FileLenses{view, options, DeclarationRole.entry(run.mode)}
}

fn (f &FileLenses) offers(row Symbol, kind LensKind) bool {
	if row.name == '_' || f.locations == '' { return false }
	if kind == .implementation {
		return f.display.implementations && row.role == .contract
	}
	if kind == .contract {
		return f.display.implementations && row.role == .provider
	}
	test := row.role == .test && f.entry == ?DeclarationRole(.test)
	return !test && f.references_to(row.kind)
}

fn FileLenses.targets(p ProjectPosition, kind LensKind,
	origin Location) !LensLocations {
	uri, start := origin.uri, origin.range.start
	if kind == .implementation {
		hits := p.implementations[Location]()!
		return LensLocations{uri, start, hits, none}
	}
	if kind == .reference {
		return LensLocations{uri, start, p.references(.uses)!, none}
	}
	site := p.site(.symbol) or { return LensLocations{} }
	target := p.target(site) or { return LensLocations{} }
	search := target.search(.dispatch)!
	indexes := search.bindings()!
	contracts := indexes.contracts[target.symbol.owner.ordinal] or {
		return LensLocations{}
	}
	if contracts.len == 1 {
		decl := p.documents.declaration(contracts[0].symbol())!
		one := NamedSite.resolve(p.documents, decl)!
		return LensLocations{uri, start, [one.location], [one.name]}
	}
	named := NamedSite.list(contracts, &search)!
	sites := named.map(it.location)
	return LensLocations{uri, start, sites, named.map(it.name)}
}

fn FileLenses.list(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.LensParams[lsp.InputRange]]()!
	if session.lenses.provider() == none {
		return Payload.from([]DeferredLens[Range]{})
	}
	mut d := &session.documents
	view := d.view(params.text_document.uri)!
	if params.ranges != none && params.ranges.len == 0 {
		return Payload.from([]DeferredLens[Range]{})
	}
	all := session.lenses.locations != ''
	mode := if all { OutlineMode.full } else { .entries }
	outline := d.files.symbols(view, mode)!
	file := FileLenses.from(session, view, outline.entries.len > 0)
	mut list := LensList{ FileLenses: file, documents: d }
	if areas := params.ranges {
		invalid := Fault{.invalid_params, 'invalid code lens range'}
		list.ranges = areas.map(it.range() or { return invalid })
	}
	report := list.encode(outline)!
	session.refresh.observe(lens_refresh, .document)
	return report
}

fn FileLenses.resolve(mut session Session, request Call) !Payload {
	lens := request.arguments[DeferredLens[lsp.InputRange]]()!
	invalid := Fault{.invalid_params, 'invalid code lens'}
	range := lens.range.range() or { return invalid }
	data := lens.data or { return request.params or { return invalid } }
	mut d := &session.documents
	view := d.snapshot(data.source)!
	offset := view.text.offset(range.start, d.encoding) or { return invalid }
	outline := d.files.symbols(view, .full)!
	row := outline.at(offset) or { return invalid }
	file := FileLenses.from(session, view, row.role == .test)
	if !file.offers(row, data.kind) { return invalid }
	name := row.selection
	actual := view.text.range(name.start, name.end, d.encoding)!
	if actual != range { return invalid }
	document := d.target(view, .editor)!
	point := ProjectPosition{d, d.project(view)!, view.id, offset}
	origin := Location{document.uri, range}
	targets := FileLenses.targets(point, data.kind, origin)!
	resolved := targets.lens(range, data.kind, file.LensOptions) or {
		return Payload.from(DeferredLens[Range]{ range: range })
	}
	return Payload.from(resolved)
}

fn FileLenses.execute(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.ExecuteRunnableParams]()!
	allowed := session.lenses.runnables()
	if !allowed || params.command != lsp.resolve_runnable {
		return Fault{.invalid_params, 'unknown command'}
	}
	mut d := &session.documents
	anchor := params.arguments[0]
	stale := Fault{.content_modified, 'runnable document has changed'}
	id := d.store.id(anchor.uri) or { return stale }
	view := d.snapshot(FileAnchor{id, anchor.revision})!
	document := d.target(view, .disk)!
	run := d.workspace_source.run_file(view.uri) or {
		return Fault{.request_failed, err.msg()}
	}
	outline := d.files.symbols(view, .entries)!
	invalid := Fault{.invalid_params, 'invalid runnable target'}
	row := outline.at(anchor.offset) or { return invalid }
	if row.role != DeclarationRole.entry(run.mode) { return invalid }
	invocation := run.invocation(row.name)
	return Payload.from(lsp.RunPlan{invocation, document})
}

type SuffixCounts = map[string]int

fn (mut counts SuffixCounts) include(path string) {
	counts[path]++
	for i, c in path {
		if c == `.` { counts[path.substr_unsafe(i + 1, path.len)]++ }
	}
}

struct NamedSite {
	location Location
mut:
	name string
}

fn NamedSite.resolve(d &Documents, decl analysis.Declaration) !NamedSite {
	source := decl.source
	range := source.range(decl.selection, d.encoding)!
	location := Location{source.view.uri, range}
	surface := source.index().surface
	slot := decl.item.parent
	owner := if slot < 0 { decl.item } else { &surface.items[slot] }
	name := owner.names[0] or { return stale_target }
	return NamedSite{location, name}
}

fn NamedSite.list(sites []ItemId, t &DeclarationSearch) ![]NamedSite {
	mut aliases := map[string]string{}
	for edge in t.source.index().surface.imports {
		if edge.alias == '_' { continue }
		if edge.alias == edge.path.all_after_last('.') { continue }
		aliases[edge.path] = edge.alias
	}
	mut names := []NamedSite{cap: sites.len}
	mut counts := SuffixCounts{}
	for site in sites {
		decl := t.at.documents.declaration(site.symbol())!
		mut label := NamedSite.resolve(t.at.documents, decl)!
		key := t.qualifier(decl.source)
		path := aliases[key] or { key }
		if path != '' { label.name = path + '.' + label.name }
		counts.include(label.name)
		names << label
	}
	for mut label in names { label.shorten(counts) }
	names.sort(a.name < b.name)
	return names
}

fn (mut label NamedSite) shorten(counts map[string]int) {
	path := label.name
	for i := path.len - 1; i >= 0; i-- {
		if path[i] != `.` { continue }
		tail := path.substr_unsafe(i + 1, path.len)
		if counts[tail] != 1 { continue }
		label.name = tail
		return
	}
}

struct LensList {
	FileLenses
	documents &Documents
mut:
	ranges ?[]Range
	model  ?&Project
	target string
	output ArrayOutput
}

fn (mut l LensList) encode(outline Outline) !Payload {
	mut d := l.documents
	all := l.locations != ''
	count := if all { outline.items.len } else { outline.entries.len }
	if all && l.ranges != none {
		l.target = d.target(l.View, .editor)!.uri
		l.model = d.project(l.View) or { none }
		d.files.poll(0)!
	} else if l.runnables() && l.entry != none {
		if doc := d.target(l.View, .editor) { l.target = doc.uri }
	}
	mut cursor := l.text.cursor(d.encoding)
	for i in 0 .. count {
		d.files.poll(i)!
		slot := if all { i } else { outline.entries[i] }
		row := outline.items[slot]
		name := row.selection
		range := cursor.range(name.start, name.end)!
		if !l.includes(range) { continue }
		for kind in lens_kinds { l.query(row, range, kind)! }
		l.actions(row, range)
	}
	d.validate(FileAnchor{l.id, l.revision})!
	return l.output.finish()
}

fn (mut l LensList) actions(row Symbol, range Range) {
	entry := l.entry or { return }
	if row.role != entry || l.target == '' { return }
	anchor := RunnableAnchor{l.target, l.revision, row.selection.start}
	if l.run != '' {
		title := if entry == .test { 'Run test' } else { 'Run' }
		l.output.write(CodeLens.new(range, title, l.run, anchor))
	}
	if l.debug != '' {
		l.output.write(CodeLens.new(range, 'Debug', l.debug, anchor))
	}
}

fn (l &LensList) includes(range Range) bool {
	start := range.start
	if start.line != range.end.line { return false }
	areas := l.ranges or { return true }
	return areas.any(it.start <= start && start <= it.end)
}

const lens_kinds = [LensKind.implementation, .reference, .contract]!

fn (mut l LensList) query(row Symbol, range Range, kind LensKind) ! {
	if !l.offers(row, kind) { return }
	if l.ranges == none {
		data := LensData{FileAnchor{l.id, l.revision}, kind}
		l.output.write(DeferredLens[Range]{range, data})
		return
	}
	model := l.model or { return }
	d := l.documents
	point := ProjectPosition{d, model, l.id, row.selection.start}
	origin := Location{l.target, range}
	hits := FileLenses.targets(point, kind, origin) or {
		if err is Fault && err.kind == .request_cancelled { return err }
		return d.files.poll(0)
	}
	item := hits.lens(range, kind, l.LensOptions) or { return }
	l.output.write(item)
}
