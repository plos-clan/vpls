module server

import modules.text { Replacement }
import modules.project { RenameQuery, WorkspaceInputs }
import modules.analysis { RenameTarget, ImportQuery, ImportCandidate }
import modules.lexer { Identifier }
import modules.hir { Span }
import modules.vfs { FileId, View }
import modules.lsp {
	ActionAnchor,
	CodeAction,
	FileAnchor,
	RenameFilesParams,
	TextEdit,
	WorkspaceEdit,
}
import modules.rpc { Fault, Payload }

type RenameBinding = WorkspaceDeclaration | analysis.RenameTarget

fn RenameBinding.at(p DocumentPosition) !RenameBinding {
	mut documents := p.documents
	if binding := p.local_binding() {
		parsed := documents.files.parse(p.view, .file)!
		return binding.prepare_rename(parsed, documents.files.Control) or {
			return Fault{.request_failed, err.msg()}
		}
	}
	query := p.resolve()!
	missing := Fault{.request_failed, 'no declaration at rename position'}
	site := query.site(.symbol) or { return missing }
	target := query.target(site) or { return missing }
	Identifier.new(target.range.text(p.view.text.content)) or {
		return Fault{.request_failed, 'rename requires an identifier'}
	}
	if target.member == none { return target }
	decls := target.declarations()!
	if decls.len == 0 { return missing }
	if decls.len > 1 {
		return Fault{.request_failed, 'member has multiple targets'}
	}
	return WorkspaceDeclaration{decls[0], query, target.range, none}
}

fn RenameBinding.prepare(mut s Session, call Call) !Payload {
	point := s.position(call.arguments[lsp.PositionParams]()!)!
	selected := RenameBinding.at(point)!
	if selected is WorkspaceDeclaration {
		decl := selected.Declaration
		decl.check_rename() or { return Fault{.request_failed, err.msg()} }
	}
	range := point.Source.range(selected.range, point.documents.encoding)!
	content := point.view.text.content
	name := selected.range.text(content)
	return Payload.from(lsp.PrepareRenameResult{range, name})
}

fn (target RenameBinding) plan(file FileId,
	name Identifier) !WorkspaceRename {
	if target is WorkspaceDeclaration {
		return WorkspaceRename.plan(target, name)
	}
	local := target as RenameTarget
	change := FileRename{ ranges: local.edits(name)! }
	files := {
		file: change
	}
	return WorkspaceRename{name, files}
}

struct FileRename {
	ranges   []Span
	contexts int = 1
}

struct WorkspaceRename {
	name Identifier
mut:
	files map[FileId]FileRename
}

fn WorkspaceRename.request(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.RenameParams]()!
	name := Identifier.new(params.new_name) or {
		return Fault{.invalid_params, err.msg()}
	}
	point := session.position(params.PositionParams)!
	target := RenameBinding.at(point)!
	plan := target.plan(point.view.id, name) or {
		if err is Fault { return err }
		return Fault{.request_failed, err.msg()}
	}
	return plan.encode(mut session)
}

fn WorkspaceRename.relocate(mut s Session, request Call) !Payload {
	params := request.arguments[RenameFilesParams]()!
	moves := params.paths() or { return Fault{.invalid_params, err.msg()} }
	if !moves.affects_modules() { return Payload{} }
	mut d := &s.documents
	for id, _ in d.lost {
		if d.store.uri(id)!.starts_with('file:') { return lost_document }
	}
	input := WorkspaceInputs{
		directories: d.folders.paths
		index:       d.directories
		files:       d.store.open_uris()
		sources:     d.files.inputs(none)
	}
	plan := d.workspace_source.rename_files(moves, input) or {
		return Fault{.request_failed, err.msg()}
	}

	if plan.len == 0 { return Payload{} }
	mut edit := WorkspaceEdit.new(s.versioned_edits)
	mut uris := plan.keys()
	uris.sort()
	for uri in uris {
		d.files.poll(0)!
		change := plan[uri]
		known := d.store.find(uri, .loaded)
		id := known or { d.store.set_disk(uri, change.original)! }
		view := d.project_view(id)!
		if view.text.content != change.original { return stale_target }
		document := d.target(view, .editor)!
		edits := TextEdit.replacements(view.text, change.edits, d.encoding)!
		edit.add(document, edits)
	}
	return Payload.from(edit)
}

fn WorkspaceRename.plan(decl WorkspaceDeclaration,
	name Identifier) !WorkspaceRename {
	mut d := decl.at.documents
	owner := decl.source.view.uri
	anchor := d.store.uri(decl.at.file)!
	local := decl.item.module_local()
	mut files := if local { []string{} } else { d.store.open_uris() }
	for uri in [owner, anchor] {
		if uri !in files { files << uri }
	}
	input := WorkspaceInputs{
		scope:       if local { .dependencies } else { .consumers }
		directories: if local { [] } else { d.folders.paths }
		index:       d.directories
		files:       files
		sources:     d.files.inputs(none)
		config:      d.projects.modules().config
	}
	query := RenameQuery{owner, decl.name(), name.name}
	contexts := d.workspace_source.rename_contexts(query, input)!
	read := WorkspaceRead{ documents: d, files: contexts.files }
	mut plan := WorkspaceRename{ name: name }
	builds := read.load(contexts.builds)!
	for id in [decl.at.file, decl.source.view.id] {
		d.validate(FileAnchor{id, decl.at.project.revision})!
	}
	for modules in builds {
		snapshot := d.projects.workspace(modules, decl.at.project)!
		plan.record(snapshot.rename(decl.symbol, name)!)!
	}
	d.files.poll(0)!
	if decl.range !in plan.files[decl.at.file].ranges {
		return Fault{.request_failed, 'unverified rename site'}
	}
	for id, edit in plan.files {
		uri := d.store.uri(id)!
		if edit.contexts != contexts.coverage[uri] {
			return Fault{.request_failed, 'conflicting workspace contexts'}
		}
	}
	return plan
}

fn (mut r WorkspaceRename) record(found analysis.References) ! {
	for group in found.by_file() {
		file := group[0].file
		ranges := group.map(it.range)
		prior := r.files[file] or { FileRename{ranges, 0} }
		if prior.ranges != ranges { return error('conflicting edits') }
		r.files[file] = FileRename{ranges, prior.contexts + 1}
	}
}

fn (plan WorkspaceRename) encode(mut session Session) !Payload {
	encoding := session.documents.encoding
	mut workspace := WorkspaceEdit.new(session.versioned_edits)
	for id, change in plan.files {
		ranges := change.ranges
		view := session.documents.project_view(id)!
		document := session.documents.target(view, .editor)!
		mut edits := []TextEdit{cap: ranges.len}
		mut cursor := view.text.cursor(encoding)
		for span in ranges {
			range := cursor.range(span.start, span.end)!
			edits << TextEdit{range, plan.name.text}
		}
		workspace.add(document, edits)
	}
	return Payload.from(workspace)
}

struct CodeActions {
	view      View
	documents &Documents
	versioned bool
}

fn CodeActions.list(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.CodeActionParams]()!
	mut actions := []CodeAction{}
	options := session.action_options
	kinds := params.context.requested(options.kinds)
	if kinds.len == 0 { return Payload.from(actions) }
	mut d := &session.documents
	uri := d.uri(params.text_document.uri)!
	id := d.store.id(uri) or { return Payload.from(actions) }
	if !d.store.is_open(id) { return Payload.from(actions) }
	view := d.project_view(id)!
	selection := params.range.span(view.text, d.encoding)!
	file := FileAnchor{view.id, view.revision}
	editor := CodeActions{view, d, session.versioned_edits}
	deferred := options.resolve_provider
	for kind in kinds {
		if kind == lsp.quickfix { actions << editor.imports(selection)! }
		span := kind.scope(selection, view.text.content.len)
		fixes := editor.fixes(kind, span)!
		anchor := ActionAnchor{file, span.start, span.end}
		action := kind.offer(fixes, anchor) or { continue }
		mut item := action
		if !deferred { item = editor.apply(action, fixes, none)! }
		actions << item
	}
	return Payload.from(actions)
}

fn CodeActions.resolve(mut session Session, request Call) !Payload {
	action := request.arguments[CodeAction]()!
	invalid := Fault{.invalid_params, 'invalid code action'}
	options := session.action_options
	if !options.resolve_provider { return invalid }
	if action.kind !in options.kinds { return invalid }
	data := action.data or { return invalid }
	mut d := &session.documents
	view := d.snapshot(data.source)!
	if view.version == none { return invalid }
	span := Span{data.start, data.end}
	view.text.range(span.start, span.end, .utf8) or { return invalid }
	expected := action.kind.scope(span, view.text.content.len)
	if expected != span { return invalid }
	editor := CodeActions{view, d, session.versioned_edits}
	fixes := editor.fixes(action.kind, span)!
	offer := action.kind.offer(fixes, data) or { return invalid }
	if offer.title != action.title { return invalid }
	return Payload.from(editor.apply(offer, fixes, data)!)
}

fn (a &CodeActions) fixes(kind lsp.ActionKind, span Span) ![]Replacement {
	mut d := a.documents
	view := a.view
	if kind != lsp.organize_imports {
		return d.files.delimiter_fix(view, span)
	}
	if d.files.imports(view)!.paths.len == 0 { return [] }
	file := d.files.parse(view, .file)!
	snapshot := d.project(view) or {
		d.files.poll(0)!
		return []
	}
	return snapshot.organize_imports(view.id, &file)
}

fn (a &CodeActions) apply(action CodeAction, fixes []Replacement,
	data ?ActionAnchor) !CodeAction {
	mut d := a.documents
	view := a.view
	document := d.target(view, .editor)!
	edits := TextEdit.replacements(view.text, fixes, d.encoding)!
	mut workspace := WorkspaceEdit.new(a.versioned)
	workspace.add(document, edits)
	return CodeAction{ ...action, edit: workspace, data: data }
}

fn (a &CodeActions) imports(selection Span) ![]CodeAction {
	mut d := a.documents
	view := a.view
	source := d.files.source(view)!
	queries := source.import_targets(selection, d.files.Control)
	if queries.len == 0 { return [] }
	snapshot := d.project(view) or {
		d.files.poll(0)!
		return []
	}
	mut actions := []CodeAction{}
	for at in queries {
		query := at.imports(snapshot, .exact) or { continue }
		mut request := ExportRequest.open(mut d, view.uri) or { continue }
		offers := request.candidates(query, completion_limit)!
		for offer in offers { actions << a.import_action(query, offer)! }
	}
	d.files.poll(0)!
	return actions
}

fn (a &CodeActions) import_action(query ImportQuery,
	offer ImportCandidate) !CodeAction {
	mut edits := []Replacement{cap: 2}
	if edit := query.edit(offer) { edits << edit }
	name := query.range.text(query.view.text.content)
	if offer.spelling != name {
		span := query.range
		edits << Replacement{span.start, span.end, offer.spelling}
	}
	title := 'Import `${name}` from `${offer.path}`'
	action := CodeAction{title, lsp.quickfix, none, none}
	return a.apply(action, edits, none)
}
