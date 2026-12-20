module server

import modules.text { Range }
import modules.ast { ImportPath, Imports }
import modules.lsp {
	DocumentParams,
	DocumentLink,
	FileAnchor,
	InputRange,
	SelectionRangeParams,
}
import modules.rpc { Payload, ArrayOutput, Fault }

const folding_method = 'textDocument/foldingRange'

struct StructureReport {
mut:
	anchor ?FileAnchor
	data   Payload
}

struct StructureReports {
mut:
	symbols StructureReport
	folds   StructureReport
}

fn StructureReports.serve(mut session Session, request Call) !Payload {
	params := request.arguments[DocumentParams]()!
	mut d := &session.documents
	view := d.view(params.text_document.uri)!
	request.poll(0)!
	folding := request.method == folding_method
	outline := if folding { none } else { d.files.symbols(view, .full)! }
	revision := if rows := outline {
		rows.revision
	} else {
		d.files.changed_at(view)
	}
	anchor := FileAnchor{view.id, revision}
	mut cache := &d.structure
	mut slot := if folding { &cache.folds } else { &cache.symbols }
	if slot.anchor == ?FileAnchor(anchor) { return slot.data }
	payload := if rows := outline {
		cursor := view.text.cursor(d.encoding)
		options := session.outline_options
		mut output := lsp.SymbolDocument{options, rows.items, cursor}
		output.encode(view.uri)!
	} else {
		file := d.files.parse(view, .file)!
		session.fold_options.report(&file, d.encoding)!
	}
	if view.version == none { return payload }
	slot.anchor = anchor
	slot.data = payload
	return payload
}

fn StructureReports.selection(mut session Session, request Call) !Payload {
	params := request.arguments[SelectionRangeParams]()!
	file := session.analysis(params.text_document.uri)!
	return params.report(&file, session.documents.encoding)
}

fn StructureReports.links(mut s Session, request Call) !Payload {
	params := request.arguments[DocumentParams]()!
	mut d := &s.documents
	view := d.view(params.text_document.uri)!
	tree := d.files.import_tree(view)!
	anchor := FileAnchor{view.id, view.revision}
	mut links := ArrayOutput{}
	mut cursor := view.text.cursor(d.encoding)
	for path in Imports.from(tree.root()) {
		request.poll(0)!
		range := cursor.range(path.start, path.last.end)!
		links.write(DocumentLink[Range]{ range: range, data: anchor })
	}
	return links.finish()
}

fn StructureReports.resolve_link(mut s Session, request Call) !Payload {
	link := request.arguments[DocumentLink[InputRange]]()!
	invalid := Fault{.invalid_params, 'invalid document link'}
	range := link.range.range() or { return invalid }
	if link.target != none { return request.params or { return invalid } }
	anchor := link.data or { return invalid }
	mut d := &s.documents
	view := d.snapshot(anchor)!
	encoding := d.encoding
	start := view.text.offset(range.start, encoding) or { return invalid }
	tree := d.files.import_tree(view)!
	path := ImportPath.at(tree, start) or { return invalid }
	expected := view.text.range(path.start, path.last.end, encoding)!
	if range != expected { return invalid }
	local := WorkspaceRead.local(mut d)
	target := local.import_uri(view.uri, path.borrowed_text())!
	resolved := DocumentLink[Range]{range, target, anchor, link.tooltip}
	return Payload.from(resolved)
}
