module analysis

import modules.hir { Occurrence, Span, LocalRename }
import modules.resolve { RenameCheck }
import modules.sequence { partition_point, sort_unique }
import modules.lexer { Identifier }
import modules.syntax { Element }

@[noinit]
pub struct RenameTarget {
	local  LocalRename
	region Element
pub:
	range Span
}

pub fn (t &RenameTarget) edits(name Identifier) ![]Span {
	t.coverage(name.name)!
	t.local.check(name)!
	return t.local.ranges
}

fn (t &RenameTarget) coverage(name string) ! {
	escaped := '@${name}'
	for node in t.region.walk() {
		foreign := node.token == .string_start && node.end - node.start > 1
		incomplete := node.kind in [.error, .missing]
		comptime := node.kind in [.comptime_if, .comptime_for, .comptime_block]
		if foreign || incomplete || comptime || node.kind in opaque_nodes {
			return error('rename requires fully modeled syntax')
		}
		if !node.token.is_binding_name() { continue }
		if !node.matches(name) && !node.matches(escaped) { continue }
		body := t.local.body
		if local := body.local_sites.at(node.start) {
			if body.local(local.id).kind != .pattern { continue }
			return error('rename requires a verified variant binding')
		}
		site := body.reference_sites.at(node.start) or {
			return error('name occurs outside modeled local bindings')
		}
		local := body.resolve(site.id) or { continue }
		argument := body.argument_site(body.local(local)) or { continue }
		if argument.binding == .unknown {
			return error('name may denote an implicit argument')
		}
	}
}

struct RenamePreview {
	NamedRegions
	RenameCheck
mut:
	inputs   []Source
	expected []Occurrence
}

fn (mut preview RenamePreview) verify(found References) ! {
	p := preview.project
	control := p.world.control
	symbol := preview.decl.symbol
	name := preview.updated
	mut files := preview.files()
	if files.len != p.world.file_ids().len {
		files = files.clone()
		for group in found.by_file() { files << group[0].file }
		sort_unique(mut files)
	}
	for id in files {
		control.poll(0)!
		source := p.source(id) or { return error('missing rename input') }
		preview.scope(id)!
		sites := found.in_file(id).items
		preview.check_coverage(source, sites)!
		if sites.len > 0 { preview.edit(source, sites)! }
	}
	project := p.refresh(p.revision, preview.inputs)!
	source := project.source(symbol.owner.file) or {
		return error('missing declaration')
	}
	renamed := source.remap(symbol) or {
		return error('missing renamed declaration')
	}
	actual := project.declaration_references(renamed.symbol)
	control.poll(0)!
	preview.expected.sort()
	spelling_changed := renamed.item.names[symbol.slot] != name.text
	if spelling_changed || actual.items != preview.expected {
		return error('rename would change name resolution')
	}
}

fn (q &RenamePreview) check_coverage(source Source, sites []Occurrence) ! {
	content := source.view.text.content
	mut hit := Identifier.find(content, q.name, 0) or { return }
	for site in sites {
		if hit + q.name.len != site.range.end { break }
		hit = Identifier.find(content, q.name, site.range.end) or { return }
	}
	control := q.project.world.control
	root := source.region(Span{0, content.len}, control)!
	mut walk := root.walk()
	before := fn (site Occurrence, at int) bool {
		return site.range.end <= at
	}
	mut slot := 0
	for step := 0; ; step++ {
		control.poll(step)!
		walk.skip_siblings(hit)
		node := walk.next() or { break }
		if node.kind in [.import_declaration, .module_declaration] {
			walk.skip_children(node)
			continue
		}
		if !node.token.is_word() || !node.matches(q.original) { continue }
		at := node.start
		stale := slot < sites.len && sites[slot].range.end <= at
		if stale { slot += partition_point(sites[slot..], at, before) }
		if slot < sites.len && sites[slot].range.start == at { continue }
		q.check_unedited(source, at)!
	}
}

fn (q &RenamePreview) check_unedited(source Source, at int) ! {
	p := q.project
	file := source.view.id
	symbol := q.decl.symbol
	link := p.definition(file, at) or {
		return error('unresolved `${q.original}` in ${source.view.uri}')
	}
	other := link.target.symbol
	if other == symbol { return error('incomplete declaration references') }
	target := p.declared(other) or { return }
	if target.item.kind != .embedded_type { return }
	base := p.type_definition(file, at) or { return }
	if base.target.symbol == symbol {
		return error('rename would change an embedded field selector')
	}
}

fn (mut p RenamePreview) edit(source Source, sites []Occurrence) ! {
	control := p.project.world.control
	content := source.view.text.content
	delta := p.updated.text.len - p.original.len
	mut parts := []string{cap: sites.len + 1}
	mut end := 0
	for slot, site in sites {
		range := site.range
		if range.start < end { return error('overlapping rename sites') }
		written := range.text(content)
		if written != p.original { return error('rename spelling changed') }
		parts << content.substr_unsafe(end, range.start)
		start := range.start + slot * delta
		renamed := Span{start, start + p.updated.text.len}
		p.expected << Occurrence{source.view.id, renamed, site.kind}
		end = range.end
	}
	parts << content.substr_unsafe(end, content.len)
	p.inputs << source.revise(parts.join(p.updated.text), control)!
}
