module analysis

import modules.task { Control }
import modules.hir { DefinitionTarget, LocalMatch, Span, LocalRename }
import modules.lexer { Identifier }

pub enum SignatureExtent {
	header
	members
}

pub struct Description {
pub:
	signature string
	comments  string
}

pub fn (d Description) doc_lines() []string {
	source := d.comments
	if source.len == 0 { return [] }
	mut lines := []string{cap: 1 + source.count('\n')}
	mut start := 0
	for start < source.len {
		tail := source.substr_unsafe(start, source.len)
		stop := tail.index_any('\r\n')
		end := if stop < 0 { source.len } else { start + stop }
		line := source.substr_unsafe(start, end)
		at := if marker := line.index('//') { marker + 2 } else { 0 }
		space := at < line.len && line[at] == ` `
		lines << line.substr_unsafe(at + int(space), line.len)
		start = end + 1
		if start >= source.len || source[end] != `\r` { continue }
		start += int(source[start] == `\n`)
	}
	return lines
}

@[noinit]
pub struct Declaration {
	DefinitionTarget
pub:
	source Source
	item   &hir.Item
	origin &hir.Origin
}

fn Declaration.from(source Source, target DefinitionTarget) Declaration {
	surface := source.index().surface
	slot := target.symbol.owner.ordinal - 1
	item := &surface.items[slot]
	return Declaration{target, source, item, &surface.origins[slot]}
}

pub fn (d Declaration) name() string {
	return d.item.identifier(d.symbol.slot)
}

pub fn (d Declaration) describe(extent SignatureExtent) Description {
	content := d.source.view.text.content
	header := d.origin.signature
	end := if extent == .members { header.with_members } else { header.end }
	signature := content.substr_unsafe(header.start, end)
	return Description{signature, d.origin.documentation.text(content)}
}

pub fn (d Declaration) check_rename() ! {
	item := d.item
	Identifier.new(item.names[d.symbol.slot])!
	if item.modifiers.has(.conditional) || item.modifiers.has(.incomplete) {
		return error('ambiguous declaration')
	}
	if item.is_foreign() || item.kind == .embedded_type {
		return error('rename requires an independent V declaration')
	}
	if item.parent < 0 { return }
	parent := d.source.index().surface.items[item.parent]
	if parent.kind in [.foreign_struct, .foreign_union] {
		return error('cannot rename a foreign field')
	}
	if parent.kind == .interface_declaration {
		return error('interface contracts require coordinated renames')
	}
}

@[noinit]
pub struct Hover {
	Description
pub:
	range       Span
	module_path string
}

@[noinit]
pub struct Resolved {
	LocalMatch
	source Source
}

pub fn (r Resolved) inferred_type(provider LocalProjects) ?string {
	if r.site.has_explicit_type() { return none }
	mut projects := provider
	project := projects.project(r.source.view) or { return none }
	bound := r.source.bind(r.link.source, project.world) or { return none }
	return bound.local_label(r.LocalMatch)
}

pub fn (r Resolved) hover(inferred ?string) Hover {
	header := r.signature(r.source.view.text.content)
	label := if typ := inferred { '${header} ${typ}' } else { header }
	return Hover{Description{ signature: label }, r.link.source, ''}
}

pub fn (r Resolved) prepare_rename(parsed &File,
	control Control) !RenameTarget {
	if voidptr(r.source.view.text) != voidptr(parsed.text) {
		return error('rename snapshot mismatch')
	}
	if parsed.syntax.entry != .file {
		return error('rename requires complete syntax')
	}
	site := r.site
	origin := r.source.index().origin(site.source.owner) or {
		return error('missing enclosing declaration')
	}
	region := parsed.rename_region(origin.range)!
	local := LocalRename.new(site, control)!
	target := RenameTarget{local, region, r.link.source}
	target.coverage(local.name)!
	return target
}
