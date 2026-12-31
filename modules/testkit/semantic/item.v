module semantic

import modules.lexer { Identifier, Lexed }
import modules.hir { Index, Registry, Span, Surface }
import modules.syntax { Tree }
import modules.vfs { FileId }

pub struct ItemModel {
pub:
	tree &Tree
}

pub fn ItemModel.compare(left Surface, right Surface) ! {
	if left.module_name != right.module_name { return error('module') }
	if left.items != right.items { return error('declaration items') }
	if left.origins != right.origins { return error('origins') }
	if left.has_templates != right.has_templates {
		return error('templates')
	}
	if left.aliases != right.aliases { return error('import aliases') }
	if left.selected != right.selected { return error('import selection') }
	if left.globals != right.globals { return error('globals') }
	if left.container_methods != right.container_methods {
		return error('container methods')
	}
	if left.top_names != right.top_names { return error('top names') }
	if left.imports_complete != right.imports_complete {
		return error('import completeness')
	}
	if left.imports.len != right.imports.len { return error('imports') }
	for slot, edge in left.imports {
		if *edge != *right.imports[slot] { return error('import target') }
	}
}

pub fn (m ItemModel) verify(surface Surface) {
	mut walk := m.tree.walk()
	mut slot := 0
	for node in walk {
		if slot == surface.items.len {
			break
		}
		item := surface.items[slot]
		origin := surface.origins[slot]
		if node.kind != item.kind || node.start != origin.range.start {
			continue
		}
		assert node.end == origin.range.end
		assert item.parent < slot
		assert item.parent >= -1
		m.names(surface, slot)
		if item.parent >= 0 {
			parent := surface.origins[item.parent].range
			assert parent.start <= origin.range.start
			assert origin.range.end <= parent.end
		}
		slot++
	}
	assert slot == surface.items.len
}

fn (m ItemModel) names(surface Surface, slot int) {
	item := surface.items[slot]
	origin := surface.origins[slot]
	assert item.names.len == origin.name_count
	for index, name in item.names {
		span := origin.selection(.declaration, index) or { panic(index) }
		assert origin.range.start <= span.start
		assert span.start < span.end && span.end <= origin.range.end
		assert m.spelling(span) == name
	}
	assert origin.range.start <= origin.signature.start
	assert origin.signature.start <= origin.signature.end
	assert origin.signature.end <= origin.range.end
	parameters := item.parameters or {
		assert origin.selection(.parameter, 0) == none
		return
	}
	assert origin.selection(.parameter, parameters.names.len) == none
	for index, name in parameters.names {
		span := origin.selection(.parameter, index) or { panic(index) }
		assert origin.range.start <= span.start
		assert span.start < span.end && span.end <= origin.range.end
		spelling := m.tree.source[span.start..span.end]
		assert Identifier.unescape(spelling) == name
	}
}

fn (m ItemModel) spelling(span Span) string {
	source := m.tree.source[span.start..span.end]
	tokens := Lexed.new(source)
	mut text := ''
	for index in 0 .. tokens.kinds.len {
		token := tokens.token(index)
		if !token.kind.is_trivia() {
			text += source[token.start..token.end]
		}
	}
	return text
}

pub fn (m ItemModel) identities(surface Surface) !&Index {
	mut registry := Registry{ file: FileId(0) }
	first := registry.revise(m.tree)
	ItemModel.compare(first.surface, surface)!
	second := registry.revise(m.tree)
	assert first.same_declarations(second)
	ItemModel.compare(first.surface, second.surface)!
	mut seen := map[string]bool{}
	for slot in 0 .. first.surface.items.len {
		id := first.id(slot)
		key := id.str()
		assert key !in seen
		seen[key] = true
		origin := first.origin(id) or { panic('missing item origin') }
		item := first.item(id) or { panic('missing item') }
		assert origin == surface.origins[slot]
		assert item == surface.items[slot]
	}
	return second
}
