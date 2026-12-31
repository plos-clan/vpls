module resolve

import modules.project { Module }
import modules.hir { Region, Index, Registry }
import modules.parser { EntryPoint }
import modules.vfs { FileId }

fn type_source(file int, content string) Region {
	parsed := EntryPoint.file.source(content) or { panic(err) }
	mut registry := Registry{ file: FileId(file) }
	return registry.source(parsed.tree) or { panic(err) }
}

fn type_index(file int, content string) &Index {
	parsed := EntryPoint.declarations.source(content) or { panic(err) }
	mut registry := Registry{ file: FileId(file) }
	return registry.revise(parsed.tree)
}

fn test_type_queries_resolve_parameters_and_all_declaration_kinds() {
	content := 'struct T {}\nstruct Record {}\nunion Choice { value int }\n' +
		'enum State { ready }\ninterface Reader {}\ntype Alias = int\n' +
		'fn owner[T, @U]() {}'
	index := type_index(1, content)
	world := World.new([Module[&hir.Index]{'app', [index]}], none)!
	owner := index.id(index.surface.items.len - 1)
	context := TypeContext.from(index, owner)?
	for name in ['Record', 'Choice', 'State', 'Reader', 'Alias'] {
		target := context.target(world, id: name)?
		span := target.selection
		assert content[span.start..span.end] == name
		assert target.symbol.kind == .declaration
	}
	for name in ['T', '@U'] {
		target := context.target(world, id: name)?
		assert target.symbol.kind == .parameter
		assert target.symbol.owner == owner
	}
	builtins := 'bool byte char rune string int i8 i16 i32 i64 isize ' +
		'uint u8 u16 u32 u64 usize f32 f64 ' +
		'void nil none voidptr charptr byteptr'
	for name in builtins.split(' ') {
		assert context.target(world, id: name) == none
	}
}

fn test_type_queries_respect_import_visibility_file_scope_and_prelude() {
	library := type_index(1, 'pub struct Item {}\nstruct Hidden {}')
	client := type_index(2, 'import lib as api { Item }\nfn owner() {}')
	sibling := type_index(3, 'fn owner() {}')
	prelude := type_index(4, 'pub interface IError {}')
	app := Module[&hir.Index]{'app', [client, sibling]}
	lib := Module[&hir.Index]{'lib', [library]}
	builtin := Module[&hir.Index]{'builtin', [prelude]}
	world := World.new([app, lib, builtin], none)!
	owner := client.id(client.surface.items.len - 1)
	context := TypeContext.from(client, owner)?
	for name in ['api.Item', 'Item'] {
		assert context.target(world, id: name)?.symbol.owner.file == 1
	}
	assert context.target(world, id: 'IError')?.symbol.owner.file == 4
	assert context.target(world, id: 'api.Hidden') == none
	sibling_owner := sibling.id(sibling.surface.items.len - 1)
	other := TypeContext.from(sibling, sibling_owner)?
	assert other.target(world, id: 'api.Item') == none
	assert other.target(world, id: 'Item') == none
	assert other.target(world, id: 'IError')?.symbol.owner.file == 4
}

fn test_type_queries_reject_ambiguous_values_and_unavailable_inputs() {
	text := 'import absent as api\nstruct Clash {}\nconst value = 1\n' +
		'fn callable() {}\n$if linux { struct Item {} }\n' +
		'\$else { struct Item {} }\nfn owner[T]() {}'
	first := type_index(1, text)
	second := type_index(2, 'const Clash = 1')
	world := World.new([Module[&hir.Index]{'app', [first, second]}], none)!
	context := TypeContext.from(first, first.id(first.surface.items.len - 1))?
	names := [
		'Clash',
		'value',
		'callable',
		'Item',
		'api.Other',
		'IError',
		'C.FILE',
		'JS.Value',
		'\$T',
		'T.Element',
		'pkg.sub.Item',
		'pkg.',
	]
	for name in names {
		assert context.target(world, id: name) == none
	}
}

fn test_local_names_shadow_builtin_types_and_module_qualifiers() {
	content := 'import lib\nstruct Item {}\nconst IError = 1\n' +
		'const lib = 1\nfn owner() {}'
	app := type_index(1, content)
	prelude := type_index(2, 'pub struct Item {}\npub interface IError {}')
	library := type_index(3, 'pub struct Item {}')
	inputs := [
		Module[&hir.Index]{'app', [app]},
		Module[&hir.Index]{'builtin', [prelude]},
		Module[&hir.Index]{'lib', [library]},
	]
	world := World.new(inputs, none)!
	context := TypeContext.from(app, app.id(app.surface.items.len - 1))?
	assert context.target(world, id: 'Item')?.symbol.owner.file == 1
	assert context.target(world, id: 'IError') == none
	assert context.target(world, id: 'lib.Item') == none
}

fn test_alias_navigation_does_not_expand_cycles() {
	content := 'type A = B\ntype B = A\nfn owner() {}'
	source := type_source(1, content)
	world := World.new([Module[&hir.Index]{'app', [source.index]}], none)!
	bound := world.bind_source(source)!
	for name in ['A', 'B'] {
		point := content.index('= ' + name)? + 2
		link := bound.definition_at(point)?
		span := link.target.selection
		assert content[span.start..span.end] == name
		assert span.start < point || name == 'B'
	}
}

fn test_context_inheritance_preserves_origins_and_shadowing() {
	content := 'struct T {}\ninterface Owner[T, @U] {\n' +
		'apply[T, Local](value T) Local\n} '
	index := type_index(1, content)
	world := World.new([Module[&hir.Index]{'app', [index]}], none)!
	owner := index.id(index.surface.items.len - 1)
	context := TypeContext.from(index, owner)?
	assert context.parameter('T')?.owner == owner
	assert context.parameter('Local')?.owner == owner
	assert context.parameter('U')?.owner != owner
	for name in ['T', 'U', 'Local'] {
		symbol := context.parameter(name)?
		span := index.definition(symbol)?.selection
		assert content[span.start..span.end].trim_string_left('@') == name
		assert context.target(world, id: '@' + name)?.symbol == symbol
	}
}

fn test_contexts_reject_invalid_parameters_and_foreign_owners() {
	for parameters in ['T,, U', 'T, T', 'T, @T', 'int', '_'] {
		source := 'struct T {}\nfn owner[${parameters}](value T) {}'
		index := type_index(1, source)
		if _ := TypeContext.from(index, index.id(index.surface.items.len - 1)) {
			assert false
		}
	}
	left := type_index(1, 'fn owner[T]() {}')
	right := type_index(2, 'fn owner[T]() {}')
	if _ := TypeContext.from(left, right.id(0)) {
		assert false
	}
	empty := type_index(1, '')
	if _ := TypeContext.from(empty, left.id(0)) {
		assert false
	}
}

fn test_context_ancestry_and_wide_parameters_are_iterative() {
	deep := 'struct Root[T] {' + 'next struct {'.repeat(10000) +
		'value T' + '}'.repeat(10001)
	index := type_index(1, deep)
	context := TypeContext.from(index, index.id(index.surface.items.len - 1))?
	assert context.parameter('T')?.owner == index.id(0)
	mut names := []string{cap: 10000}
	for slot in 0 .. 10000 { names << 'T${slot}' }
	wide := type_index(2, 'fn owner[' + names.join(',') + ']() {}')
	parameters := TypeContext.from(wide, wide.id(0))?
	for slot in [0, names.len / 2, names.len - 1] {
		assert parameters.parameter(names[slot])?.slot == slot
	}
}

fn test_terminal_type_names_share_the_source_binding_query() {
	library := type_source(1, 'pub struct @Item {}')
	text := 'import lib\ntype Probe = map[string]lib. /* Item */ @Item'
	client := type_source(2, text)
	lib := Module[&hir.Index]{'lib', [library.index]}
	app := Module[&hir.Index]{'app', [client.index]}
	world := World.new([app, lib], none)!
	bound := world.bind_source(client)!
	start := text.last_index('@Item')?
	for offset in start .. start + 5 {
		link := bound.definition_at(offset)?
		assert link.source == hir.Span{start, start + 5}
		assert link.target.symbol.owner == library.index.id(0)
	}
	for offset in [text.index('string')?, text.index('lib.')?, start - 1] {
		assert bound.definition_at(offset) == none
	}
	assert bound.definition_at(min_int) == none
	assert bound.definition_at(max_int) == none
}
