module resolve

import modules.project { Module }
import hash
import modules.hir { Index, Registry }
import modules.parser { EntryPoint }
import modules.vfs { FileId }

fn indexed(file int, source string) &Index {
	parsed := EntryPoint.file.source(source) or { panic(err) }
	assert parsed.diagnostics.len == 0, source
	mut registry := Registry{ file: FileId(file) }
	return registry.revise(parsed.tree)
}

fn test_modules_share_private_declarations_but_imports_are_file_local() {
	library := indexed(1, 'module lib\npub fn visible() {}\nfn hidden() {}')
	source := 'module app\nimport lib as api { visible }\nfn local() {}'
	first := indexed(2, source)
	second := indexed(3, 'module app\nfn another() {}')
	lib := Module[&hir.Index]{'lib', [library]}
	app := Module[&hir.Index]{'app', [second, first]}
	world := World.new([lib, app], none)!
	assert (world.lookup(FileId(3), 'local') as Definition).id.owner.file == 2
	assert (world.lookup(FileId(2), 'visible') as Definition).id.owner.file == 1
	assert world.lookup(FileId(3), 'visible') == missing_name
	assert world.lookup(FileId(2), 'visible', 'api') is Definition
	assert world.lookup(FileId(2), 'visible', 'lib') == missing_name
	assert world.lookup(FileId(3), 'visible', 'api') == missing_name
	assert world.lookup(FileId(2), 'hidden', 'api') == missing_name
	assert world.lookup(FileId(1), 'hidden') is Definition
}

fn test_selective_imports_and_sibling_declarations_follow_v_lookup() {
	library := indexed(1, 'pub struct Row {}\npub fn read() {}')
	caller := indexed(2, 'import lib { Row, read }')
	sibling := indexed(3, 'struct Row {}\nfn read() {}')
	lib := Module[&Index]{'lib', [library]}
	app := Module[&Index]{'app', [caller, sibling]}
	world := World.new([lib, app], none)!
	selected := world.lookup(caller.file, 'Row') as Definition
	function := world.lookup(caller.file, 'read') as Definition
	local := world.lookup(sibling.file, 'Row') as Definition
	assert selected.id.owner.file == library.file
	assert function.id.owner.file == sibling.file
	assert local.id.owner.file == sibling.file
}

fn test_module_bindings_exclude_methods_members_and_foreign_names() {
	source := 'pub struct Item { field int }\n' +
		'pub enum State { ready }\n' +
		'pub interface Reader { read() }\n' +
		'pub type Alias = int\n' +
		'pub const limit = 1\n' +
		'pub __global ( count int )\n' +
		'fn (i Item) method() {}\nfn C.foreign()\nfn Item.static() {}'
	index := indexed(1, source)
	input := Module[&hir.Index]{'app', [index]}
	world := World.new([input], none)!
	for name in ['Item', 'State', 'Reader', 'Alias', 'limit', 'count'] {
		result := world.lookup(FileId(1), name)
		assert result != incomplete_scope
		assert result is Definition
		assert (result as Definition).modifiers.has(.exported)
		span := world.definition((result as Definition).id)?.selection
		assert source[span.start..span.end] == name
	}
	absent := ['field', 'ready', 'read', 'method', 'foreign', 'static']
	for name in absent {
		assert world.lookup(FileId(1), name) == missing_name
	}
}

fn test_ambiguous_names_never_choose_a_declaration_or_depend_on_input_order() {
	left := indexed(1, 'fn same() {}\nfn same() {}')
	right := indexed(2, 'pub fn same() {}')
	client := indexed(3, 'import lib { same }\nfn same() {}')
	lib := Module[&hir.Index]{'lib', [right, left]}
	app := Module[&hir.Index]{'app', [client]}
	world := World.new([lib, app], none)!
	assert lib.files.map(it.file) == [FileId(2), 1]
	assert world.lookup(FileId(1), 'same') == ambiguous_name
	assert world.lookup(FileId(3), 'same') == ambiguous_name
	exported := world.lookup(client.file, 'same', 'lib')
	assert exported is Definition && exported.id.owner.file == right.file
	reordered := Module[&hir.Index]{'lib', [left, right]}
	other := World.new([app, reordered], world)!
	assert other.lookup(FileId(1), 'same') == world.lookup(FileId(1), 'same')
	assert other.lookup(client.file, 'same', 'lib') == Resolution(exported)
}

fn test_missing_modules_and_conditional_definitions_remain_unresolved() {
	client := indexed(1, 'import absent { requested }\nfn local() {}')
	input := Module[&hir.Index]{'app', [client]}
	world := World.new([input], none)!
	assert world.lookup(FileId(1), 'local') != incomplete_scope
	assert world.lookup(FileId(1), 'requested') == incomplete_scope
	assert world.lookup(FileId(1), 'any', 'absent') == incomplete_scope
	assert world.lookup(FileId(99), 'local') == incomplete_scope
	conditional := indexed(2, '\$if linux { pub fn f() {} }' +
		' \$else { pub fn f() {} }')
	branches := Module[&hir.Index]{'conditional', [conditional]}
	changed := World.new([input, branches], none)!
	result := changed.lookup(FileId(2), 'f')
	assert result == incomplete_scope
}

fn test_import_cycles_do_not_reexport_selected_bindings_or_recurse() {
	first := indexed(1, 'import second { b }\npub fn a() {}')
	second := indexed(2, 'import first { a }\npub fn b() {}')
	one := Module[&hir.Index]{'first', [first]}
	two := Module[&hir.Index]{'second', [second]}
	world := World.new([one, two], none)!
	assert world.lookup(FileId(1), 'b') is Definition
	assert world.lookup(FileId(2), 'a') is Definition
	assert world.lookup(FileId(1), 'a', 'second') == missing_name
	assert world.lookup(FileId(2), 'b', 'first') == missing_name
}

fn test_blank_aliases_escaped_names_and_conflicting_aliases() {
	one := indexed(1, 'pub fn @match() {}\npub struct OnlyOne {}')
	two := indexed(2, 'pub fn @match() {}')
	imports := ['import one as _', 'import one as api { @match, OnlyOne }',
		'import two as api { OnlyOne }']
	client := indexed(3, imports.join('\n'))
	first := Module[&hir.Index]{'one', [one]}
	second := Module[&hir.Index]{'two', [two]}
	app := Module[&hir.Index]{'app', [client]}
	world := World.new([first, second, app], none)!
	assert world.lookup(FileId(3), 'match', '_') == missing_name
	assert world.lookup(FileId(3), 'match') is Definition
	result := world.lookup(FileId(3), 'match', 'api')
	assert result == ambiguous_name
	assert world.lookup(client.file, 'OnlyOne', 'api') == ambiguous_name
	assert world.lookup(client.file, 'OnlyOne') == ambiguous_name
}

fn test_invalid_module_inputs_are_rejected() {
	file := indexed(1, 'fn f() {}')
	input := Module[&hir.Index]{'app', [file]}
	for path in ['', 'app'] {
		invalid := Module[&hir.Index]{path, []&Index{}}
		inputs := [input, invalid]
		message := if _ := World.new(inputs, none) { '' } else { err.msg() }
		assert message == 'module paths must be nonempty and unique'
	}
}

fn test_global_scope_follows_module_dependencies_and_refreshes() {
	first := indexed(1, 'module lib\n__global worker int')
	bridge := indexed(2, 'import lib as _')
	client := indexed(3, 'import bridge as _')
	sibling := indexed(4, 'module app')
	other := indexed(5, 'module separate\n__global worker string')
	lib := Module[&Index]{'lib', [first]}
	via := Module[&Index]{'bridge', [bridge]}
	app := Module[&Index]{'app', [client, sibling]}
	isolated := Module[&Index]{'separate', [other]}
	world := World.new([app, via, isolated, lib], none)!
	target := world.lookup(first.file, 'worker')
	assert target is Definition
	for file in [bridge.file, client.file, sibling.file] {
		assert world.lookup(file, 'worker') == Resolution(target)
	}
	assert world.lookup(other.file, 'worker') != Resolution(target)
	mut registry := Registry{ file: bridge.file }
	parsed := EntryPoint.file.source('module bridge')!
	replaced := registry.revise(parsed.tree)
	after := world.refresh([replaced])!
	assert after.lookup(client.file, 'worker') == missing_name
	assert world.lookup(client.file, 'worker') == Resolution(target)
}

fn test_symbolic_module_inputs_link_sibling_globals_in_the_same_program() {
	provider := indexed(1, '__global clock int')
	consumer := indexed(2, 'pub fn read() int { return clock }')
	root := indexed(3, 'import provider as _\nimport consumer')
	dead := indexed(4, '__global clock string')
	modules := [
		Module[&Index]{'provider', [provider]},
		Module[&Index]{'consumer', [consumer]},
		Module[&Index]{'main', [root]},
		Module[&Index]{'unlinked', [dead]},
	]
	world := World.new(modules, none)!
	expected := world.lookup(provider.file, 'clock')
	assert expected is Definition
	assert world.lookup(consumer.file, 'clock') == Resolution(expected)
}

fn test_duplicate_file_inputs_are_rejected() {
	file := indexed(1, 'fn f() {}')
	input := Module[&hir.Index]{'app', [file]}
	other := Module[&hir.Index]{'other', [file]}
	World.new([input, other], none) or {
		assert err.msg() == 'duplicate project source'
		return
	}
	assert false
}

fn test_conditional_imports_and_attributes_propagate_uncertainty() {
	library := indexed(1, 'pub fn f() {}\n@[if debug]\npub fn gated() {}')
	client := indexed(2, '\$if linux { import lib { f } }')
	lib := Module[&hir.Index]{'lib', [library]}
	app := Module[&hir.Index]{'app', [client]}
	world := World.new([lib, app], none)!
	selected := world.lookup(FileId(2), 'f')
	assert selected == incomplete_scope
	assert world.lookup(FileId(2), 'missing', 'lib') == incomplete_scope
	assert world.lookup(FileId(1), 'gated') == incomplete_scope
}

fn test_malformed_imports_do_not_report_a_complete_file_scope() {
	parsed := EntryPoint.file.source('import incomplete.\nfn valid() {}')!
	mut registry := Registry{ file: FileId(1) }
	file := registry.revise(parsed.tree)
	input := Module[&hir.Index]{'app', [file]}
	world := World.new([input], none)!
	assert world.lookup(FileId(1), 'valid') == incomplete_scope
}

fn test_comptime_iteration_keeps_the_module_scope_incomplete() {
	source := '\$for field in T.fields { fn generated() {} }\nfn known() {}'
	file := indexed(1, source)
	input := Module[&hir.Index]{'app', [file]}
	world := World.new([input], none)!
	assert world.lookup(FileId(1), 'known') == incomplete_scope
	assert world.lookup(FileId(1), 'unknown') == incomplete_scope
	assert world.lookup(FileId(1), 'generated') == incomplete_scope
}

fn test_scope_lookup_preserves_names_through_long_collision_chains() {
	mut names := []string{}
	mut serial := 0
	for names.len < 96 {
		name := 'collision_${serial}'
		serial++
		if hash.sum64_string(name, 0) & 255 != 0 {
			continue
		}
		names << name
	}
	source := names.map('fn ${it}() {}').join('\n')
	index := indexed(1, source)
	world := World.new([Module[&hir.Index]{'collisions', [index]}], none)!
	for name in names {
		found := world.lookup(FileId(1), name)
		assert found != incomplete_scope
		assert found is Definition
		selection := world.definition((found as Definition).id)?.selection
		assert source[selection.start..selection.end] == name
	}
	assert world.lookup(FileId(1), 'absent') == missing_name
}

fn test_anonymous_aggregate_members_never_enter_the_module_namespace() {
	mut registry := Registry{ file: FileId(1) }
	content := 'value := struct { hidden int }{hidden: 1}'
	parsed := EntryPoint.file.source(content)!
	index := registry.revise(parsed.tree)
	world := World.new([Module[&hir.Index]{'app', [index]}], none)!
	assert world.lookup(FileId(1), 'hidden') == missing_name
}

fn test_lookup_budget_reclaims_derived_data_only() {
	text := 'struct Point {}\nfn C.puts(s &char) int'
	idx := indexed(1, text)
	group := Module[&Index]{'app', [idx]}
	w := World.new([group], none)!
	base := w.facts.declarations
	scope := ReceiverScope{ FileScope: w.scope(idx.file)? }
	for _ in 0 .. 2 {
		assert w.consumers(idx.file) == [idx.file]
		assert w.lookup(idx.file, 'puts', 'C') is Definition
		types := TypeCatalog.load(w)!
		assert types.concrete.len == 1
		assert Equality.resolve(scope, types.concrete[0]) == none
		assert w.facts.equalities.len == 1
		cost := w.trim(max_u32)
		assert cost > 0
		assert w.trim(cost) == cost
		assert w.trim(cost - 1) == 0
		assert w.facts.consumers.len == 0
		assert w.facts.foreign.len == 0
		assert w.facts.equalities.len == 0
		assert w.facts.catalog == none
		assert voidptr(w.facts.declarations) == voidptr(base)
	}
}
