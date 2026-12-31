module hir

import modules.parser { EntryPoint }
import modules.vfs { FileId }

fn body_source(content string) Region {
	parsed := EntryPoint.file.source(content) or { panic(err) }
	assert parsed.diagnostics.len == 0, content
	mut registry := Registry{ file: FileId(1) }
	return registry.source(parsed.tree) or { panic(err) }
}

fn (body &Body) assert_same_semantics(other &Body) {
	assert body.locals == other.locals
	assert body.references == other.references
	assert body.inputs == other.inputs
	assert body.scopes == other.scopes
	assert body.joins == other.joins
	assert body.types == other.types
	assert body.shorthand == other.shorthand
	assert body.captures == other.captures
	assert body.operands == other.operands
	assert body.projections == other.projections
	assert body.annotations == other.annotations
	assert body.applications == other.applications
	assert body.patterns == other.patterns
	assert body.actuals == other.actuals
	assert body.operations == other.operations
	assert body.evidence == other.evidence
}

fn test_body_input_slots_follow_live_references_across_empty_words() {
	required := [0, 63, 64, 71, 320, 511]
	mut live := InputSet{}
	for i in required { live.include(ReferenceId{i}) }
	live.include(ReferenceId{64})
	inputs := live.resolve(&BodyDetails{})
	live.clear()
	live.include(ReferenceId{5})
	assert inputs.len == required.len
	for i in 0 .. 520 {
		slot := inputs.slot(ReferenceId{i}) or {
			assert i !in required
			continue
		}
		assert required[slot] == i
	}
	assert inputs.slot(ReferenceId{-1}) == none
}

fn test_site_index_keeps_sparse_ids_and_stable_source_order() {
	starts := [12, 4, 12, 8, 2, 4, 2, 10, 6]
	mut sites := []NameSite[ReferenceId]{}
	for i, start in starts {
		id := ReferenceId{2 * i + 1}
		sites << NameSite[ReferenceId]{id, Span{start, start + 1}}
	}
	mut input := sites.clone()
	ranges := SiteRanges.indexed(mut input)
	expected := [9, 13, 3, 11, 17, 7, 15, 1, 5]
	assert ranges.ordered.map(it.id.index) == expected
	for site in sites {
		span := ranges.selection(site.id)?
		assert span == site.selection
		assert ranges.selection(ReferenceId{site.id.index - 1}) == none
		assert ranges.at(span.end) == none
	}
	assert ranges.at(2)?.id == ReferenceId{9}
	assert ranges.at(12)?.id == ReferenceId{1}
}

fn test_membership_shorthands_link_directly_to_the_same_subject() {
	rows := ['.red'].repeat(128).join(', ')
	body := body_source('fn f(t Tone) { if t in [${rows}] {} }').bodies[0]
	members := body.references.filter(it.kind == .pattern)
	assert members.len == 128
	assert members.all(it.slot == members[0].slot)
	assert members.all(it.source == .reference)
	assert body.operands.len == 0
}

fn test_member_edges_keep_typed_reference_handles() {
	content := 'fn f() { api.Color.red
api.Item{value: 1}
' +
		'__offsetof(api.Item, value) }'
	body := body_source(content).bodies[0]
	sites := body.reference_sites.ordered
	for site in sites {
		operand := body.reference(site.id).operand(body) or { continue }
		receiver := operand.source
		if receiver !is ValueOrigin { continue }
		root := (receiver as ValueOrigin).reference() or { continue }
		selection := body.reference_sites.selection(root)?
		assert selection.start < site.selection.start
	}
	assert body.references.filter(it.kind == .field).len == 1
	assert body.references.filter(it.kind == .layout_field).len == 1
}

fn test_language_regions_keep_semantics_separate_from_positions() {
	content := 'const base = 4\nenum Code { first = base\nsecond = first }\n' +
		'fn f[T](db int) { $for field in T.fields {\n' +
		'sql db { insert field into Code } } }'
	before := body_source(content)
	after := body_source('// 中😀\n' + content.replace('in T', 'in /*😀*/ T'))
	assert before.bodies.len == 3
	assert after.bodies.len == before.bodies.len
	for index, body in before.bodies {
		expected_body := after.bodies[index]
		body.assert_same_semantics(expected_body)
		assert body.range != expected_body.range
	}
}

fn test_body_semantics_are_separate_from_source_positions() {
	content := 'fn (s Item) f(x int) { y := x\nuse(s, y) }'
	before := body_source(content)
	changed := '// 中😀\n' + content.replace('y := x', 'y /* 中 */ := x')
	after := body_source(changed)
	first := before.bodies[0]
	second := after.bodies[0]
	first.assert_same_semantics(second)
	assert first.reference_sites.ordered != second.reference_sites.ordered
	assert first.local_sites.ordered != second.local_sites.ordered
	assert before.index.surface.items == after.index.surface.items
	names := ['s', 'x', 'y']
	kinds := [LocalKind.receiver, .parameter, .variable]
	assert first.locals.map(it.name) == names
	assert first.locals.map(it.kind) == kinds
	expected := ['Item', 'int', 'x', 's', 'y', 'use']
	assert first.references.map(it.name) == expected
	assert first.locals[2].visible == 3
	for site in first.local_sites.ordered {
		selection := first.local_sites.selection(site.id)?
		assert selection == site.selection
		assert content[selection.start..selection.end] ==
			first.local(site.id).name
	}
}

fn test_body_scopes_and_qualified_references_keep_distinct_origins() {
	content := 'fn f(x int) { if x > 0 { y := x\nuse(y) }\n' +
		'use(x.field, Foo{field: x}) }'
	body := body_source(content).bodies[0]
	assert body.scopes.len == 2
	root := body.locals[0].scope
	inner := body.locals[1].scope
	assert body.contains(root, inner)
	assert !body.contains(inner, root)
	names := [
		'int',
		'x',
		'<',
		'x',
		'y',
		'use',
		'Foo',
		'x',
		'field',
		'use',
		'field',
		'x',
	]
	field := body.reference_sites.at(content.index('field')?)?
	receiver := body.reference(field.id).operand(body)?.source
	assert receiver is ValueOrigin
	assert body.reference((receiver as ValueOrigin).reference()?).name == 'x'
	assert body.references.map(it.name) == names
	typ := body.reference_sites.at(content.index('Foo')?)?
	assert body.reference(typ.id).kind == .type_name
	for site in body.reference_sites.ordered {
		found := body.reference_sites.at(site.selection.start)?
		assert found == site
		assert body.reference_sites.at(site.selection.end) == none
	}
	assert body.reference_sites.at(-1) == none
	assert body.local_sites.at(content.len) == none
}

fn test_parallel_writes_and_reads_keep_source_order() {
	content := 'fn f(mut a int, mut b int) { a, b = b, a }'
	body := body_source(content).bodies[0]
	refs := body.references.filter(it.kind in [.write, .value])
	assert refs.map(it.name) == ['a', 'b', 'b', 'a']
	kinds := [ReferenceKind.write, .write, .value, .value]
	assert refs.map(it.kind) == kinds
}

fn test_body_ids_and_initializers_keep_function_ownership() {
	content := 'fn first(a int) { x := if a > 0 { y := a\ny } else { a } }\n' +
		'fn second(a int) { z := a }'
	source := body_source(content)
	assert source.bodies.len == 2
	assert source.bodies[0].owner == source.index.id(0)
	assert source.bodies[1].owner == source.index.id(1)
	first := source.bodies[0]
	assert first.locals.map(it.name) == ['a', 'y', 'x']
	sites := first.local_sites.ordered
	assert sites.map(first.local(it.id).name) == ['a', 'x', 'y']
	assert source.bodies[1].locals.map(it.name) == ['a', 'z']
}

fn test_lexical_intervals_match_scope_parents_across_guard_branches() {
	content := 'fn f() { if x := read() { { use(x) } } ' +
		'else { call(fn () { { use(err) } }) } }'
	body := body_source(content).bodies[0]
	for i in 0 .. body.scopes.len {
		inner := ScopeId{i}
		mut ancestors := [inner]
		for ancestors.last() != root_scope {
			ancestors << body.scopes[ancestors.last().index].parent
		}
		for j in 0 .. body.scopes.len {
			outer := ScopeId{j}
			assert body.contains(outer, inner) == (outer in ancestors)
		}
	}
}

fn test_body_lowering_uses_an_explicit_stack() {
	depth := 20000
	content := 'fn f(x int) {' + '{'.repeat(depth) + 'use(x)' +
		'}'.repeat(depth) + '}'
	source := body_source(content).bodies[0]
	assert source.scopes.len == depth + 1
	assert source.locals.len == 1
	assert source.references.map(it.name) == ['int', 'x', 'use']
	outer := source.locals[0].scope
	inner := source.references[1].scope
	assert source.contains(outer, inner)
}

fn test_nested_match_results_keep_dependencies_before_their_consumers() {
	depth := 3000
	arm := 'match n { 0 { v := '
	tail := '\n v } else { return } }'
	header := 'fn f(n int) { output := '
	source := header + arm.repeat(depth) + 'n' + tail.repeat(depth) + '}'
	body := body_source(source).bodies[0]
	assert body.actuals.entries.len == 0
	assert body.locals.len == depth + 2
	for id in body.declarations() {
		origin := body.types.get(id)?
		assert origin.reference()?.index < body.local(id).visible
	}
}

fn test_else_if_chain_builds_one_choice_for_all_terminal_values() {
	depth := 3000
	arms := 'if ok { n } else '.repeat(depth)
	content := 'fn f(ok bool, n int) { output := ' + arms + '{ n } }'
	body := body_source(content).bodies[0]
	output := body.local_sites.ordered.last().id
	origin := body.types.get(output)?
	id := origin.reference()?
	assert body.formula(id)?.op == Operation(Operator.choice)
	assert body.actuals.entries.len == 1
	range := body.actuals.get(id)?.range
	assert range.end - range.start == depth + 1
}

fn test_branch_witnesses_preserve_member_sites_and_literal_types() {
	arms := 'if ok { .blue } else if ok { .red } else '.repeat(32)
	content := [
		'enum Tone { blue red }',
		'fn f(ok bool, t Tone) {',
		'i := if ok { 1 } else { 2 }',
		'decimal := match ok { true { 1.0 } else { 2.0 } }',
		'color := ${arms}{ t }',
		'}',
	].join('\n')
	body := body_source(content).bodies.last()
	assert body.types.get(LocalId{2})?.root == ValueRoot(Literal.integer)
	assert body.types.get(LocalId{3})?.root == ValueRoot(Literal.floating)
	members := body.references.filter(it.kind == .implicit_member)
	assert members.len == 64
	assert body.actuals.entries.len == 1
	formula := body.formula(body.actuals.entries[0].id)?
	assert body.arguments(formula.range).len == 3
}

fn test_body_lowering_recovers_without_inventing_member_bindings() {
	cases := [
		'fn f(x int) { obj.field := x\nuse(obj) }',
		'fn f(x int) { values[0] := x\nuse(values) }',
		'fn f(x int) { mut broken\nuse(x) }',
		'fn f(x int) { y := ',
	]
	for content in cases {
		parsed := EntryPoint.file.source(content)!
		mut registry := Registry{ file: FileId(1) }
		source := registry.source(parsed.tree)!
		body := source.bodies[0]
		assert body.locals.all(it.name !in ['obj', 'values'])
		assert body.locals[0].name == 'x'
	}
}

fn test_body_sparse_origins_keep_implicit_and_capture_bindings_distinct() {
	content := 'fn f(x int) { if value := get(x) {\n' +
		'cb := fn [value] (p int) { use(value, p) }\n' +
		'} else { failure(err) } }'
	body := body_source(content).bodies[0]
	expected_kinds := [
		LocalKind.parameter,
		.implicit,
		.guard,
		.capture,
		.parameter,
		.variable,
	]
	expected_origins := {
		LocalKind.parameter: true
		.guard:              true
		.implicit:           false
		.capture:            false
		.variable:           true
	}
	assert body.locals.map(it.kind) == expected_kinds
	mut ids := []LocalId{}
	for id in body.declarations() {
		ids << id
		present := body.local_sites.selection(id) != none
		assert present == expected_origins[body.local(id).kind]
	}
	captures := ids.filter(body.local(it).kind == .capture)
	implicit := ids.filter(body.local(it).kind == .implicit)
	assert captures.len == 1
	assert implicit.len == 1
	reference := body.local(captures[0]).capture_reference()?
	assert body.reference(reference).name == body.local(captures[0]).name
	assert body.local(implicit[0]).name == 'err'
}

fn test_guard_and_closure_body_facts_ignore_trivia() {
	content := 'fn f(x int) { if value := get(x) {\n' +
		'cb := fn [value] (p int) { use(value, p) } } }'
	before := body_source(content).bodies[0]
	changed := '// 中😀\n' + content.replace('get(x)', 'get( /* 中 */ x)')
	after := body_source(changed).bodies[0]
	before.assert_same_semantics(after)
	assert before.local_sites.ordered != after.local_sites.ordered
	assert before.reference_sites.ordered != after.reference_sites.ordered
}

fn test_scope_indexing_preserves_guard_initializers_as_siblings() {
	content := 'fn f(x int) { if value := if true { x } else { x }\n' +
		'{ use(value) } else { use(x) } }'
	body := body_source(content).bodies[0]
	guard := body.locals.filter(it.kind == .guard)[0]
	init := body.references[1]
	assert init.name == 'x'
	assert !body.contains(guard.scope, init.scope)
	assert body.contains(body.locals[0].scope, init.scope)
}

fn test_binding_recovery_never_declares_members_as_guard_variables() {
	content := 'fn f(object int) { if object.field := next() { use(object) } }'
	source := body_source(content).bodies[0]
	assert source.locals.filter(it.kind == .guard).len == 0
}

fn test_body_type_and_value_paths_keep_trivia_out_of_semantics() {
	content := 'import lib as api\nfn f[T](x T) {\n' +
		'a := api.Item[T]{}\ncb := fn (p api.Item) T { return x as T } }'
	before := body_source(content).bodies[0]
	changed := '// 中😀\n' + content.replace('api.', 'api. /* 中 */ ')
	after := body_source(changed).bodies[0]
	before.assert_same_semantics(after)
	assert before.reference_sites.ordered != after.reference_sites.ordered
	assert before.local_sites.ordered != after.local_sites.ordered
	kinds := before.locals.map(it.kind)
	assert kinds.contains(.type_parameter)
	names := before.references.filter(it.kind == .type_name)
	assert names.filter(it.name == 'Item' && it.source != .none).len == 2
}

fn test_initializer_bodies_own_disjoint_regions_and_ignore_trivia() {
	content := 'struct Item {}\nconst cb = fn (p Item) Item { return p }\n' +
		'struct Box[T] { field T = make[T]() }\n' +
		'fn f(index int) { a := []int{len: index, init: index} }'
	before := body_source(content)
	changed := '// 中😀\n' + content.replace('=', '= /* 中 */ ')
	after := body_source(changed)
	assert before.bodies.len == 3
	assert before.bodies.len == after.bodies.len
	for slot, region in before.bodies {
		expected_body := after.bodies[slot]
		region.assert_same_semantics(expected_body)
		assert region.range != expected_body.range
		previous := region.reference_sites.ordered
		assert previous != expected_body.reference_sites.ordered
	}
	assert before.bodies[0].range.end <= before.bodies[1].range.start
	assert before.bodies[1].range.end <= before.bodies[2].range.start
}

fn test_array_index_shadowing_selects_each_actual_implicit_binding() {
	content := 'fn f(index int) {\n' +
		'a := [][]int{len: index, init: []int{len: index, init: index}} }'
	body := body_source(content).bodies[0]
	mut uses := []ReferenceId{}
	for site in body.reference_sites.ordered {
		if body.reference(site.id).name == 'index' {
			uses << site.id
		}
	}
	mut locals := []LocalId{}
	for id in body.declarations() {
		if body.local(id).name == 'index' {
			locals << id
		}
	}
	assert locals.len == 3
	assert uses.len == 3
	for i, use in uses {
		assert body.resolve(use)? == locals[i]
	}
	assert body.local_sites.selection(locals[1]) == none
	assert body.local_sites.selection(locals[2]) == none
}

fn test_concurrent_regions_keep_semantics_separate_from_trivia() {
	content := 'fn f(input chan int, state int) { lock state { select {\n' +
		'value := <-input { asm amd64 { ; =r (value)\n; r (state)\n} }\n' +
		'else { fallback(state) } } } }'
	before := body_source(content).bodies[0]
	changed := '// 中😀\n' + content.replace('<-input', '<- /* 中 */ input')
	after := body_source(changed).bodies[0]
	before.assert_same_semantics(after)
	assert before.reference_sites.ordered != after.reference_sites.ordered
	assert before.local_sites.ordered != after.local_sites.ordered
	kinds := before.locals.map(it.kind)
	assert kinds == [LocalKind.parameter, .parameter, .receive]
}

fn test_select_headers_and_bodies_have_distinct_scope_ownership() {
	content := 'fn f(value chan int) { select {\n' +
		'value := <-value { use(value) }\nelse { use(value) } } }'
	body := body_source(content).bodies[0]
	mut ids := []LocalId{}
	for id in body.declarations() {
		ids << id
	}
	sites := body.reference_sites.ordered
	uses := sites.filter(body.reference(it.id).name == 'value')
	assert ids.len == 2
	assert uses.len == 3
	assert body.local(ids[1]).kind == .receive
	expected := [ids[0], ids[1], ids[0]]
	for i, site in uses {
		assert body.resolve(site.id)? == expected[i]
	}
}

fn test_local_type_edges_keep_signature_origins_separate() {
	content := 'struct Record[T] { value T }\n' +
		'fn (self Record[int]) f(input &Record[int], array []Record[int]) {\n' +
		'local := Record[int]{}\ncb := fn [local] () { local.value } }'
	body := body_source(content).bodies[0]
	mut names := []string{}
	for id in body.declarations() {
		origin := body.types.get(id) or { continue }
		assert body.local(id).visible > origin.reference()?.index
		assert body.reference(origin.reference()?).name == 'Record'
		names << body.local(id).name
	}
	assert names == ['self', 'input', 'array', 'local']
	for site in body.reference_sites.ordered {
		assert body.reference(site.id).kind != .signature_type
	}
	header := content.index('self Record')? + 'self '.len
	assert body.reference_sites.at(header) == none
	local := content.index(':= Record')? + ':= '.len
	site := body.reference_sites.at(local)?
	assert body.reference(site.id).name == 'Record'
}

fn test_expression_origins_preserve_projections_and_trivia_independence() {
	content := 'fn f(input Row) { copied := input\n' +
		'constructed := &(Row{})\ncalled := api.make()\n' +
		'((called)).leaf.value }'
	before := body_source(content).bodies[0]
	after := body_source(content.replace('.', ' /*中😀*/ .')).bodies[0]
	before.assert_same_semantics(after)
	assert before.reference_sites.ordered != after.reference_sites.ordered
	mut uses := map[string][]ValueUse{}
	for id in before.declarations() {
		origin := before.types.get(id) or { continue }
		projections := before.projections(origin)
		uses[before.local(id).name] = projections
		assert before.local(id).visible > origin.reference()?.index
	}
	annotation := [ValueUse.typed]
	copy := []ValueUse{}
	address := [ValueUse.construct, .address]
	call := [ValueUse.call]
	expected := {
		'input':       annotation
		'copied':      copy
		'constructed': address
		'called':      call
	}
	assert uses == expected
}

fn test_value_classification_preserves_operator_and_bracket_meaning() {
	plain := []ValueUse{}
	address := [ValueUse.address]
	dereference := [ValueUse.dereference]
	option := [ValueUse.option]
	result := [ValueUse.result]
	index := [ValueUse.index]
	slice := [ValueUse.slice]
	checked := [ValueUse.checked_index]
	call := [ValueUse.application, .call]
	generic_call := [ValueUse.specialize, .call]
	expected := {
		'input':          plain
		'&input':         address
		'*input':         dereference
		'input?':         option
		'input!':         result
		'input[index]':   index
		'input[..]':      slice
		'input[i..j]':    slice
		'input[index]!':  checked
		'input[index]()': call
		'input[[]int]()': generic_call
	}
	for expression, projections in expected {
		content := 'fn f(input Row) { value := ${expression} }'
		body := body_source(content).bodies[0]
		local := LocalId{body.locals.len - 1}
		origin := body.types.get(local)?
		actual := body.projections[origin.start..origin.end]
		assert actual == projections, expression
	}
	for expression in ['!input', '-input', '~input', 'input++'] {
		content := 'fn f(input Row) { value := ${expression} }'
		body := body_source(content).bodies[0]
		local := LocalId{body.locals.len - 1}
		assert body.types.get(local) == none, expression
	}
}

fn test_body_names_share_owned_storage_after_unescaping() {
	content := 'fn f(@type int) { copy := @type\nuse(copy) }'.clone()
	body := body_source(content).bodies[0]
	assert body.locals.map(it.name) == ['type', 'copy']
	assert body.references.map(it.name) == ['int', 'type', 'copy', 'use']
	start := uint(content.str)
	end := start + uint(content.len)
	mut names := body.locals.map(it.name)
	names << body.references.map(it.name)
	for name in names {
		address := uint(name.str)
		assert address < start || address >= end
	}
	assert body.locals[0].name.str == body.references[1].name.str
	assert body.locals[1].name.str == body.references[2].name.str
}

fn test_local_origins_preserve_ids_after_implicit_and_capture_bindings() {
	handler := 'fn f() { value := read() or { 0 }\n' +
		'next := value\nuse(next) }'
	guard := 'fn f() { if value := read() { use(value) } else {}\n' +
		'next := 1\nuse(next) }'
	capture := 'fn f() { value := 1\n' +
		'copy := fn [value] () { next := value\nuse(next) } }'
	array := 'fn f() { values := []int{len: 2, init: index}\n' +
		'next := values\nuse(next) }'
	for content in [handler, guard, capture, array] {
		assert_local_origins(content)
	}
}

fn assert_local_origins(content string) {
	source := body_source(content).bodies[0]
	for id in source.declarations() {
		kind := source.local(id).kind
		if kind in [.implicit, .capture] {
			assert source.local_sites.selection(id) == none, content
		}
	}
}

fn region_source(content string) Region {
	parsed := EntryPoint.file.source(content) or { panic(err) }
	mut registry := Registry{ file: FileId(1) }
	return registry.source(parsed.tree) or { panic(err) }
}

fn test_body_inputs_select_only_owned_initializer_regions() {
	content := 'const callback = fn (x int) int { return x }\n' +
		'__global ( size int = count\n plain int )\n' +
		'struct Box { field int = factory()\n empty int }'
	source := region_source(content)
	bodies := source.bodies.map(content[it.range.start..it.range.end])
	values := bodies.map(it.trim_space())
	assert values == ['fn (x int) int { return x }', 'count', 'factory()']
	missing := region_source('const x\n__global x int\nstruct S { x int }')
	assert missing.bodies.len == 0
}

fn test_array_fields_bind_index_only_inside_the_initializer() {
	content := 'fn f() { _ = []int{cap: capacity, init: index, ' +
		'len: size, unknown: other} }'
	body := body_source(content).bodies[0]
	uses := body.references.filter(it.kind == .value && it.name != '_')
	assert uses.map(it.name) == ['capacity', 'index', 'size']
	assert body.locals.len == 1
	assert body.locals[0].name == 'index'
	assert body.locals[0].kind == .implicit
	index_name := 'index'
	for site in body.reference_sites.ordered {
		name := body.reference(site.id).name
		visible := body.names_at(site.id).visible(index_name) != none
		assert visible == (name == 'index')
	}
}

fn test_select_regions_keep_headers_outside_receive_binding_scopes() {
	content := 'fn f() { select {\n' +
		'value := <-input { use(value) }\n' +
		'value = <-input { use(value) }\n' +
		'output <- value { done() }\n' +
		'delay { expired() }\nelse { idle() } } }'
	body := body_source(content).bodies[0]
	assert body.locals.filter(it.kind == .receive).map(it.name) == ['value']
	names := body.references.map(it.name)
	expected := [
		'input',
		'value',
		'use',
		'value',
		'input',
		'value',
		'use',
		'output',
		'value',
		'done',
		'delay',
		'expired',
		'idle',
	]
	assert names == expected
}

fn test_receive_refinement_rejects_invalid_declaration_shapes() {
	headers := [
		'value := 1',
		'value := (<-input)',
		'value := <-input or { 0 }',
		'object.field := <-input',
		'values[0] := <-input',
		'value := <-;',
	]
	for header in headers {
		source := region_source('fn f() { select { ${header} {} } }')
		for body in source.bodies {
			assert body.locals.filter(it.kind == .receive).len == 0
		}
	}
}

fn test_assembly_regions_ignore_selectors_aliases_and_templates() {
	content := 'fn f() { asm amd64 {\n mov result, input\n' +
		'; "=r" (result) as output\n' +
		'; [named] "r" (values[index + 1]) as input\n' +
		'; memory\n; done\n} }'
	body := body_source(content).bodies[0]
	expected := ['result', 'values', '[]', 'index', '+']
	assert body.references.map(it.name) == expected
	broken := region_source('fn f() { asm amd64 { ; =r result\n } }')
	assert broken.bodies[0].references.len == 0
}

fn test_reflection_bindings_exclude_the_iterable_and_missing_operands() {
	content := 'fn f[T]() { $for index, field in T.fields { use(field) } }'
	body := body_source(content).bodies[0]
	locals := body.locals.filter(it.kind == .reflection)
	assert locals.map(it.name) == ['index', 'field']
	plain := body_source('fn f() { $for field in items { use(field) } }')
	bindings := plain.bodies[0].locals.filter(it.kind == .reflection)
	assert bindings.map(it.name) == ['field']
	headers := ['\$for field in', '\$for field', '\$for in']
	for header in headers {
		source := region_source('fn f() { ${header} {} }')
		for value in source.bodies {
			assert value.locals.filter(it.kind == .reflection).len == 0
		}
	}
}

fn test_sql_regions_exclude_unmodeled_field_expressions() {
	query := 'select field from Row where field == value'
	content := 'fn f() { sql db { ${query}\n' +
		'limit size offset start\ninsert value into Row\n' +
		'dynamic update Row set changes\nupdate Row set field = value } }'
	body := body_source(content).bodies[0]
	values := body.references.filter(it.kind == .value).map(it.name)
	types := body.references.filter(it.kind == .type_name).map(it.name)
	assert values == ['db', 'size', 'start', 'value', 'changes']
	assert types == ['Row', 'Row', 'Row', 'Row']
}

fn test_enum_regions_include_implicit_values_and_explicit_references() {
	content := 'enum Code { first = base\nsecond\nthird = first }'
	source := body_source(content)
	assert source.bodies.len == 1
	body := source.bodies[0]
	assert body.locals.len == 0
	variants := source.index.surface.items.filter(it.kind == .enum_variant)
	assert variants.map(it.names[0]) == ['first', 'second', 'third']
	assert body.references.map(it.name) == ['base', 'first']
	assert content[body.range.start..body.range.end].trim_space() ==
		'{ first = base\nsecond\nthird = first }'
}

fn test_field_labels_preserve_escaped_selections_and_nested_owners() {
	fields := 'value: 1, @type: 2, nested: Inner{value: 3}'
	content := 'fn f() { _ = Item{${fields}} }'
	body := body_source(content).bodies[0]
	mut labels := []string{}
	for site in body.reference_sites.ordered {
		if body.reference(site.id).kind != .field { continue }
		labels << content[site.selection.start..site.selection.end]
	}
	assert labels == ['value', '@type', 'nested', 'value']
}

fn test_collection_witnesses_preserve_sites_and_positional_arguments() {
	body := body_source('fn f(t Tone) {
	x := [t, .red, .red, .blue, .blue]!
	y := [1, 2, 3]
	take(1, 1, 1)
}').bodies[0]
	mut arities := []int{}
	for id in body.uses() {
		formula := body.formula(id) or { continue }
		arities << body.arguments(formula.range).len
	}
	assert arities == [3, 1]
	members := body.references.filter(it.kind == .implicit_member)
	assert members.map(it.name) == ['red', 'red', 'blue', 'blue']
	callee := ReferenceId{body.references.len - 1}
	assert body.reference(callee).name == 'take'
	assert body.arguments(body.actuals.get(callee)?.range).len == 3
}
