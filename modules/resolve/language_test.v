module resolve

import modules.testkit.semantic { BindingModel }

fn test_enum_initializer_names_resolve_module_values_without_member_fallback() {
	source := 'const «=»base = 4\nconst «=»first = 10\n' +
		'enum Code { first = «»base\nsecond = «»first + 2\n' +
		'last = «?»second }\n' +
		'enum Other { one = «»first\ntwo = «?»second + 0 }'
	bindings := BindingModel.read(source, none)!
	bodies := bindings.semantics.bodies
	assert bodies.len == 4
	assert bodies[2].locals.len == 0
	assert bodies[3].references.map(it.name) == ['first', 'second', '+']
}

fn test_local_enum_initializers_keep_static_boundaries() {
	source := 'const «=»base = 2\n' +
		'fn f(local int) {\n' +
		'enum Code { first = «»base\nsecond = «?»first\n' +
		'third = «?»later\nlater = «?»local }\n' +
		'after(«?»first) }'
	bindings := BindingModel.read(source, none)!
	assert bindings.semantics.bodies.len == 2
}

fn test_enum_members_do_not_become_lexical_bindings() {
	source := 'enum Code { first\nsecond = «?»first\nself = «?»self\n' +
		'next = «?»later\nlater\nduplicate = 2\nduplicate = 3\n' +
		'last = «?»duplicate }'
	BindingModel.read(source, none)!
}

fn test_sql_regions_resolve_connections_tables_and_unambiguous_host_values() {
	source := 'struct «=»Row {}\n' +
		'struct «=»Team {}\n' +
		'fn f(«=»db int, «=»item int, «=»size int, «=»start int, ' +
		'«=»changes int) {\n' +
		'sql «»db {\n' +
		'select «?»size from «»Row left join «»Team\n' +
		'on «?»size == «?»start where «?»size > «?»start order by «?»size\n' +
		'limit «»size offset «»start\ninsert «»item into «»Row\n' +
		'upsert item into Row\n' +
		'dynamic update «»Row set «»changes\n' +
		'update Row set «?»size = «?»start\ncreate table «»Team\n' +
		'drop table «»Row\n} or { fallback(«?»err) } }'
	BindingModel.read(source, none)!
}

fn test_sql_host_closures_follow_captures_and_shadowing() {
	source := 'struct «=»Row {}\n' +
		'fn f(db int, «=»value int) {\n' +
		'sql db { insert make(fn [value] () { return «»value }) into Row\n' +
		'select from «»Row limit call(fn () { return «?»value }) }\n' +
		'{ Row := 1\nsql db { select from «?»Row } } }'
	BindingModel.read(source, none)!
}

fn test_reflection_loops_bind_only_the_body_and_support_dynamic_members() {
	source := 'fn f[«=»T](«=»value T, «=»field int) {\n' +
		'$for «=field2»field in «»field.fields {\n' +
		'«»value.$(«field2»field.name)\nvalue.$«field2»field()\n' +
		'call(fn [field] () { use(«field2»field) })\n' +
		'call(fn () { hidden(«?»field) })\n' +
		'$for «=»method in «»T.methods { value.$«»method() }\n' +
		'}\n' +
		'after(«»field, «?»method) }'
	bindings := BindingModel.read(source, none)!
	locals := bindings.semantics.bodies[0].locals
	assert locals.filter(it.kind == .reflection).len == 2
}

fn test_reflection_pairs_and_discards_do_not_leak() {
	source := 'fn f[T]() { $for «=»index, «=»field in T.fields {\n' +
		'use(«»index, «»field) }\n' +
		'$for _, «=»other in T.fields { use(«?»_, «»other) }\n' +
		'after(«?»index, «?»field, «?»other)\n}'
	BindingModel.read(source, none)!
}

fn test_reflection_body_duplicates_and_conditional_regions_remain_isolated() {
	source := 'fn f[T](seed int) {\n' +
		'$for field in T.fields { field := seed\n' +
		'ambiguous(«?»field) }\n' +
		'$if «?»linux { «=»x := seed\npositive(«»x) }\n' +
		'$else $if «?»windows { negative(«?»x) }\n' +
		'$else { «=x2»x := seed\nfallback(«x2»x) }\n' +
		'after(«?»x)\n}'
	BindingModel.read(source, none)!
}

fn test_nested_reflection_and_sql_use_the_existing_work_stack() {
	depth := 10000
	content := 'struct Row {}\nfn f[T](db int) {' +
		'$for field in T.fields {'.repeat(depth) +
		'sql db { insert field into Row limit field }' +
		'}'.repeat(depth) + '}'
	expected := {
		'field into': content.last_index('field in T')?
		'field }':    content.last_index('field in T')?
		'Row limit':  content.index('Row {}')?
	}
	bindings := BindingModel.read(content, none)!
	bindings.expect(expected)
}
