module analysis

import modules.testkit.semantic { ProjectModel }
import modules.hir { Span }
import modules.project { Module }
import modules.resolve { InferredType }
import modules.task { Cancellation }
import modules.text { Edit }
import modules.vfs { Store }

fn test_local_alias_chains_preserve_value_projections_and_namespace_boundaries() {
	header := 'struct Row {}\nstruct Box { item Row }\n' +
		'fn make() Row {}\nfn Row.make() Row {}\n'
	cases := {
		'first := make\ncopy := first\nvalue := copy()':     true
		'first := &input\ncopy := first\nvalue := *copy':    true
		'first := rows\ncopy := first\nvalue := copy[0]':    true
		'first := Box{}\ncopy := first\nvalue := copy.item': true
		'first := Row\ncopy := first\nvalue := copy.make()': false
		'first := make\nvalue := first':                     false
	}
	for statements, known in cases {
		content := header + 'fn f(input Row, rows []Row) {\n' +
			statements + '\nuse(value) }'
		snapshot, id := ProjectModel.single(content)!
		point := content.last_index('value')?
		link := snapshot.type_definition(id, point)
		assert (link != none) == known, statements
		target := link or { continue }
		assert target.target.selection.start == content.index('Row')?
	}
}

fn test_type_definition_preserves_aliases_and_projects_local_values() {
	content := 'struct Row {}\ntype Alias = Row\n' +
		'fn make() Alias { return Alias{} }\n' +
		'fn f(input &Row, rows []Row, table map[string]Alias) {\n' +
		'copied := input\nx := rows[0]\ny := table["key"]\n' +
		'z := make()\nuse(copied, x, y, z)\n' +
		'cb := fn [z] () { use(z) }\n}'
	snapshot, id := ProjectModel.single(content)!
	expected := {
		'input &':   'Row {}'
		'rows []':   'Row {}'
		'copied :=': 'Row {}'
		'copied,':   'Row {}'
		'x :=':      'Row {}'
		'x,':        'Row {}'
		'y :=':      'Alias ='
		'y,':        'Alias ='
		'z :=':      'Alias ='
		'z)':        'Alias ='
		'z]':        'Alias ='
		'Alias =':   'Alias ='
	}
	for query, declaration in expected {
		point := content.index(query)?
		link := snapshot.type_definition(id, point) or { panic(query) }
		assert link.source.start == point, query
		assert link.target.selection.start == content.index(declaration)?, query
		assert link.target.range.start <= link.target.selection.start
		assert link.target.selection.end <= link.target.range.end
	}
}

fn test_type_definition_handles_members_enum_and_generic_type_names() {
	content := 'struct Row {}\nstruct Base { child Row }\n' +
		'struct Box { Base }\ninterface Reader { item Row }\n' +
		'struct Slot[V] { value V }\nenum Color { red }\n' +
		'fn f[T](b Box, r Reader, c Color, slot Slot[T]) {\n' +
		'b.child\nr.item\nColor.red\nuse(c)\ncopy := slot.value\nuse(copy)\n}'
	snapshot, id := ProjectModel.single(content)!
	expected := {
		'child Row': 'Row {}'
		'child\n':   'Row {}'
		'item\n':    'Row {}'
		'red }':     'Color {'
		'red\n':     'Color {'
		'c)':        'Color {'
		'T]':        'T]'
		'value\n':   'T]'
		'copy)':     'T]'
	}
	for query, declaration in expected {
		link := snapshot.type_definition(id, content.index(query)?) or {
			panic(query)
		}
		assert link.target.selection.start == content.index(declaration)?, query
	}
}

fn test_type_definition_does_not_guess_unknown_or_callable_types() {
	content := 'struct Row {}\nfn make() Row {}\n' +
		'fn f[T](number int, unknown Missing, generic T) {\n' +
		'cb := make\nuse(number, unknown, generic, cb)\n' +
		'x := missing()\nuse(x)\nmake()\n}'
	snapshot, id := ProjectModel.single(content)!
	queries := [
		'make() Row',
		'make()',
		'number,',
		'unknown,',
		'cb)',
		'x)',
		'missing()',
	]
	for query in queries {
		assert snapshot.type_definition(id, content.last_index(query)?) == none
	}
	point := content.last_index('generic,')?
	parameter := snapshot.type_definition(id, point)?.target.selection
	assert parameter.start == content.index('T]')?
	assert snapshot.type_definition(id, -1) == none
	assert snapshot.type_definition(id, content.len) == none
}

fn test_type_definition_projects_guards_calls_and_container_aliases() {
	content := 'struct Row {}\ntype Rows = []Row\n' +
		'fn load() !Rows {}\nfn maybe() ?Row {}\n' +
		'fn f(pointer &Row, list Rows, opt ?Row) {\n' +
		'a := *pointer\nb := list[0]\nc := load()!\n' +
		'd := c[0]\ne := opt?\n' +
		'if value := maybe() { use(value) }\n' +
		'use(a, b, c, d, e) }'
	snapshot, id := ProjectModel.single(content)!
	expected := {
		'a,':     'Row {}'
		'b,':     'Row {}'
		'c,':     'Rows ='
		'd,':     'Row {}'
		'e)':     'Row {}'
		'value)': 'Row {}'
	}
	for query, declaration in expected {
		link := snapshot.type_definition(id, content.index(query)?) or {
			panic(query)
		}
		assert link.target.selection.start == content.index(declaration)?, query
	}
}

fn test_type_definition_respects_shadowing_ambiguity_and_recovery() {
	content := 'struct Row {}\nfn f(row Row) {\n' +
		'use(row)\n{ row := 1\nuse(row) }\n' +
		'cb := fn () { use(row) }\nuse(row)\n}'
	snapshot, id := ProjectModel.single(content)!
	first := content.index('use(row)')? + 4
	last := content.last_index('use(row)')? + 4
	assert snapshot.type_definition(id, first) != none
	assert snapshot.type_definition(id, last) != none
	inner := content.index('use(row) }')? + 4
	assert snapshot.type_definition(id, inner) == none
	closure := content.index('fn () { use(row)')? + 'fn () { use('.len
	assert snapshot.type_definition(id, closure) == none
	ambiguous := 'struct Row {}\nstruct Row {}\nfn f(x Row) { use(x) }'
	duplicate, duplicate_id := ProjectModel.single(ambiguous)!
	assert duplicate.type_definition(duplicate_id,
		ambiguous.last_index('x)')?) == none
	incomplete := 'struct Row {}\nfn f(x Row) { use(x'
	recovered, recovered_id := ProjectModel.single(incomplete)!
	assert recovered.type_definition(recovered_id, incomplete.len - 1) != none
}

fn test_navigation_at_declaration_names_does_not_bind_following_bodies() {
	content := 'struct Row {}\nfn make(x Row) Row { return x }'
	model, file := ProjectModel.single(content)!
	source := model.source(file)?
	row := content.index('Row')?
	function := content.index('make')?
	assert model.hover(file, row)?.signature == 'struct Row {}'
	decl := model.definition(file, row)?
	assert model.type_definition(file, row)? == decl
	assert model.type_definition(file, function) == none
	references := model.references(file, function)
	assert references.items.len == 1
	assert references.items[0].range.start == function
	for _, entry in source.queries.slots {
		assert entry.value.prepared == none
		assert entry.value.bound == none
	}
}

fn test_cached_names_use_the_current_request_for_deferred_type_lookup() {
	content := 'struct Row {}\nfn f() { seed := Row{}\nuse(seed) }'
	mut store := &Store{}
	id := store.open('untitled:deferred', 1, content)!
	view := store.view(id)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	mut snapshot := projects.project(view)!
	point := content.last_index('seed')?
	first := snapshot.type_definition(id, point)?
	mut token := &Cancellation{}
	files.cancel_with(token)
	snapshot = projects.project(view)!
	bound := snapshot.source(id)?.bind(Span{point, point}, snapshot.world)!
	target := bound.definition_at(point)?.target
	token.cancel()
	assert bound.local_type(target) == none
	if _ := snapshot.source(id)?.bind(Span{point, point}, snapshot.world) {
		assert false
	} else {
		assert err.msg() == 'request cancelled'
	}
	files.cancel_with(&Cancellation{})
	snapshot = projects.project(view)!
	assert snapshot.type_definition(id, point)? == first
}

fn test_substitutions_keep_callers_variants_and_old_snapshots_distinct() {
	library := 'pub struct Point { pub: x int }\n' +
		'pub struct Other { pub: y int }\n' +
		'pub struct Box[T] { pub: value T }\n' +
		'pub struct Pair[A, B] { left A\n right B }\n' +
		'pub type Pick[T] = Some(T) | Empty\n' +
		'pub fn unbox[T](box Box[T]) T { return box.value }\n' +
		'pub fn peel[A, B](p Pair[Box[A], Box[B]]) B { return B{} }\n' +
		'pub fn choose[T](a, b T) T { return a }'
	content := 'import lib as model\nfn run(b model.Box[model.Point], ' +
		'pair model.Pair[model.Box[model.Point], model.Box[model.Other]], ' +
		'p model.Pick[model.Other], choices []model.Pick[model.Point], ' +
		'a model.Point, z model.Other) {\n' +
		'first := model.unbox(b)\nuse(first.x)\nuse(b.value.x)\n' +
		'inner := model.peel(pair)\nuse(inner.y)\n' +
		'next := model.choose[model.Other](z, z)\nuse(next.y)\n' +
		'bad := model.choose(a, z)\nuse(bad.x)\n' +
		'match p { model.Pick.Some(v) { use(v.y) } else {} }\n' +
		'match choices { model.Pick.Some(u) { use(u.x) } else {} }\n' +
		'match p { model.Pick[model.Point].Some(w) { use(w.x) } else {} } }'
	mut store := &Store{}
	caller := store.open('untitled:generics', 1, content)!
	lib := store.set_disk('file:///types.v', library)!
	mut files := Files.new(store)
	view := store.view(caller)!
	app := Module[Source]{'app', [files.source(view)!]}
	dep := Module[Source]{'lib', [files.source(store.view(lib)!)!]}
	mut before := Project.new(view.revision, [app, dep], none)!
	expected := {
		'first.x': 'Point {'
		'value.x': 'Point {'
		'inner.y': 'Other {'
		'next.y':  'Other {'
		'v.y':     'Other {'
	}
	for query, name in expected {
		link := before.type_definition(caller, content.index(query)?)?
		assert link.target.symbol.owner.file == lib
		assert link.target.selection.start == library.index(name)?
	}
	for query in ['bad.x', 'w.x', 'u.x'] {
		point := content.index(query)? + query.last_index('.')? + 1
		assert before.definition(caller, point) == none
	}
	point := content.index('inner.y')?
	revised := library.replace('Box[A], Box[B]', 'Box[B], Box[A]')
	store.set_disk('file:///types.v', revised)!
	input := files.source(store.view(lib)!)!
	mut after := before.refresh(input.view.revision, [input])!
	current := after.type_definition(caller, point)?.target.selection
	previous := before.type_definition(caller, point)?.target.selection
	assert current.start == revised.index('Point {')?
	assert previous.start == library.index('Other {')?
	input_source := before.source(caller)?
	member := point + 'inner.'.len
	selector := input_source.completion(member, files.Control)?
	assert selector.complete(before, 8)!.candidates.map(it.name) == ['y']
	assert selector.complete(after, 8)!.candidates.map(it.name) == ['x']
	store.change(view.uri, 2, [Edit{ text: content + '\n' }], .utf16)!
	edited := files.source(store.view(caller)!)!
	latest := after.refresh(edited.view.revision, [edited])!
	if _ := selector.complete(latest, 8) {
		assert false
	} else {
		assert err.msg() == 'completion document has changed'
	}
}

fn test_enum_shorthand_uses_the_nearest_verified_context() {
	content := 'enum Tone { red blue }\nenum Light { red green }\n' +
		'struct Brush { tone ?Tone }\nfn blend[T](a T, b T) T { return a }\n' +
		'fn maybe(t ?Tone) !Tone { return .blue }\n' +
		'fn paint(mut t Tone, light Light) Tone {\n' +
		't = .blue\n brush := Brush{tone: .red}\n' +
		'mut local := Light.red\n local = .green\n maybe(.blue) or {}\n' +
		'if light == .green { blend(t, .red) }\n' +
		'match light { .red, .green {} else {} }\n' +
		'f := fn () ?Light { return .green }\n' +
		'use(.blue)\nreturn .red }\n' +
		'fn unknown(t ?Tone) { match t { .blue {} else {} } }'
	mut snapshot, id := ProjectModel.single(content)!
	expected := {
		'.blue\n brush': 'blue }'
		'.red}\n':       'red blue'
		'.blue }':       'blue }'
		'.green\n':      'green }'
		'.blue) or':     'blue }'
		'.green {':      'green }'
		'.red) }':       'red blue'
		'.red,':         'red green'
		'.green {}':     'green }'
		'.green }\n':    'green }'
		'.red }':        'red blue'
	}
	for spelling, declaration in expected {
		point := content.index(spelling)? + 1
		link := snapshot.definition(id, point) or { panic(spelling) }
		selection := link.target.selection
		assert selection.start == content.index(declaration)?, spelling
	}
	for marker in ['use(.blue)', '.blue {}'] {
		point := content.index(marker)? + marker.index('.')? + 1
		assert snapshot.definition(id, point) == none
	}
}

fn test_call_evidence_and_receiver_patterns_produce_concrete_types() {
	content := [
		'struct Point { x int }',
		'struct Box[T] { value T }',
		'fn origin() Point { return Point{} }',
		'fn id[T](x T) T { return x }',
		'fn (b Box[R]) get() R { return b.value }',
		'fn (b Box[[]R]) pick[U](v U) U { return v }',
		'fn (b Box[Point]) single() Point { return b.value }',
		'type Number = int | f64',
		'fn (b Box[R]) numeric[R Number]() R { return b.value }',
		'fn run(box Box[[]Point], rows []Point) {',
		'callee := id(origin())',
		'field := id(callee.x)',
		'element := id(box.get()[0])',
		'nested := box.pick(id(rows[0]))',
		'explicit := box.pick[string]("text")',
		'list := id([origin(), rows[0]])',
		'total := id(field + callee.x)',
		'small := id(u8(7))',
		'named := id(u8(value: 7))',
		'extra := id(u8(7, value: 8))',
		'negative := id(-1.5)',
		'valid := Box[int]{}.numeric()',
		'mixed := id([origin(), 1])',
		'unsupported := id(callee + callee)',
		'}',
	].join('\n')
	model, file := ProjectModel.single(content)!
	hints := model.inlay_hints(file, Span{0, content.len})!
	mut labels := map[int]string{}
	for hint in hints {
		if hint is InferredType { labels[hint.offset] = hint.label }
	}
	expected := {
		'callee':   'Point'
		'field':    'int'
		'element':  'Point'
		'nested':   'Point'
		'explicit': 'string'
		'list':     '[]Point'
		'total':    'int'
		'small':    'u8'
		'negative': 'f64'
		'valid':    'int'
	}
	for name, typ in expected {
		offset := content.index(name + ' :=')? + name.len
		assert labels[offset] == typ, name
		window := Span{offset, offset + 1}
		point := model.inlay_hints(file, window)!
		assert point.len == 1 && point[0].label == typ, name
		before := Span{offset - 1, offset}
		assert model.inlay_hints(file, before)!.len == 0
	}
	source := model.source(file)?
	member := content.index('box.pick')? + 'box.'.len
	selector := source.completion(member, model.world.control)?
	source_box := content.index('return b.value')? + 'return b.'.len
	field := model.definition(file, source_box)?.target.selection
	assert field.start == content.index('value T')?
	names := selector.complete(model, 8)!.candidates.map(it.name)
	assert names == ['get', 'pick', 'value']
	for name in ['mixed', 'unsupported', 'named', 'extra'] {
		offset := content.index(name + ' :=')? + name.len
		assert offset !in labels, name
	}
}

fn test_promoted_methods_and_partially_known_receivers() {
	content := [
		'struct Result { value int }',
		'struct Base {}',
		'fn (base Base) result() Result { return Result{} }',
		'struct Box[T] { Base }',
		'struct Pair[A, B] {}',
		'enum Key { first }',
		'fn (p Pair[T, U]) pick() Result { return Result{} }',
		'fn (p Pair[map[string]int, string]) pick() Base { return Base{} }',
		'fn run(box Box[int], a Pair[map[int]int, int],',
		'b Pair[map[int]int, string], c Pair[map[Key]int, string]) {',
		'x := box.result()\nuse(x.value)',
		'y := a.pick()\nuse(y.value)',
		'z := b.pick()\nuse(z.value)',
		'u := c.pick()\nuse(u.value)',
		'}',
	].join('\n')
	model, file := ProjectModel.single(content)!
	target := content.index('value int')?
	for name in ['x.value', 'y.value', 'z.value'] {
		point := content.index(name)? + 2
		link := model.definition(file, point)?
		assert link.target.selection.start == target
	}
	unknown := content.index('u.value')? + 2
	assert model.definition(file, unknown) == none
}

fn test_constraints_follow_the_dependency_snapshot() {
	library := [
		'pub struct Point { pub: x int }',
		'pub struct Other { pub: name string }',
		'pub type Choice = Point | int',
		'pub interface Named { x int }',
		'pub struct Chosen[T Choice] { pub: entry T }',
		'pub struct Child { Point }',
		'pub fn base[T Point](v T) T { return v }',
		'pub fn choose[T Choice](v T) T { return v }',
		'pub fn named[T Named](v T) T { use(v.x)\nreturn v }',
	].join('\n')
	content := [
		'import lib',
		'fn run(p lib.Point, other lib.Other) {',
		'a := lib.choose(p)\nuse(a.x)',
		'b := lib.named[lib.Point](p)\nuse(b.x)',
		'c := lib.choose[lib.Other](other)\nuse(c.name)',
		'd := lib.named(other)\nuse(d.name)',
		'e := lib.Chosen[lib.Point]{}.entry\nuse(e.x)',
		'f := lib.Chosen[lib.Other]{}.entry\nuse(f.name)',
		'g := lib.base(lib.Child{})\nuse(g.x)',
		'}',
	].join('\n')
	mut store := &Store{}
	caller := store.open('untitled:bounds', 1, content)!
	lib := store.set_disk('file:///bound.v', library)!
	mut files := Files.new(store)
	view := store.view(caller)!
	app := Module[Source]{'app', [files.source(view)!]}
	dep := Module[Source]{'lib', [files.source(store.view(lib)!)!]}
	before := Project.new(view.revision, [app, dep], none)!
	constraints := {
		'Chosen[T Choice]': 'Choice ='
		'named[T Named]':   'Named {'
	}
	for marker, declaration in constraints {
		at := library.index(marker)? + marker.index(' ')? + 1
		bound := before.definition(lib, at)?.target.selection
		assert bound.start == library.index(declaration)?
	}
	offset := library.index('use(v.x)')? + 'use(v.'.len
	contract := before.definition(lib, offset)?.target.selection
	assert contract.start == library.last_index('x int')?
	revised := library.replace('= Point |', '= Other |')
	updated := revised.replace('Named { x int', 'Named { name string')
	store.set_disk('file:///bound.v', updated)!
	source := files.source(store.view(lib)!)!
	after := before.refresh(source.view.revision, [source])!
	for name in ['a.x', 'b.x', 'c.name', 'd.name', 'e.x', 'f.name'] {
		point := content.index(name)? + 2
		accepts_point := name.ends_with('.x')
		assert (before.definition(caller, point) != none) == accepts_point
		assert (after.definition(caller, point) != none) != accepts_point
	}
	embedded := content.index('g.x')? + 2
	assert before.definition(caller, embedded)?.target.symbol.owner.file == lib
	assert after.definition(caller, embedded)?.target.symbol.owner.file == lib
	assert before.definition(lib, offset)?.target.selection == contract
}

fn test_interface_constraints_verify_inherited_signatures() {
	source := [
		'interface Reader { read(int) string }',
		'interface Device { Reader\n label string\nmut:\n reset() }',
		'struct Port { label string }',
		'fn (p Port) read(n int) string { return p.label }',
		'fn (mut p Port) reset() {}',
		'struct Wrapped { Port }',
		'struct Wrong { Port }',
		'fn (w Wrong) read(n i64) string { return "" }',
		'struct NoValue { Port }',
		'fn (x NoValue) read(n int) {}',
		'struct Changes { Port }',
		'fn (mut c Changes) read(n int) string { return "" }',
		'fn use[T Device](d T) T { return d }',
		'fn read_one[T Reader](r T) T { return r }',
		'fn forward[T Device](d T) { via := read_one(d) }',
		'fn test(p Port, w Wrapped, x Wrong, v NoValue, c Changes) {',
		'valid := use(p)',
		'nested := use(w)',
		'param := use(x)',
		'absent := use(v)',
		'receiver := use(c)',
		'}',
	].join('\n')
	model, file := ProjectModel.single(source)!
	hints := model.inlay_hints(file, Span{0, source.len})!
	mut labels := map[int]string{}
	for hint in hints {
		if hint is InferredType { labels[hint.offset] = hint.label }
	}
	expected := {
		'valid':  'Port'
		'nested': 'Wrapped'
		'via':    'T'
	}
	for name, label in expected {
		end := source.index(name + ' :=')? + name.len
		assert labels[end] == label, name
	}
	for name in ['param', 'absent', 'receiver'] {
		end := source.index(name + ' :=')? + name.len
		assert end !in labels, name
	}
}

fn (q ImplementationQuery) offsets(snapshot &Project) ![]int {
	mut offsets := []int{}
	for id in snapshot.implementations(q)! {
		symbol := id.symbol()
		hit := snapshot.declared(symbol) or { return error('stale target') }
		offsets << hit.selection.start
	}
	return offsets
}

fn test_interface_signatures_preserve_modes_arity_and_type_arguments() {
	content := [
		'struct Point { value int }',
		'interface Source[T] { read() T }',
		'interface Action { apply(mut rows []int, n int) ! }',
		'struct Good {}',
		'fn (g Good) read() Point { return Point{} }',
		'fn (g Good) apply(mut rows []int, n int) ! {}',
		'struct ByValue { Good }',
		'fn (v ByValue) apply(rows []int, n int) ! {}',
		'struct Optional { Good }',
		'fn (v Optional) apply(mut rows []int, n int) ? {}',
		'struct Extra { Good }',
		'fn (v Extra) apply(mut rows []int, n int, cb fn()) ! {}',
		'struct Wrong {}',
		'fn (v Wrong) read() string { return "" }',
		'fn limited[T Source[Point]](v T) T { return v }',
		'fn run(s Source[Point], good Good, wrong Wrong) {',
		'first := s.read()\nuse(first.value)',
		'second := limited(good).read()\nuse(second.value)',
		'bad := limited(wrong).read()\nuse(bad.value)',
		'}',
	].join('\n')
	model, file := ProjectModel.single(content)!
	method := content.index('apply(mut')?
	query := model.implementation_at(file, method)?
	implementations := query.offsets(model)!
	expected := content.index('fn (g Good) apply')? + 'fn (g Good) '.len
	assert implementations == [expected]
	for use in ['first.value', 'second.value'] {
		member := content.index(use)? + use.index('.')? + 1
		link := model.definition(file, member)?
		assert link.target.selection.start == content.index('value int')?
	}
	bad := content.index('bad.value')? + 'bad.'.len
	assert model.definition(file, bad) == none
}

fn test_grouped_interface_fields_and_promoted_interface_methods() {
	content := [
		'interface Reader { read() int }',
		'interface PairReader { Reader\n left, right int }',
		'struct Proxy { Reader }',
		'struct Pair { left, right int }',
		'fn (p Pair) read() int { return p.left }',
		'struct Partial { left int }',
		'fn (p Partial) read() int { return p.left }',
	].join('\n')
	snapshot, file := ProjectModel.single(content)!
	root := snapshot.implementation_at(file, content.index('PairReader')?)?
	pairs := root.offsets(snapshot)!
	assert pairs == [content.index('Pair {')?]
	method := snapshot.implementation_at(file, content.index('read()')?)?
	targets := method.offsets(snapshot)!
	signature := 'read() int {'
	expected := [content.index(signature)?, content.last_index(signature)?]
	assert targets == expected
}

fn test_interface_fields_preserve_keyword_spelling() {
	content := [
		'interface Plain { type int }',
		'interface Escaped { @type int }',
		'struct First { type int }',
		'struct Second { @type int }',
	].join('\n')
	model, file := ProjectModel.single(content)!
	expected := {
		'Plain':   'First'
		'Escaped': 'Second'
	}
	for name, target in expected {
		point := content.index(name)?
		query := model.implementation_at(file, point)?
		assert query.offsets(model)! == [content.index(target)?], name
	}
}

fn test_interface_relationships_follow_snapshot_and_signature_edits() {
	api := 'interface Lens { focus() int }'
	source := 'struct Camera {}\nfn (c Camera) focus() int { return 1 }'
	mut store := &Store{}
	declaration := store.open('untitled:api', 1, api)!
	concrete := store.open('untitled:camera', 1, source)!
	mut files := Files.new(store)
	view := store.view(declaration)!
	inputs := [files.source(view)!, files.source(store.view(concrete)!)!]
	before := Project.new(view.revision, [Module[Source]{'app', inputs}], none)!
	point := api.index('Lens')?
	old := before.hierarchy_type(declaration, point)?
	camera := before.hierarchy_type(concrete, source.index('Camera')?)?
	assert old.related(.subtypes)! == [camera.symbol.owner]
	updated := source.replace('(c Camera)', '(mut c Camera)')
	store.change('untitled:camera', 2, [Edit{ text: updated }], .utf16)!
	current := files.source(store.view(concrete)!)!
	after := before.refresh(current.view.revision, [current])!
	query := before.implementation_at(declaration, point)?
	assert query.offsets(after)!.len == 0
	assert old.related(.subtypes)! == [camera.symbol.owner]
	assert query.offsets(before)!.len == 1
}
