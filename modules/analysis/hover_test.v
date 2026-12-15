module analysis

import modules.testkit.semantic { ProjectModel }
import modules.project { Module }
import modules.vfs { FileId, Store }

fn test_hover_projects_declarations_with_members_and_function_signatures() {
	content := '// Identity.\n@[inline]\n' +
		'pub fn identity[T](x T) T { return x }\n' +
		'// Box docs.\npub struct Box[T] {\n// Payload.\nvalue T\n}\n' +
		'type Alias = Box[int]\nconst size = 3\n' +
		'enum Color { red }\ninterface Reader { read() int }\n' +
		'fn (x Box[T]) get[T]() T { return x.value }\n' +
		'fn C.poll() int\nstruct C.pollfd {}'
	model, file := ProjectModel.single(content)!
	expected := {
		'identity[T]': 'pub fn identity[T](x T) T'
		'Box[T] {':    'pub struct Box[T] {\n// Payload.\nvalue T\n}'
		'value T':     'value T'
		'Alias =':     'type Alias = Box[int]'
		'size =':      'const size = 3'
		'Color {':     'enum Color { red }'
		'red }':       'red'
		'Reader {':    'interface Reader { read() int }'
		'read()':      'read() int'
		'get[T]':      'fn (x Box[T]) get[T]() T'
		'C.poll()':    'fn C.poll() int'
		'pollfd':      'struct C.pollfd {}'
	}
	for query, signature in expected {
		hover := model.hover(file, content.index(query)?)?
		assert hover.signature == signature, query
	}
	docs := {
		'identity[T]': 'Identity.'
		'Box[T] {':    'Box docs.'
		'value T':     'Payload.'
	}
	for query, documentation in docs {
		hover := model.hover(file, content.index(query)?)?
		assert hover.doc_lines().join('\n') == documentation, query
	}
	assert model.hover(file, -1) == none
	assert model.hover(file, content.len) == none
	assert model.hover(FileId(999), 0) == none
}

fn test_hover_locals_generics_shadowing_and_captures_use_resolved_identity() {
	content := 'fn f[T](mut x T) T {\n' +
		'local := x\n{ x := 1\nuse(x) }\n' +
		'cb := fn [x] [U](y U) { use(x)\nuse(y)\ny as U }\n' +
		'other := fn () { use(x) }\nreturn local as T }'
	model, file := ProjectModel.single(content)!
	expected := {
		'T](mut':     'type parameter T'
		'T }':        'type parameter T'
		'x T':        'parameter mut x T'
		'x\n{':       'parameter mut x T'
		'x) }\ncb':   'variable x int'
		'x] [U]':     'parameter mut x T'
		'x)\nuse(y)': 'parameter mut x T'
		'y)\ny as':   'parameter y U'
		'U }':        'type parameter U'
		'local as':   'variable local T'
	}
	for query, signature in expected {
		hover := model.hover(file, content.index(query)?)?
		assert hover.signature == signature, query
		assert hover.doc_lines().len == 0
	}
	assert model.hover(file, content.index('x) }\nreturn')?) == none
}

fn test_hover_documentation_obeys_trivia_boundaries_and_preserves_markdown() {
	content := '// Detached.\n\nfn detached() {}\n' +
		'fn preceding() {} // Trailing.\nfn trailing() {}\n' +
		'/* Block\n// Not a line comment. */\nfn block() {}\n' +
		'// First.\r\n//\r\n//     code\r\n// 中😀 **bold**\r\n' +
		'fn documented() {}\n'
	model, file := ProjectModel.single(content)!
	for query in ['detached()', 'trailing()', 'block()'] {
		hover := model.hover(file, content.index(query)?)?
		assert hover.doc_lines().len == 0
	}
	hover := model.hover(file, content.index('documented()')?)?
	assert hover.doc_lines().join('\n') == 'First.\n\n    code\n中😀 **bold**'

	endings := {
		'//':                 ''
		'// ':                ''
		'//  ':               ' '
		'//text\n//':         'text\n'
		'//text\r\n\t//':     'text\n'
		'//\n  //\n\t// end': '\n\nend'
	}
	for comments, expected in endings {
		source := comments + '\nfn target() {}'
		snapshot, id := ProjectModel.single(source)!
		last := snapshot.hover(id, source.index('target')?)?
		assert last.doc_lines().join('\n') == expected, comments
	}
}

fn test_hover_uses_frozen_dependency_documentation_and_signature() {
	mut store := &Store{}
	lib := store.set_disk('file:///hover-lib.v',
		'// Old.\npub fn read() int { return 1 }')!
	content := 'import lib as api\nfn f() { api.read() }'
	app := store.open('untitled:hover', 1, content)!
	mut lr := analysis.Files.new(store)
	mut ar := analysis.Files.new(store)
	dependency := store.view(lib)!
	library := lr.source(dependency)!
	client := ar.source(store.view(app)!)!
	app_module := Module[Source]{'app', [client]}
	lib_module := Module[Source]{'lib', [library]}
	inputs := [app_module, lib_module]
	before := Project.new(client.view.revision, inputs, none)!
	offset := content.index('read()')?
	old := before.hover(app, offset)?
	store.set_disk('file:///hover-lib.v',
		'// New.\npub fn read() string { return "new" }')!
	changed := store.view(lib)!
	updated := lr.source(changed)!
	reused := ar.source(store.view(app)!)!
	updated_app := Module[Source]{'app', [reused]}
	updated_lib := Module[Source]{'lib', [updated]}
	current := [updated_app, updated_lib]
	after := Project.new(reused.view.revision, current, none)!
	assert after.hover(app, offset)?.signature == 'pub fn read() string'
	assert after.hover(app, offset)?.doc_lines() == ['New.']
	assert old.signature == 'pub fn read() int'
	assert old.doc_lines() == ['Old.']
	assert before.hover(app, offset)?.doc_lines() == ['Old.']
	assert old.range == before.definition(app, offset)?.source
}

fn test_hover_parameters_keep_grouping_and_ignore_discarded_names() {
	content := 'fn f(_, a, b int, @type string) { use(a)\nuse(b)\nuse(@type) }'
	model, file := ProjectModel.single(content)!
	for query in ['a)', 'b)'] {
		hover := model.hover(file, content.index(query)?)?
		assert hover.signature == 'parameter _, a, b int'
	}
	escaped := model.hover(file, content.index('@type)')?)?
	assert escaped.signature == 'parameter @type string'
	assert model.hover(file, content.index('_')?) == none
}

fn test_hover_members_use_actual_declarations_and_preserve_aliases() {
	content := '// Base.\nstruct Base {\n// Value.\nvalue int\n}\n' +
		'// Method.\nfn (b Base) read() int { return b.value }\n' +
		'// Alias.\ntype Alias = Base\nstruct Box { Base }\n' +
		'fn f(x Box, y Alias) { x.value\nx.read()\nx.Base\ny.value }'
	model, file := ProjectModel.single(content)!
	expected := {
		'value\nx':  'value int'
		'read()\nx': 'fn (b Base) read() int'
		'Base\ny':   'Base'
		'Alias)':    'type Alias = Base'
	}
	for query, signature in expected {
		hover := model.hover(file, content.index(query)?)?
		assert hover.signature == signature
	}
	field := model.hover(file, content.last_index('value')?)?
	assert field.doc_lines() == ['Value.']
	method := model.hover(file, content.last_index('read')?)?
	assert method.doc_lines() == ['Method.']
}

fn test_hover_body_lookup_uses_identity_instead_of_overlapping_owner_ranges() {
	content := 'fn f[T](value struct {\n' +
		'cb fn(T) T = fn (p T) T { return p }\n' +
		'}) { use(value) }\n' +
		'__global cb = fn recovered int) { local := 1\nuse(local) }'
	model, file := ProjectModel.single(content)!
	parameter := model.hover(file, content.index('p }')?)?
	assert parameter.signature == 'parameter p T'
	outer := model.hover(file, content.index('value)')?)?
	assert outer.signature.starts_with('parameter value struct {')
	local := model.hover(file, content.last_index('local')?)?
	assert local.signature == 'variable local int'
}
