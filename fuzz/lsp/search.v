module main

import json2
import modules.lsp { HierarchyItem, OutgoingCall }
import modules.rpc { Payload }
import modules.project { BuildConfig, Discovery }
import modules.testkit.io { Memory }
import modules.testkit.protocol { Client, DocumentMethod }
import rand

fn Campaign.module_tests() ! {
	enc := rand.element(position_encodings)!
	system := rand.element(['windows', 'linux'])!
	name := 'call_${rand.u32()}'
	visibility := rand.element(['', 'pub '])!
	unused := '${visibility}fn spare() {}'
	source := 'module app\n${unused}\n${visibility}fn ${name}() {}'
	test := 'module app\nfn test_run() { ${name}() }'
	owner := rand.element(['/app', '/app/code/nested'])!
	decl := enc.locate('file://${owner}/source.v', source, name)!
	manifest := "Module { subdirs: ['code', 'spec'] }"
	files := {
		'/app/v.mod':                  manifest
		owner + '/source.v':           source
		'/app/code/other/v.mod':       'Module {}'
		'/app/code/other/use_test.v':  test
		'/app/spec/os_linux_test.v':   test
		'/app/spec/os_windows_test.v': test
	}
	cfg := BuildConfig.from_platform(system, 'amd64')!
	fs := Memory.from_files(files)
	env := Discovery{ fs: fs, config: cfg }
	base := rand.element(['/app', owner])!
	root := if rand.intn(2)! == 0 { 'file://' + base } else { none }
	mut c := Client.start(enc.wire, root: root, source: env)!
	c.open(decl.uri, 1, source)!
	use := enc.locate('file:///app/spec/os_${system}_test.v', test, name)!
	refs := NavigationCheck.references
	miss := enc.locate(decl.uri, source, 'spare')!
	refs.verify(mut c, miss, [miss])!
	refs.verify(mut c, decl, [decl, use])!
	other := enc.locate('file:///app/code/extra_test.v', test, name)!
	c.open(other.uri, 1, test)!
	refs.verify(mut c, decl, [decl, use, other])!
	c.change(other.uri, 2, 'module app')!
	refs.verify(mut c, decl, [decl, use])!
}

fn Campaign.shadowed_imports() ! {
	enc := rand.element(position_encodings)!
	name := 'run_${rand.u32()}'
	call := 'api.${name}()'
	use := 'module main\nimport api\nfn test_use() { ${call} }'
	api := 'module api\npub fn ${name}() {}'
	dir := rand.element(['nested', 'deep/nested'])!
	sub := '/app/${dir}'
	joined := rand.intn(2)! == 0
	path := if joined { 'tests/inner_test.v' } else { 'inner_test.v' }
	test := sub + '/' + path
	mut files := {
		'/app/v.mod':       'Module {}'
		'/app/api/lib.v':   api
		'/app/main_test.v': use
		sub + '/api/lib.v': api
		test:               use
	}
	if joined {
		files[sub + '/v.mod'] = "Module { subdirs: ['tests'] }"
		files[sub + '/main.v'] = 'module main'
		files[sub + '/tests/api/v.mod'] = 'Module {}'
		files[sub + '/tests/api/lib.v'] = api
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	outer := enc.locate('file:///app/api/lib.v', api, name)!
	inner := enc.locate('file://${sub}/api/lib.v', api, name)!
	c.open(outer.uri, 1, api)!
	c.open(inner.uri, 1, api)!
	first := enc.locate('file:///app/main_test.v', use, name)!
	second := enc.locate('file://' + test, use, name)!
	refs := NavigationCheck.references
	if rand.intn(2)! == 0 { refs.verify(mut c, outer, [outer, first])! }
	refs.verify(mut c, inner, [inner, second])!
	refs.verify(mut c, outer, [outer, first])!
}

fn Campaign.generic_hierarchy() ! {
	enc := rand.element(position_encodings)!
	method := 'act_${rand.u32()}'
	visit := 'pub fn visit[T](x T) { x.${method}() }'
	link := 'pub fn relay[T](x T) { visit(x) }'
	role := 'pub interface Role { ${method}() }'
	lib := 'module engine\n${role}\n${visit}\n${link}'
	impl := 'pub fn (w Worker) ${method}() {}'
	test := 'fn test_call() { engine.relay(Worker{}) }'
	imports := 'module main\nimport engine'
	user := '${imports}\nstruct Worker {}\n${impl}\n${test}'
	path := rand.element(['use_test.v', 'spec/relay_test.v'])!
	files := {
		'/app/v.mod':        'Module {}'
		'/app/engine/api.v': lib
		'/app/' + path:      user
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	uri := 'file:///app/engine/api.v'
	c.open(uri, 1, lib)!
	site := enc.locate(uri, lib, 'visit')!
	prepare := DocumentMethod{ name: 'prepareCallHierarchy' }
	reply := prepare.at(mut c.session, uri, site.range.start)
	items := (reply.outcome as Payload).decode[[]HierarchyItem]()!
	params := json2.encode({
		'item': items[0]
	})
	role_site := enc.locate(uri, lib, 'Role')!
	worker := enc.locate('file:///app/' + path, user, 'Worker')!
	action := 'callHierarchy/outgoingCalls'
	lookup := NavigationCheck.implementation
	for warm in [false, true] {
		if warm { lookup.verify(mut c, role_site, [worker])! }
		calls := c.result[[]OutgoingCall](action, params)!
		assert calls.map(it.to.name) == [method], lib
		assert calls[0].to.uri == worker.uri
	}
}

fn Campaign.test_specializations() ! {
	enc := rand.element(position_encodings)!
	name := 'call_${rand.u32()}'
	kind := rand.element(['Worker', '[]Worker'])!
	route := 'pub fn run[T](x T) { x.${name}() }'
	api := 'module engine\n${route}'
	header := 'module model\nimport engine'
	call := 'engine.run(${kind}{})'
	decl := '${header}\nstruct Worker {}\nfn run() { ${call} }'
	method := 'pub fn (w ${kind}) ${name}() {}'
	test := '${header}\n${method}\nfn test_run() { ${call} }'
	files := {
		'/app/v.mod':          'Module {}'
		'/app/engine/api.v':   api
		'/app/model/model.v':  decl
		'/app/model/a_test.v': test
		'/app/model/b_test.v': test
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	site := enc.locate('file:///app/engine/api.v', api, name)!
	a := enc.locate('file:///app/model/a_test.v', test, name)!
	b := enc.locate('file:///app/model/b_test.v', test, name)!
	c.open(site.uri, 1, api)!
	if rand.intn(2)! == 0 { c.open(b.uri, 1, test)! }
	find := NavigationCheck.definition
	both := [a, b]
	find.verify(mut c, site, both)!
	c.open(a.uri, 1, test)!
	c.change(a.uri, 2, test.replace(name, 'other'))!
	find.verify(mut c, site, [b])!
	c.change(a.uri, 3, test)!
	find.verify(mut c, site, both)!
}

fn Campaign.test_edits() ! {
	enc := rand.element(position_encodings)!
	name := 'call_${rand.u32()}'
	alpha := 'module alpha\npub fn ${name}() {}'
	beta := 'module beta\npub fn other() {}'
	file := '/app/spec/both_test.v'
	header := 'module main\nimport alpha\nimport beta'
	test := '${header}\nfn test_all() { beta.other() }'
	changed := test.replace(' }', '\nalpha.${name}() }')
	files := {
		'/app/v.mod':     'Module {}'
		'/app/alpha/a.v': alpha
		'/app/beta/b.v':  beta
		file:             test
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	a := enc.locate('file:///app/alpha/a.v', alpha, name)!
	b := enc.locate('file:///app/beta/b.v', beta, 'other')!
	stable := enc.locate('file://' + file, test, 'other')!
	added := enc.locate(stable.uri, changed, name)!
	c.open(a.uri, 1, alpha)!
	c.open(b.uri, 1, beta)!
	c.open(stable.uri, 1, test)!
	refs := NavigationCheck.references
	always := [b, stable]
	if rand.intn(2)! == 0 { refs.verify(mut c, a, [a])! }
	refs.verify(mut c, b, always)!
	refs.verify(mut c, a, [a])!
	c.change(stable.uri, 2, changed)!
	refs.verify(mut c, a, [a, added])!
	refs.verify(mut c, b, always)!
	c.change(stable.uri, 3, test)!
	refs.verify(mut c, b, always)!
	refs.verify(mut c, a, [a])!
}

fn Campaign.detached_providers() ! {
	enc := rand.element(position_encodings)!
	name := 'run_${rand.u32()}'
	spec := 'module api\npub interface Task { ${name}() }'
	local := 'struct Worker {}\nfn (w Worker) ${name}() {}'
	body := 'module main\nimport app.api\nfn use(t api.Task) {}\n${local}'
	home := 'module main\nimport api\nfn use(t api.Task) {}\n${local}'
	files := {
		'/app/v.mod':     'Module {}'
		'/app/api/job.v': spec
		'/app/main.v':    home
		'/one/task.v':    body
		'/two/task.v':    body
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	api := enc.locate('file:///app/api/job.v', spec, 'Task')!
	base := enc.locate('file:///app/main.v', home, 'Worker')!
	c.open(api.uri, 1, spec)!
	for dir in ['one', 'two'] { c.open('file:///${dir}/task.v', 1, body)! }
	impl := NavigationCheck.implementation
	refs := NavigationCheck.references
	use := enc.locate(base.uri, home, 'Task')!
	common := [api, use]
	if rand.intn(2)! == 0 { impl.verify(mut c, api, [base])! }
	for dir in ['one', 'two', 'one'] {
		uri := 'file:///${dir}/task.v'
		point := enc.locate(uri, body, 'Task')!
		extra := enc.locate(uri, body, 'Worker')!
		impl.verify(mut c, point, [base, extra])!
		refs.verify(mut c, point, [api, use, point])!
		impl.verify(mut c, api, [base])!
		refs.verify(mut c, api, common)!
	}
}

fn Campaign.receiver_values() ! {
	enc := rand.element(position_encodings)!
	name := 'read_${rand.u32()}'
	method := 'fn (x Item) ${name}() int { return 1 }'
	api := 'module main\ninterface Reader { ${name}() int }'
	source := '${api}\nstruct Item { code int }\n${method}'
	consumer := [
		'module main',
		'interface Input { code int }',
		'interface Meter { ${name}() int }',
		'interface Task { visit()\nskip() }',
		'struct Empty { code int }',
		'struct Holder { item Input }',
		'struct Outer[T] { inner T }',
		'struct Tagged[T] { item Input\nkey T }',
		'fn read(v Tagged[int]) { if v.item is Reader {} }',
		'const alias = read',
		'fn make(x Input) Holder { return Holder{x} }',
		'fn wrap[T](v T) Outer[T] { return Outer[T]{v} }',
		'fn run(t Task) { t.visit() }',
		'fn ignore(t Task) { println(t) }',
		'type Action = fn (h Holder)',
		'fn pick[T](h Holder) {',
		'  $if T is int { h.visit() } $else { h.skip() }',
		'}',
		'const choose = pick[int]',
		'const methods = [Holder.skip, Holder.visit]!',
		'const invoke = methods[1]',
		'fn avoid(h Holder) { h.skip() }',
		'const primary = 0x01',
		"const yes = 'yes'",
		"const no = 'no'",
		'const actions = map[string]Action{yes: choose\nno: avoid}',
		'const steps = [avoid, choose]!',
		'const indexed = map[int]Action{0x1: choose\n2: avoid}',
		'const handlers = map[string]Action{"run": choose}',
		'fn relay(h Holder, key string) {',
		'  f := handlers[key] or { return }',
		'  f(h)',
		'}',
		'fn (v Holder) visit() { if v.item is Reader {} }',
		'fn (v Holder) skip() { if v.item is Meter {} }',
	]
	indices := ['1', '0x1', '0b1', '0o1', '0x0_1', '(1)', 'primary']
	key := rand.element(indices)!
	word := rand.element(['yes', '"yes"', r"'y\x65s'"])!
	calls := [
		'run(v)',
		'v.visit()',
		'choose(v)',
		'invoke(v)',
		'fn_ref := Holder.visit\nfn_ref(v)',
		'bound := v.visit\nbound()',
		'method := methods[${key}]\nmethod(v)',
		'read(Tagged[int]{item: Item{}})',
		'alias(Tagged[int]{item: Item{}})',
		'w := Holder{...v}\nw.visit()',
		'a := Outer[Holder]{v}\nrun(a.inner)',
		'f := actions[${word}] or { return }\nf(v)',
		'f := steps[${key}]\nf(v)',
		'f := indexed[${key}] or { return }\nf(v)',
		r"f := handlers['r\x75n'] or { return }" + '\nf(v)',
		"relay(v, 'run')",
	]
	observe := rand.element(calls)!
	depth := rand.int_in_range(0, 5)!
	calls_to_wrap := 'wrap('.repeat(depth)
	projection := ')'.repeat(depth) + '.inner'.repeat(depth)
	make := calls_to_wrap + 'make(Item{})' + projection
	setup := 'v := ${make}\nignore(v)\nother := Holder{...v item: Empty{}}'
	invoke := 'fn test_use() { ${setup}\nother.skip()\n${observe} }'
	program := consumer.join('\n') + '\n' + invoke
	path := rand.element(['/app/main.v', '/app/run_test.v'])!
	files := {
		'/app/v.mod':  'Module {}'
		'/app/item.v': source
		path:          program
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	uri := 'file:///app/item.v'
	client.open(uri, 1, source)!
	target := enc.locate(uri, source, name)!
	expected := [MethodLens{method, 'implements Reader', [target]}]
	assert MethodLens.read(mut client, uri, source)! == expected, invoke
	incomplete := source.replace('code int', 'code string')
	client.change(uri, 2, incomplete)!
	assert MethodLens.read(mut client, uri, incomplete)!.len == 0
	client.change(uri, 3, source)!
	assert MethodLens.read(mut client, uri, source)! == expected
	idle_call := rand.element([
		'println(v)',
		'bound := v.visit\n_ = bound',
		'read(Tagged[string]{item: Item{}})',
		'alias(Tagged[string]{item: Item{}})',
	])!
	idle := program.replace(observe, idle_call)
	client.open('file://' + path, 1, idle)!
	assert MethodLens.read(mut client, uri, source)!.len == 0, idle
}

fn Campaign.receiver_edits() ! {
	enc := rand.element(position_encodings)!
	name := 'read_${rand.u32()}'
	first := 'fn (x First) ${name}() {}'
	last := 'fn (x Last) ${name}() {}'
	source := [
		'module main',
		'interface Input {}',
		'interface Reader { ${name}() }',
		'struct First {}',
		'struct Last {}',
		first,
		last,
	].join('\n')
	helpers := [
		'module main',
		'struct Box { mut: item Input }',
		'struct Pair { mut: left Box\nright Box }',
		'struct Outer { mut: pair Pair }',
		'struct Embedded { mut: Pair }',
		'fn (b Box) visit() { if b.item is Reader {} }',
		'fn check(x Input) { if x is Reader {} }',
		'fn make() Box { return Box{First{}} }',
		'fn second() Box { return Box{Last{}} }',
		'fn relay(v Box) Box { return v }',
	].join('\n')
	init := rand.element(['make()', 'Box{First{}}'])!
	pair := 'Pair{left: ${init} right: Box{First{}}}'
	storage := {
		'v':           init
		'v.left':      pair
		'v.pair.left': 'Outer{${pair}}'
		'v.Pair.left': 'Embedded{Pair: ${pair}}'
	}
	box := rand.element(storage.keys())!
	value := storage[box]
	other := 'mut tmp := second()'
	swap := '${box}.item, tmp.item = tmp.item, ${box}.item'
	write := '${box}.item = Last{}'
	restore := '${box}.item = First{}'
	branch := 'if true { ${write} }'
	repeat := 'if true { ${restore}\n${write} }'
	early := [
		'${box}.visit()\n${box}.item = Last{}',
		'old := ${box}.item\n${box}.item = Last{}\ncheck(old)',
		'copy := ${box}\n${box}.item = Last{}\ncopy.visit()',
		'${box}.item = ${box}.item\n${box}.visit()',
		'${other}\n${swap}\ntmp.visit()',
		'${branch} else { ${box}.visit() }',
		'if true { ${write}\n${restore} }\n${box}.visit()',
		'if true { ${write}\nreturn }\n${box}.visit()',
		'unused := relay(second())\nrelay(${box}).visit()\n_ = unused',
	]
	late := [
		'${write}\n${box}.visit()',
		'${other}\n${swap}\n${box}.visit()',
		'${branch} else { ${write} }\n${box}.visit()',
		'${repeat} else { ${write} }\n${box}.visit()',
		'${branch} else { return }\n${box}.visit()',
		'{ ${write} }\n${box}.visit()',
		'${box} = Box{Last{}}\n${box}.visit()',
		'${box} = relay(second())\n${box}.visit()',
		'${box}.item = Last{}\ncheck(${box}.item)',
		'if true { ${box}.item = Last{}\n${box}.visit() }',
	]
	before := rand.element(early)!
	after := rand.element(late)!
	prefix := 'module main\nfn test_route() { mut v := ${value}\n'
	body := prefix + before + ' }'
	path := rand.element(['/app/main.v', '/app/use_test.v'])!
	files := {
		'/app/v.mod': 'Module {}'
		'/app/api.v': source
		'/app/box.v': helpers
		path:         body
	}
	mut c := LensWorkspace(files).start(enc, 'linux')!
	uri := 'file:///app/api.v'
	c.open(uri, 1, source)!
	entry := 'file://' + path
	lib := 'file:///app/box.v'
	c.open(lib, 1, helpers)!
	c.open(entry, 1, body)!
	target := enc.locate(uri, source, name)!
	original := MethodLens{first, 'implements Reader', [target]}
	replaced := MethodLens{last, 'implements Reader', [target]}
	assert MethodLens.read(mut c, uri, source)! == [original], body
	change := prefix + after + ' }'
	c.change(entry, 2, change)!
	assert MethodLens.read(mut c, uri, source)! == [replaced], change
	mixed := [
		'${box}.visit()\n${after}',
		'${repeat}\n${box}.visit()',
	]
	either := rand.element(mixed)!
	c.change(entry, 3, prefix + either + ' }')!
	both := [original, replaced]
	assert MethodLens.read(mut c, uri, source)! == both, change
	route := 'module main\nfn test_route() { relay(make()).visit() }'
	c.change(entry, 4, route)!
	assert MethodLens.read(mut c, uri, source)! == [original]
	updated := helpers.replace('Box{First{}}', 'Box{Last{}}')
	c.change(lib, 2, updated)!
	assert MethodLens.read(mut c, uri, source)! == [replaced]
}
