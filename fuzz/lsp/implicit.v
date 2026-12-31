module main

import modules.lsp { Location }
import modules.text { Snapshot }
import rand

struct CallSample {
	declaration string
	use         string
	unrelated   string
}

fn CallSample.operator() !CallSample {
	ordering := {
		'==': '=='
		'!=': '=='
		'<':  '<'
		'<=': '<'
		'>':  '<'
		'>=': '<'
	}
	if rand.intn(2)! == 0 {
		op := rand.element(ordering.keys())!
		symbol := ordering[op]
		decl := 'fn (a Box) «${symbol}» (b Box) bool { return true }'
		use := 'fn run(a Box, b Box) bool { return a «${op}» b }'
		return CallSample{decl, use, 'fn f() { _ := 1 ${op} 2 }'}
	}
	op := rand.element(['+', '-', '*', '/', '%', '**'])!
	decl := 'fn (a Box) «${op}» (b Box) Box { return b }'
	generic := 'fn apply[T](a T) T { return a «${op}» a }\n' +
		'fn run(a Box) { _ := apply(a) }'
	forms := [
		'fn run(mut a Box, b Box) { a «${op}=» b }',
		'fn run(a Box, b Box) { _ := a «${op}» b }',
		'fn run(mut a []Box, b Box) { a[0] «${op}=» b }',
		generic,
	]
	other := 'fn f() { _ := 1 ${op} 2 }'
	return CallSample{decl, rand.element(forms)!, other}
}

fn CallSample.comparison() !CallSample {
	if rand.intn(2)! == 0 { return CallSample.equality() }
	ops := {
		'a «in» values':          '=='
		'a !«in» [b]':            '=='
		'values «==» [a, b]':     '=='
		'values «!=» [a, b]':     '=='
		'values.«contains»(a)':   '=='
		'values.«index»(b)':      '=='
		'values.«last_index»(a)': '=='
		'values.«sorted»()':      '<'
	}
	expr := rand.element(ops.keys())!
	op := ops[expr]
	decl := 'fn (x Box) «${op}» (y Box) bool { return false }'
	use := 'fn run(a Box, b Box, values []Box) { _ = ${expr} }'
	other := 'fn f(v []int) { _ = v.contains(3)\n_ = v.sorted() }'
	return CallSample{decl, use, other}
}

fn CallSample.equality() !CallSample {
	decl := 'fn (x Box) «==» (y Box) bool { return false }'
	types := [
		'[][]Box',
		'[2]Box',
		'map[string]Box',
		'?Box',
		'Record',
		'[]Record',
		'Key[Box]',
		'Rows',
		'Choice',
	]
	typ := rand.element(types)!
	exprs := [
		'a «==» b',
		'a «!=» b',
		'a «in» [b]',
		'[a].«contains»(b)',
	]
	expr := rand.element(exprs)!
	shapes := [
		'struct Record { value Box }',
		'struct Key[T] { item T }',
		'type Rows = []Key[Box]',
		'type Choice = Record | string',
		'fn use(a ${typ}, b ${typ}) bool { return ${expr} }',
	]
	other := [
		'struct Own { item Box }',
		'fn (a Own) == (b Own) bool { return true }',
		'fn f(a Own, b Own) bool { return a == b }',
		'fn g(a []&Box, b []&Box) bool { return a == b }',
	]
	return CallSample{decl, shapes.join('\n'), other.join('\n')}
}

fn CallSample.index() !CallSample {
	read := 'fn (v Box) [] (i int) int { return i }'
	write := 'fn (mut v Box) []= (i int, x int) {}'
	getter := read.replace('[]', '«[]»') + '\n' + write
	setter := read + '\n' + write.replace('[]=', '«[]=»')
	forms := {
		'_ := v«[»0]': getter
		'v«[»0] = 1':  setter
		'v«[»0] += 1': getter
		'v[0«]» += 1': setter
	}
	expr := rand.element(forms.keys())!
	use := 'fn run(mut v Box) { ${expr} }'
	other := 'fn f(mut v []int) { v[0] += 1 }'
	return CallSample{forms[expr], use, other}
}

fn CallSample.iterator() !CallSample {
	decl := 'fn (mut s Box) «next»() ?int { return none }'
	make := 'fn make() Box { return Box{} }'
	optional := 'fn run() { s := ?Box(make())\n' +
		'if s != none { for _ «in» s {} } }'
	forms := [
		'${make}\n${optional}',
		'fn run(mut s Box) { for x «in» s { println(x) } }',
		'fn run(mut s Box) { for _ «in» s {} }',
		'${make}\nfn run() { for _ «in» make() {} }',
	]
	other := 'fn f(a []int) { for x in a { println(x) } }'
	return CallSample{decl, rand.element(forms)!, other}
}

fn CallSample.foreign() !CallSample {
	cases := [
		CallSample{'fn «C.probe»() int', 'C.«probe»()', 'fn probe() {}'},
		CallSample{'const «C.size» int', 'C.«size»', 'const size = 1'},
		CallSample{'__global «C.row» int', 'C.«row»', 'const row = 1'},
	]
	if rand.intn(2)! == 0 {
		call := rand.element(cases)!
		body := 'fn run() { _ := ${call.use} }'
		return CallSample{call.declaration, body, call.unrelated}
	}
	forms := [
		'fn run(v C.«Row») {}',
		'fn run() { _ := C.«Row»{} }',
	]
	kind := rand.element(['struct', 'union'])!
	decl := '${kind} «C.Row» { id int }'
	return CallSample{decl, rand.element(forms)!, 'struct Row {}'}
}

fn CallSample.attribute() !CallSample {
	schema := '@[attribute]\nstruct «Label» { text string }'
	attr := "@[«Label»: 'value']"
	uses := [
		'${attr}\nstruct Entry {}',
		'enum State { pending ${attr} }',
		'struct Row { name string ${attr} }',
		'${attr}\nfn run() {}',
	]
	other := "@[json: 'Label']\nstruct Data {}"
	return CallSample{schema, rand.element(uses)!, other}
}

fn CallSample.flags() !CallSample {
	op := rand.element(['has', 'all', 'set', 'clear', 'toggle'])!
	combine := rand.element(['|', '&', '^'])!
	decl := '@[flag]\nenum Flags { «active»\nother }'
	bits := '.other ${combine} .«active»'
	cases := [
		'fn use(mut s Flags) { s.${op}(.«active») }',
		'fn use() { mut s := Flags.zero()\ns.${op}(.«active») }',
		'fn use(mut s Flags) { s.${op}(${bits}) }',
		'fn use() Flags { return ${bits} }',
		'struct Row { v Flags }\nconst rows = [Row{${bits}}]',
		'const data = {Flags.other: 2\nFlags.«active»: 1}',
	]
	other := 'enum Mode { active }\nfn f(s Mode) { _ := s == .active }'
	return CallSample{decl, rand.element(cases)!, other}
}

fn CallSample.receiver() !CallSample {
	method := 'fn (b Box) «touch»() {}'
	other := 'struct Other {}\nfn (o Other) touch() {}'
	wrapper := 'struct Wrap[T] { v T }\n'
	read := 'a.v.«touch»()'
	next := 'fn (mut a Wrap[T]) next() ?T { ${read}\nreturn none }'
	add := 'fn (a Wrap[T]) + (b Wrap[T]) Wrap[T] { ${read}\nreturn b }'
	index := 'fn (a Wrap[T]) [] (i int) T { ${read}\nreturn a.v }'
	equal := 'fn (a Wrap[T]) == (b Wrap[T]) bool { ${read}\nreturn true }'
	alias := 'type Alias[T] = Wrap[T]'
	branch := 'v := \$if windows { Box{} } \$else { Box{} }'
	table := 'type Table[T] = map[string]T\nfn run(t Table[&Box])'
	slice := 'fn call[T](a []T) { a[0].«touch»() }'
	cases := [
		'${wrapper}${next}\nfn run(mut a Wrap[Box]) { for _ in a {} }',
		'${wrapper}${add}\nfn run(a Wrap[Box]) { _ = a + a }',
		'${wrapper}${index}\nfn run(a Wrap[Box]) { _ = a[0] }',
		'${wrapper}${equal}\nfn run(a Wrap[Box]) { _ = [a].contains(a) }',
		'${wrapper}${alias}\nfn run(a Alias[Box]) { ${read} }',
		'fn (mut b Box) run() { v := *b\nv.«touch»() }',
		'fn run(mut b Box) { v := *b\nv.«touch»() }',
		'fn run(v ?Box) { for v != none { v.«touch»()\nbreak } }',
		'fn run() { ${branch}\nv.«touch»() }',
		'${table} { if v := t["k"] { v.«touch»() } }',
		'${slice}\nfn run(v [1]Box) { call(v) }',
	]
	if rand.intn(4)! != 0 {
		return CallSample{method, rand.element(cases)!, other}
	}
	parent := 'struct Parent[T] { v T }\nfn (p Parent[T]) «touch»() {}'
	child := 'struct Child { Parent[Box] }'
	call := 'fn run(c Child) { c.«touch»() }'
	return CallSample{parent, child + '\n' + call, other}
}

fn CallSample.reflection() !CallSample {
	decl := 'fn (b Box) «touch»() {}'
	other := 'struct Other {}\nfn (v Other) touch() {}'
	if rand.intn(2)! == 0 {
		loop := '$for a in t.attributes { v.«touch»() }'
		visit := 'fn visit(v Box) { \$for t in Tag.values { ${loop} } }'
		tag := 'enum Tag { first @[label]\nsecond }'
		return CallSample{decl, tag + '\n' + visit, other}
	}
	test := rand.element(['$if f.typ is Box', '$if f.typ !is Other'])!
	call := 'v.$(f.name).«touch»()'
	generic := rand.intn(2)! == 0
	typ := if generic { 'T' } else { 'Record' }
	params := if generic { '[T]' } else { '' }
	head := 'fn visit${params}(v ${typ})'
	lines := [
		'struct Record { item Box\nother Other }',
		'${head} {',
		'  \$for f in ${typ}.fields { ${test} { ${call} } }',
		'}',
		'fn run(v Record) { visit(v) }',
	]
	return CallSample{decl, lines.join('\n'), other}
}

fn CallSample.generate() !CallSample {
	return match rand.intn(9)! {
		0 { CallSample.foreign()! }
		1 { CallSample.iterator()! }
		2 { CallSample.index()! }
		3 { CallSample.flags()! }
		4 { CallSample.comparison()! }
		5 { CallSample.receiver()! }
		6 { CallSample.attribute()! }
		7 { CallSample.reflection()! }
		else { CallSample.operator()! }
	}
}

struct CallSource {
	text string
	site Location
}

fn (enc PositionEncoding) marked(uri string, marked string) !CallSource {
	prefix, tail := marked.split_once('«') or { return error(marked) }
	name, suffix := tail.split_once('»') or { return error(marked) }
	source := prefix + name + suffix
	start := prefix.len
	snapshot := Snapshot.new(source)!
	range := snapshot.range(start, start + name.len, enc.units)!
	return CallSource{source, Location{uri, range}}
}

fn Campaign.implicit_calls() ! {
	enc := rand.element(position_encodings)!
	sample := CallSample.generate()!
	header := 'module main\n'
	decl := header + 'struct Box {}\n' + sample.declaration
	use := header + sample.use + '\n' + sample.unrelated
	base := 'file:///app/'
	file := rand.element(['api.v', 'api.c.v'])!
	api := enc.marked(base + file, decl)!
	path := rand.element(['use.v', 'use.c.v', 'use_test.v'])!
	caller := enc.marked(base + path, use)!
	files := {
		'/app/v.mod':   'Module {}'
		'/app/' + file: api.text
		'/app/' + path: caller.text
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	client.open(api.site.uri, 1, api.text)!
	references := NavigationCheck.references
	definition := NavigationCheck.definition
	expected := [api.site, caller.site]
	if rand.intn(2)! == 0 {
		definition.verify(mut client, caller.site, [api.site])!
	}
	references.verify(mut client, api.site, expected)!
	definition.verify(mut client, caller.site, [api.site])!
	references.verify(mut client, caller.site, expected)!
	client.open(caller.site.uri, 1, header + sample.unrelated)!
	references.verify(mut client, api.site, [api.site])!
}

fn Campaign.foreign_calls() ! {
	enc := rand.element(position_encodings)!
	name := 'probe_${rand.u32()}'
	signature := 'fn C.${name}(arg int) int'
	api := 'module api\n${signature}\npub fn prepare() {}'
	path := rand.element(['main.v', 'spec/run_test.v'])!
	uri := 'file:///app/' + path
	use := 'fn test_call() { api.prepare()\n_ = C.«${name}»(1) }'
	arg := rand.element(['int', 'f64'])!
	local := 'fn C.${name}(value ${arg}) int'
	body := enc.marked(uri, 'module main\nimport api\n${local}\n${use}')!
	files := {
		'/app/v.mod':     'Module {}'
		'/app/api/api.v': api
		'/app/' + path:   body.text
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	remote := enc.locate('file:///app/api/api.v', api, 'C.' + name)!
	here := enc.locate(uri, body.text, 'C.' + name)!
	client.open(remote.uri, 1, api)!
	mut targets := []Location{}
	mut expected := [remote]
	if arg == 'int' {
		targets << [remote, here]
		expected << body.site
	}
	refs := NavigationCheck.references
	jump := NavigationCheck.definition
	refs.verify(mut client, remote, expected)!
	jump.verify(mut client, body.site, targets)!
}

fn Campaign.match_members() ! {
	enc := rand.element(position_encodings)!
	name := 'call_${rand.u32()}'
	base := 'file:///app/'
	mut types := ['First', 'Second', 'Third', 'Last']
	rand.shuffle(mut types)!
	count := rand.int_in_range(2, types.len)!
	param := rand.element(['', '[T]'])!
	arg := if param == '' { '' } else { '[int]' }
	forms := types.map(it + arg)
	choices := forms[..count].join(', ')
	sum := 'type Choice = ' + forms.join(' | ')
	call := 'match x { ${choices} { x.${name}() } else {} }'
	body := 'module main\n${sum}\nfn run(x Choice) { ${call} }'
	site := enc.locate(base + 'use.v', body, name)!
	mut files := {
		'/app/v.mod': 'Module {}'
		'/app/use.v': body
	}
	mut targets := []Location{}
	for typ in types {
		file := typ.to_lower() + '.v'
		receiver := typ + param
		method := 'fn (v ${receiver}) ${name}() {}'
		source := 'module main\nstruct ${receiver} {}\n${method}'
		files['/app/' + file] = source
		targets << enc.locate(base + file, source, name)!
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	client.open(site.uri, 1, body)!
	definition := NavigationCheck.definition
	references := NavigationCheck.references
	definition.verify(mut client, site, targets[..count])!
	for i, target in targets {
		mut uses := [target]
		if i < count { uses << site }
		references.verify(mut client, target, uses)!
	}
	mut all := targets[..count].clone()
	all << site
	references.verify(mut client, site, all)!
	own := 'module main\nfn (v Choice) known() bool { return true }'
	owner := enc.locate(base + 'member.v', own, 'known')!
	client.open(owner.uri, 1, own)!
	typ := forms[0]
	guards := [
		'x is ${typ} && x.known()',
		'x !is ${typ} || x.known()',
		'x is ${typ} && (true && x.known())',
	]
	guard := rand.element(guards)!
	probe := 'fn check(x Choice) bool { return ${guard} }'
	content := 'module main\n${sum}\n${probe}'
	client.change(site.uri, 2, content)!
	use := enc.locate(site.uri, content, 'known')!
	definition.verify(mut client, use, [owner])!
	references.verify(mut client, owner, [use, owner])!
}

fn Campaign.generic_dispatch() ! {
	enc := rand.element(position_encodings)!
	name := 'accept_${rand.u32()}'
	binding := rand.element(['x T', 'x &T', 'mut x T'])!
	arg := if binding.starts_with('mut') { 'mut x' } else { 'x' }
	worker := 'pub fn visit[T](${binding}) { x.${name}() }'
	lib := 'module worker\n${worker}'
	method := 'fn (v Item) ${name}() {}'
	public := rand.element(['pub ', ''])!
	make := 'pub fn make() Item { return Item{} }'
	data := 'module data\n${public}struct Item {}\n${method}\n${make}'
	invoke := 'worker.visit(${arg})'
	caller := 'fn test_run() { mut x := data.make()\n${invoke} }'
	source := 'module main\nimport data\nimport worker\n${caller}'
	entry := rand.element(['main.v', 'src/main.v', 'spec/use_test.v'])!
	anchor := 'module main\nimport data\nfn keep() { _ = data.make() }'
	mut files := {
		'/app/v.mod':        'Module {}'
		'/app/worker/lib.v': lib
		'/app/data/item.v':  data
		'/app/main.v':       anchor
	}
	files['/app/' + entry] = source
	mut client := LensWorkspace(files).start(enc, 'linux')!
	decl := enc.locate('file:///app/data/item.v', data, name)!
	call := enc.locate('file:///app/worker/lib.v', lib, name)!
	client.open(decl.uri, 1, data)!
	refs := NavigationCheck.references
	jump := NavigationCheck.definition
	expected := [decl, call]
	refs.verify(mut client, decl, expected)!
	jump.verify(mut client, call, [decl])!
	refs.verify(mut client, call, expected)!
	client.open('file:///app/' + entry, 1, 'module main')!
	refs.verify(mut client, decl, [decl])!
	jump.verify(mut client, call, [])!
}
