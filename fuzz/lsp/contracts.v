module main

import json2
import modules.lsp {
	DeferredLens,
	DocumentIdentifier,
	DocumentParams,
	LensOptions,
	LensSettings,
	Location,
}
import modules.text { Range }
import modules.project { BuildConfig, Discovery }
import modules.testkit.io { Memory }
import modules.testkit.protocol { Client, ClientOptions }
import rand

type LensWorkspace = map[string]string

fn (w LensWorkspace) start(enc PositionEncoding, os string) !&Client {
	cfg := BuildConfig.from_platform(os, 'amd64')!
	workspace := Discovery{ fs: Memory.from_files(w), config: cfg }
	lenses := LensOptions{ locations: 'locations', run: 'run' }
	options := ClientOptions{
		root:   'file:///app'
		source: workspace
		lenses: lenses
	}
	return Client.start(enc.wire, options)
}

fn Campaign.contracts() ! {
	enc := rand.element(position_encodings)!
	name := 'read_${rand.u32()}'
	api := 'module api\npub interface Reader { ${name}() int }'
	specialized := rand.intn(2)! == 0
	result := if specialized { 'T' } else { 'int' }
	value := if specialized { 'v.item' } else { '1' }
	signature := 'pub fn (v Device[T]) ${name}() ${result}'
	method := '${signature} { return ${value} }'
	factory := 'pub fn make() Device[int] { return Device[int]{} }'
	device := [
		'module api',
		'pub struct Device[T] { item T }',
		method,
		factory,
		'pub struct Proxy { Reader }',
	]
	content := device.join('\n')
	base := 'file:///app/api/'
	reader := enc.locate(base + 'reader.v', api, 'Reader')!
	requirement := enc.locate(reader.uri, api, name)!
	concrete := enc.locate(base + 'device.v', content, name)!
	embedded := enc.locate(concrete.uri, content, 'Reader')!
	create := rand.element(['api.Device[int]{}', 'api.make()'])!
	head := 'module main\nimport api\nfn test_use() { v := ${create}\n'
	test := head + 'assert v.${name}() == 1 }'
	system := rand.element(['linux', 'windows'])!
	path := '/app/spec/run_${system}_test.v'
	call := enc.locate('file://' + path, test, name)!
	typ := rand.element(['api.Reader', '&api.Reader', '[]api.Reader'])!
	suffix := if typ.starts_with('[]') { '[0]' } else { '' }
	read := 'return x${suffix}.${name}()'
	forms := [
		'y := x as ${typ}\nreturn y${suffix}.${name}()',
		'match x { ${typ} { ${read} } else { return 0 } }',
		'if x is ${typ} && true { ${read} }\nreturn 0',
		'if x is ${typ} { ${read} }\nreturn 0',
		'if x !is ${typ} { return 0 }\n${read}',
	]
	guard := rand.element(forms)!
	convert := 'module api\npub fn cast[T](v T) Reader { return v }'
	consumer := 'module main\nimport api\ninterface Base {}\n' +
		'fn run(x Base) int { ${guard} }'
	condition := rand.element([
		'\$if T is api.Reader { return v.${name}() }',
		'\$if T !is api.Reader { return 0 } \$else { return v.${name}() }',
	])!
	probe := 'module main\nimport api\nfn probe[T](v T) int {\n' +
		condition + '\nreturn 0 }'
	conversion := enc.locate(base + 'cast.v', convert, 'Reader')!
	uri := 'file:///app/main.v'
	dispatch := enc.locate(uri, consumer, name)!
	narrow := enc.locate(uri, consumer, 'Reader')!
	check := enc.locate('file:///app/probe.v', probe, 'Reader')!
	guarded := enc.locate(check.uri, probe, name)!
	files := {
		'/app/v.mod':                   'Module {}'
		'/app/main.v':                  consumer
		'/app/probe.v':                 probe
		'/app/api/reader.v':            api
		'/app/api/device.v':            content
		'/app/api/cast.v':              convert
		'/app/spec/run_windows_test.v': test
		'/app/spec/run_linux_test.v':   test
	}
	mut client := LensWorkspace(files).start(enc, system)!
	client.open(reader.uri, 1, api)!
	definition := NavigationCheck.definition
	references := NavigationCheck.references
	definition.verify(mut client, check, [reader])!
	type_uses := [reader, narrow, check, embedded, conversion]
	references.verify(mut client, reader, type_uses)!
	definition.verify(mut client, dispatch, [requirement])!
	definition.verify(mut client, guarded, [requirement])!
	uses_of_method := [requirement, dispatch, guarded]
	references.verify(mut client, requirement, uses_of_method)!
	implement := NavigationCheck.implementation
	if !specialized {
		implement.verify(mut client, requirement, [concrete])!
	}
	definition.verify(mut client, call, [concrete])!
	uses := [concrete, call]
	for site in uses { references.verify(mut client, site, uses)! }
	client.open(concrete.uri, 1, content)!
	mock := 'fn (m Mock) ${name}() int { return 1 }'
	double := 'module main\nimport api\nstruct Mock {}\n' + mock +
		'\nfn test_mock() { _ := api.make() }'
	client.open(call.uri, 1, double)!
	fake := enc.locate(call.uri, double, name)!
	matching := if specialized { [fake] } else { [concrete, fake] }
	implement.verify(mut client, requirement, matching)!
	assert MethodLens.read(mut client, call.uri, double)!.len == 0
	convert_call := rand.element(['api.Reader', 'api.cast'])!
	cast := head + '_ := ${convert_call}(v) }'
	client.change(call.uri, 2, cast)!
	lenses := MethodLens.read(mut client, concrete.uri, content)!
	contract := MethodLens{method, 'implements Reader', [requirement]}
	assert lenses == [contract], cast
	implement.verify(mut client, requirement, [concrete])!
	references.verify(mut client, concrete, [concrete])!
	client.change(call.uri, 3, test)!
	updated := MethodLens.read(mut client, concrete.uri, content)!
	reference := MethodLens{method, '1 reference', [call]}
	assert updated == [reference], test
	references.verify(mut client, concrete, uses)!
}

struct LensResult {
	command ?lsp.Command[lsp.LensLocations]
}

struct MethodLens {
	method  string
	title   string
	targets []Location
}

fn MethodLens.read(mut c Client, uri string, src string) ![]MethodLens {
	params := json2.encode(DocumentParams{DocumentIdentifier{uri}})
	method := 'textDocument/codeLens'
	list := c.result[[]DeferredLens[Range]](method, params)!
	lines := src.split_into_lines()
	mut labels := []MethodLens{}
	for lens in list {
		line := lines[lens.range.start.line]
		if !line.contains('fn (') { continue }
		raw := json2.encode(lens)
		result := c.result[LensResult]('codeLens/resolve', raw)!
		cmd := result.command or { continue }
		labels << MethodLens{line, cmd.title, cmd.arguments[0].locations}
	}
	return labels
}

fn Campaign.contract_lenses() ! {
	visible := rand.intn(2)! == 0
	options := LensOptions{
		locations: 'locations'
		display:   LensSettings{ show_zero_references: visible }
	}
	mut client := Client.start('utf-16', lenses: options)!
	uri := 'untitled:contracts'
	name := 'get_${rand.u32()}'
	api := 'interface Reader { ${name}() int }'
	branch := 'fn wrap(r Reader, ok bool) Reader { ' +
		'return if ok { r } else { Device{} } }'
	box := 'struct Box { left Other\nright Reader }' +
		'\nfn f() { _ := Box{Other{}, Device{}} }'
	narrow := [
		'interface Source {}',
		'fn accept(s Source) { if s is Reader { s.${name}() } }',
		'fn f() { accept(Device{}) }',
	]
	forward := [
		'fn cast[T](x T) Reader { return x }',
		'fn wrap[U](x U) Reader { return cast(x) }',
		'fn f() { _ := wrap(Device{}) }',
	]
	bound := 'fn bound[T](x T) { \$if T is Reader { x.${name}() } }'
	forms := [
		narrow.join('\n'),
		box,
		'fn f() { mut a := []Reader{}\na << Device{} }',
		'fn f() { mut a := []Reader{}\na << [Device{}] }',
		'fn f(r Reader) { _ := [r, Device{}] }',
		'fn f(r Reader) { _ := {"a": r, "b": Device{}} }',
		'fn make() Reader { return Device{} }',
		'fn make() []Reader { return [Device{}] }',
		'fn make() []Reader { return [&Device{}] }',
		'fn make() [][]Reader { return [[&Device{}]] }',
		'fn make() map[string]Reader { return {"d": &Device{}} }',
		'fn use[T Reader](x T) {}\nfn f() { use(Device{}) }',
		'fn use[T Reader]() {}\nfn f() { use[Device]() }',
		'fn take[T](x T) Reader { return x }\nfn f() { take(Device{}) }',
		forward.join('\n'),
		'${bound}\nfn f() { bound(Device{}) }',
		'struct Box { item Reader }\nfn f() { _ := Box{Device{}} }',
		'fn make() []Reader { a := [Device{}]\nreturn a }',
		'fn make() [][]Reader { return [[Device{}]] }',
		'fn make() map[string]Reader { return {"first": Device{}} }',
		'fn make() !Reader { return Device{} }',
		'fn make() ?Reader { return Device{} }',
		'fn use(x Reader) {}\nfn f() { use(Device{}) }',
		'fn f(r Reader) { if r is Device { println(r) } }',
		'fn f(r Reader) { if r !is Device { return } }',
		'fn f(r Reader) { match r { Device {} else {} } }',
		'fn f() { _ := Reader(Device{}) }',
		'fn put(mut x Reader) { x = Device{} }',
		branch,
	]
	device := if rand.intn(4)! == 0 {
		'struct Device implements Reader {}'
	} else {
		'struct Device {}\n' + rand.element(forms)!
	}
	body := 'fn (d Device) ${name}() int { return 1 }'
	unused := 'fn (o Other) ${name}() int { return 2 }'
	parts := [api, device, body, 'struct Other {}', unused]
	source := parts.join('\n')
	client.open(uri, 1, source)!
	hit := workspace_encoding.locate(uri, source, name)!
	mut expected := []MethodLens{}
	if visible { expected << MethodLens{body, '0 references', []} }
	expected << MethodLens{body, 'implements Reader', [hit]}
	if visible { expected << MethodLens{unused, '0 references', []} }
	seen := MethodLens.read(mut client, uri, source)!
	assert seen == expected, source
	wrong := 'fn (d Device) ${name}() string { return "x" }'
	invalid := source.replace(body, wrong)
	client.change(uri, 2, invalid)!
	changed := MethodLens.read(mut client, uri, invalid)!
	if !visible {
		assert changed.len == 0, invalid
		return
	}
	remaining := [
		MethodLens{wrong, '0 references', []},
		MethodLens{unused, '0 references', []},
	]
	assert changed == remaining, invalid
}

fn Campaign.interface_labels() ! {
	enc := rand.element(position_encodings)!
	name := 'price_${rand.u32()}'
	method := 'pub fn (p Product) ${name}() int { return 0 }'
	body := 'module product\npub struct Product {}'
	item := '${body}\n${method}\nfn idle() {}'
	path := '/app/product/item.v'
	site := enc.locate('file://' + path, item, name)!
	interface_source := 'pub interface Price { ${name}() int }'
	generic := [
		'struct Wrapper[T] { value T }',
		'fn (w Wrapper[T]) check() {',
		' \$if T is Price { _ = w.value.${name}() }',
		'}',
		'pub fn inspect[T](d T) { Wrapper[T]{d}.check() }',
	]
	call := '_ = d.${name}()'
	check_type := rand.element([
		'if d is Price { ${call} }',
		'match d { Price { ${call} } else {} }',
	])!
	dynamic := [
		'pub interface Source {}',
		'pub fn inspect(d Source) { ${check_type} }',
	]
	variants := [generic.join('\n'), dynamic.join('\n')]
	count := rand.int_in_range(1, 4)!
	shared := rand.element(['', '/api'])!
	prefix := rand.element(['', 'region/east/'])!
	mut files := {
		'/app/v.mod': 'Module {}'
		path:         item
	}
	mut labels := []string{}
	mut targets := []Location{}
	for role in ['buyer', 'market', 'seller'][..count] {
		group := role + shared
		leaf := group.all_after_last('/')
		root := rand.element(['/app/', '/'])!
		file := '${root}${prefix}${group}/price.v'
		check := rand.element(variants)!
		content := 'module ${leaf}\n${interface_source}\n${check}'
		files[file] = content
		module_path := (prefix + group).replace('/', '.')
		invoke := 'fn ${role}() { shop.inspect(product.Product{}) }'
		imports := 'import product\nimport ${module_path} as shop'
		suffix := rand.element(['.v', '_test.v'])!
		caller := '/app/${role}${suffix}'
		files[caller] = 'module main\n${imports}\n${invoke}'
		targets << enc.locate('file://' + file, content, name)!
		label := group.replace('/', '.') + '.Price'
		labels << if count == 1 { 'Price' } else { label }
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	client.open(site.uri, 1, item)!
	params := DocumentParams{DocumentIdentifier{site.uri}}
	idle := enc.locate(site.uri, item, 'idle')!
	ranges := [site.range, site.range, idle.range]
	request := lsp.LensParams[Range]{params, ranges}
	query := json2.encode(request)
	method_name := 'textDocument/codeLens'
	rows := client.result[[]LensResult](method_name, query)!
	assert rows.len == 1, query
	command := rows[0].command or { return error(query) }
	names := labels.join(', ')
	title := if count > 2 { '${count} interfaces' } else { names }
	assert command.title == 'implements ' + title, files.str()
	links := command.arguments[0]
	assert links.interfaces == ?[]string(labels)
	assert links.locations == targets
}

fn Campaign.field_contracts() ! {
	enc := rand.element(position_encodings)!
	name := 'read_${rand.u32()}'
	api := 'interface Reader { ${name}() int }'
	method := 'fn (x Item) ${name}() int { return 1 }'
	implicit := 'consume(v.$(f.name))'
	by_ref := 'through(&v.$(f.name))'
	check := '$if f.typ is Reader { _ = f.name }'
	fields := {
		'f.is_embed':  'Item\nother Other'
		'!f.is_embed': 'Other\nitem Item'
		'f.is_pub':    'other Other\npub:\nitem Item'
		'f.is_mut':    'other Other\nmut:\nitem Item'
	}
	predicate := rand.element(fields.keys())!
	guarded := '\$if ${predicate} { ${implicit} }'
	action := rand.element([implicit, by_ref, check, guarded])!
	filtered := action == guarded
	ordinary := 'item Item\ncode int'
	body := if filtered { fields[predicate] } else { ordinary }
	box := rand.element(['Record', 'Box[Item]'])!
	nested := action != check && rand.intn(2)! == 0
	root := if nested { 'Envelope' } else { box }
	entry := if filtered {
		'visit(Record{})'
	} else {
		'consume(${root}{})'
	}
	parts := [
		'module main',
		api,
		'struct Item {}',
		method,
		'struct Other {}',
		'fn (x Other) ${name}() int { return 2 }',
		'struct Record { ${body} }',
		'struct Box[T] { item T\ncode int }',
		'struct Envelope { data []${box} }',
		'fn consume[T](x T) {',
		'  $if T is Reader { _ = x.${name}() }',
		'  $else $if T is $array { for v in x { consume(v) } }',
		'  $else $if T is $struct { visit(x) }',
		'}',
		'fn through[T](x &T) { consume(*x) }',
		'fn visit[T](v T) { $for f in T.fields { ${action} } }',
	]
	source := parts.join('\n')
	call := 'module main\nfn test_use() { ${entry} }'
	files := {
		'/app/v.mod':      'Module {}'
		'/app/item.v':     source
		'/app/use_test.v': call
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	uri := 'file:///app/item.v'
	target := enc.locate(uri, source, name)!
	link := MethodLens{method, 'implements Reader', [target]}
	client.open(uri, 1, source)!
	seen := MethodLens.read(mut client, uri, source)!
	assert seen == [link], call + action
	client.open('file:///app/use_test.v', 1, 'module main')!
	assert MethodLens.read(mut client, uri, source)!.len == 0
}

fn Campaign.test_contracts() ! {
	enc := rand.element(position_encodings)!
	name := 'read_${rand.u32()}'
	decl := 'fn (v Device) ${name}() int { return 1 }'
	api := 'interface Reader { ${name}() int }'
	blocks := [
		'module main',
		'interface Source {}',
		api,
		'interface Meter { «${name}»() int }',
		'struct Device {}',
		'struct Unused {}',
		'struct Holder { item Source }',
		'fn stored(x Source) Holder { return Holder{x} }',
		'fn pass(x Source) Source { return x }',
		decl,
		'fn idle(x Source) { if x is Meter { println(x.${name}()) } }',
		'fn skip(d Holder) { idle(d.item) }',
	]
	uri := 'file:///app/device.v'
	meter := enc.marked(uri, blocks.join('\n'))!
	wrapped := rand.intn(2)! == 0
	arg := if wrapped { 'x' } else { 'v' }
	field := rand.element(['Holder{x}', 'Holder{item: x}'])!
	direct := 'inspect(x, Unused{})'
	stored := 'inspect(v.item, Unused{})'
	box := rand.element([field, 'stored(x)'])!
	value := rand.element(['Device{}', 'pass(Device{})'])!
	field_input := box.replace('x', value)
	calls := [
		'relay(${value})',
		'inspect(${value}, Unused{})',
		'visit(${field_input})',
	]
	invoke := rand.element(calls)!
	routes := [direct, 'v := ${field}\n${stored}']
	via := rand.element(routes)!
	relay := if invoke == calls.last() {
		'fn visit(v Holder) { ${stored} }'
	} else {
		'fn relay(x Source) { ${via} }'
	}
	head := 'fn inspect(${arg} Source, other Source) {'
	mut base := meter.text + '\n${relay}\n${head}\n'
	if !wrapped { base += 'x := v\n' }
	base += 'if other is Meter { println(other.${name}()) }\n'
	guard := rand.element([
		'if x is Reader { println(x.${name}()) }',
		'match x { Reader { println(x.${name}()) } else {} }',
	])!
	use := base + guard + '\n}'
	idle := base + 'println(x)\n}'
	other := 'skip(stored(Unused{}))'
	test := 'module main\nfn test_read() { ${other}\n${invoke} }'
	files := {
		'/app/v.mod':       'Module {}'
		'/app/device.v':    use
		'/app/read_test.v': test
	}
	mut client := LensWorkspace(files).start(enc, 'linux')!
	target := enc.locate(uri, use, name)!
	expected := [MethodLens{decl, 'implements Reader', [target]}]
	client.open(uri, 1, use)!
	assert MethodLens.read(mut client, uri, use)! == expected
	client.change(uri, 2, idle)!
	assert MethodLens.read(mut client, uri, idle)!.len == 0
	client.change(uri, 3, use)!
	assert MethodLens.read(mut client, uri, use)! == expected
	if invoke == calls.last() {
		empty := use.replace(stored, 'println(v)')
		client.change(uri, 4, empty)!
		assert MethodLens.read(mut client, uri, empty)!.len == 0
		client.change(uri, 5, use)!
		assert MethodLens.read(mut client, uri, use)! == expected
		return
	}
	if invoke != calls[0] { return }
	swapped := use.replace(via, 'inspect(Unused{}, x)')
	client.change(uri, 4, swapped)!
	switched := [MethodLens{decl, 'implements Meter', [meter.site]}]
	assert MethodLens.read(mut client, uri, swapped)! == switched
}
