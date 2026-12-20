module main

import json2
import modules.host { Toolchain }
import modules.lsp { Location, SymbolInformation }
import modules.rpc { Codec, Notification, Payload, Response }
import modules.server { Session, Silent }
import modules.text { Position, Range, Snapshot }
import modules.vfs { Store }
import modules.testkit.io { TempDir }
import os
import time

struct InteractionInput {
	root TempDir
	path string
	base string
}

fn InteractionInput.fixture(size int) !InteractionInput {
	root := TempDir.create('interaction')!
	manifest := "Module { name: 'interaction' workspaces: ['unopened', 'dep*'] }"
	os.write_file(root + '/v.mod', manifest)!
	mut imports := []string{}
	mut declarations := []string{}
	for slot in 0 .. size {
		name := 'dep${slot}'
		path := root + '/' + name
		os.mkdir(path)!
		os.write_file(path + '/item.v', 'module ${name}\npub struct Item {}')!
		imports << 'import ${name}'
		declarations << 'fn use${slot}(item ${name}.Item) {}'
	}
	os.mkdir(root + '/unopened')!
	os.write_file(root + '/unopened/item.v', 'pub struct Unopened {}')!
	header := 'module main\n' + imports.join('\n') + '\n'
	body := 'fn work() {\n mut value := 0\n' +
		' value += 1\n'.repeat(size * 100) + '}\n'
	base := header + declarations.join('\n') + '\n' + body
	path := root + '/main.v'
	os.write_file(path, base)!
	return InteractionInput{root, path, base}
}

enum InteractionEdit {
	tail
	mixed
}

struct Probe {
	content string
	params  string
	target  Location
	outline Location
	uses    []Location
	extra   bool
}

fn Probe.new(base string, uri string, revision int) !Probe {
	if base.contains('benchmark_revision_') {
		return error('source contains reserved benchmark probe names')
	}
	name := if revision % 2 == 0 { 'probe_left' } else { 'probe_right' }
	prefix := '// shifted 中😀\n'.repeat(revision % 3)
	extra := (revision / 10) % 2 == 1
	mut content := base + '\nfn benchmark_revision_probe(seed int) int {\n'
	content += prefix + ' ${name} := seed\n return ${name}\n}'
	boundary := content.len
	content += '\nfn benchmark_revision_barrier() {}\n'
	if extra {
		content += 'fn benchmark_revision_extra() {}\n'
	}
	snapshot := Snapshot.new(content)!
	binding := name + ' := seed'
	declaration := content.last_index(binding) or { return error(name) }
	usage := content.last_index('return ' + name) or { return error(name) }
	start := snapshot.position(declaration, .utf16)!
	end := snapshot.position(declaration + name.len, .utf16)!
	point := snapshot.position(usage + 7, .utf16)!
	finish := snapshot.position(usage + 7 + name.len, .utf16)!
	target := Location{uri, Range{start, end}}
	use := Location{uri, Range{point, finish}}
	params := '{"textDocument":{"uri":${json2.encode(uri)}},' +
		'"position":${json2.encode(point)}}'
	begin := snapshot.position(base.len + 1, .utf16)!
	limit := snapshot.position(boundary, .utf16)!
	outline := Location{uri, Range{begin, limit}}
	return Probe{content, params, target, outline, [target, use], extra}
}

fn (p Probe) parameters(method string) string {
	context := ',"context":{"includeDeclaration":true}}'
	uri := json2.encode(p.target.uri)
	return match method {
		'workspace/symbol' { '{"query":"benchmark_revision_probe"}' }
		'textDocument/references' { p.params[..p.params.len - 1] + context }
		'textDocument/documentSymbol' { '{"textDocument":{"uri":${uri}}}' }
		else { p.params }
	}
}

fn (p Probe) verify(method string, payload Payload) ! {
	expected := match method {
		'textDocument/definition' { [p.target] }
		'textDocument/references' { p.uses }
		else { return p.verify_symbol(payload) }
	}
	actual := payload.decode[[]Location]()!
	complete := expected.all(it in actual) && actual.all(it in expected)
	if actual.len != expected.len || !complete {
		return error('${method}: incorrect targets: ${payload.to_json()}')
	}
}

fn (p Probe) verify_symbol(payload Payload) ! {
	rows := payload.decode[[]SymbolInformation]()!
	matches := rows.filter(it.name == 'benchmark_revision_probe')
	if matches.len != 1 {
		return error('expected exactly one probe symbol')
	}
	if matches[0].location != p.outline {
		return error('incorrect symbol location: ${matches[0].location}')
	}
}

struct Interaction {
	uri string
mut:
	session &Session
	version int = 1
}

fn Interaction.start(input InteractionInput, workspace bool) !Interaction {
	provider := Toolchain.system()!.workspace
	mut session := Session.new(&Store{}, provider)
	uri := TempDir.file_uri(input.path)!
	root := input.root.uri()
	roots := if workspace {
		'{"rootUri":${json2.encode(root)},'
	} else {
		'{"rootUri":null,"workspaceFolders":[],'
	}
	mut client := Interaction{ uri: uri, session: session }
	params := roots + '"capabilities":{}}'
	watch := time.new_stopwatch()
	client.request('initialize', params)!
	println('initialize ns=${watch.elapsed().nanoseconds()}')
	client.notify('initialized', '{}')!
	return client
}

fn (mut c Interaction) request(method string, params string) !Payload {
	name_json := json2.encode(method)
	body := '{"jsonrpc":"2.0","id":1,"method":${name_json},"params":${params}}'
	response := c.session.handle(Codec{}.decode(body)!) as Response
	encoded := response.encode()
	if encoded.len == 0 {
		return error('empty response')
	}
	outcome := response.outcome
	if outcome is Payload {
		return outcome
	}
	return error(response.encode())
}

fn (mut c Interaction) notify(method string, params string) ! {
	name_json := json2.encode(method)
	body := '{"jsonrpc":"2.0","method":${name_json},"params":${params}}'
	action := c.session.handle(Codec{}.decode(body)!)
	if action is Silent {
		return
	}
	if action is Notification {
		return error('${method}: ${action.encode()}\ninput: ${body}')
	}
	return error('${method}: unexpected ${action}\ninput: ${body}')
}

fn (mut c Interaction) open(probe Probe) ! {
	params := '{"textDocument":{"uri":${json2.encode(c.uri)},' +
		'"version":1,"languageId":"v","text":${json2.encode(probe.content)}}}'
	c.notify('textDocument/didOpen', params)!
}

fn (mut c Interaction) measure(method string, probe Probe, change string) !i64 {
	params := probe.parameters(method)
	watch := time.new_stopwatch()
	if change != '' {
		c.notify('textDocument/didChange', change)!
	}
	result := c.request(method, params)!
	elapsed := watch.elapsed().nanoseconds()
	probe.verify(method, result)!
	return elapsed
}

fn (mut c Interaction) change(content string, range ?Range) string {
	c.version++
	part := if span := range { '"range":${json2.encode(span)},' } else { '' }
	edit := '{${part}"text":${json2.encode(content)}}'
	return '{"textDocument":{"uri":${json2.encode(c.uri)},' +
		'"version":${c.version}},"contentChanges":[${edit}]}'
}

fn (mut c Interaction) check_extra(probe Probe) ! {
	query := '{"query":"benchmark_revision_extra"}'
	payload := c.request('workspace/symbol', query)!
	rows := payload.decode[[]SymbolInformation]()!
	own := rows.filter(it.location.uri == c.uri)
	if own.len != int(probe.extra) {
		return error('incorrect inserted declaration count')
	}
	if !probe.extra {
		return
	}
	snapshot := Snapshot.new(probe.content)!
	extra := 'fn benchmark_revision_extra() {}'
	offset := probe.content.last_index(extra) or { return error(extra) }
	start := snapshot.position(offset, .utf16)!
	end := snapshot.position(offset + extra.len, .utf16)!
	expected := Location{c.uri, Range{start, end}}
	if own[0].location != expected {
		return error('incorrect inserted declaration location')
	}
}

fn (mut c Interaction) edit(input InteractionInput, mut probe Probe,
	revision int, pattern InteractionEdit) !string {
	if pattern == .mixed {
		probe = Probe.new(input.base, c.uri, revision)!
		return c.change(probe.content, none)
	}
	snapshot := Snapshot.new(probe.content)!
	end := snapshot.position(probe.content.len, .utf16)!
	addition := '\n// benchmark edit ${revision}\n'
	probe = Probe{ ...probe, content: probe.content + addition }
	return c.change(addition, Range{end, end})
}

fn (mut c Interaction) run(input InteractionInput, count int, method string,
	pattern InteractionEdit) ! {
	mut probe := Probe.new(input.base, c.uri, 0)!
	c.open(probe)!
	cold := c.measure(method, probe, '')!
	println('${method}/cold ns=${cold}')
	mut samples := []i64{cap: count}
	for _ in 0 .. count {
		samples << c.measure(method, probe, '')!
	}
	Latency.report('${method}/warm', samples)
	samples.clear()
	for revision in 1 .. count + 1 {
		change := c.edit(input, mut probe, revision, pattern)!
		samples << c.measure(method, probe, change)!
		if pattern != .mixed || revision % 10 != 0 {
			continue
		}
		c.measure('textDocument/references', probe, '')!
		c.check_extra(probe)!
	}
	Latency.report('${method}/${pattern}-edit', samples)
}

fn (mut c Interaction) reference_sample(params string,
	expected []Location) !i64 {
	watch := time.new_stopwatch()
	payload := c.request('textDocument/references', params)!
	elapsed := watch.elapsed().nanoseconds()
	locations := payload.decode[[]Location]()!
	if locations.len != expected.len {
		panic('interactive: benchmark expectation failed')
	}
	if !expected.all(it in locations) {
		panic('interactive: benchmark expectation failed')
	}
	return elapsed
}

struct Latency {}

fn Latency.percentile(sorted []i64, percentile int) i64 {
	if sorted.len <= 0 {
		panic('interactive: benchmark expectation failed')
	}
	if percentile <= 0 || percentile > 100 {
		panic('interactive: benchmark expectation failed')
	}
	index := (sorted.len * percentile + 99) / 100 - 1
	return sorted[index]
}

fn Latency.report(label string, samples []i64) {
	sorted := samples.sorted()
	p50 := Latency.percentile(sorted, 50)
	p95 := Latency.percentile(sorted, 95)
	println('${label} n=${sorted.len} p50=${p50} p95=${p95} ns/op')
	println('${label} samples_ns=${samples}')
}

fn (b Benchmark) run_interactive() ! {
	batch := Benchmark{int_max(20, b.iterations / 100)}
	for size in [10, 100] {
		input := InteractionInput.fixture(size)!
		defer { input.root.remove() }
		println('interaction modules=${size} bytes=${input.base.len}')
		for workspace in [true, false] {
			batch.interaction_mode(input, workspace)!
		}
		batch.module_switches(input)!
	}
}

fn (b Benchmark) module_switches(input InteractionInput) ! {
	content := 'import dep0\nfn consumer(value dep0.Item) {}\n'
	os.write_file(input.root + '/sibling.v', content)!
	mut primary := Interaction.start(input, true)!
	mut sibling := Interaction{
		uri:     primary.uri.all_before_last('/') + '/sibling.v'
		session: primary.session
	}
	primary.open(Probe.new(input.base, primary.uri, 0)!)!
	sibling.open(Probe.new(content, sibling.uri, 0)!)!
	snapshot := Snapshot.new(input.base)!
	offset := input.base.index('Item') or { return error('missing type use') }
	main_point := snapshot.position(offset, .utf16)!
	main_query := '{"textDocument":{"uri":${json2.encode(primary.uri)}},' +
		'"position":${json2.encode(main_point)}}'
	sibling_query := '{"textDocument":{"uri":${json2.encode(sibling.uri)}},' +
		'"position":{"line":1,"character":23}}'
	queries := [main_query, sibling_query]
	uri := primary.uri.all_before_last('/') + '/dep0/item.v'
	range := Range{Position{1, 11}, Position{1, 15}}
	expected := [Location{uri, range}]
	mut samples := []i64{cap: b.iterations}
	for revision in 0 .. b.iterations + 1 {
		change := sibling.change(content + '\n'.repeat(revision % 2), none)
		watch := time.new_stopwatch()
		sibling.notify('textDocument/didChange', change)!
		params := queries[revision % 2]
		payload := primary.request('textDocument/definition', params)!
		elapsed := watch.elapsed().nanoseconds()
		if payload.decode[[]Location]()! != expected {
			panic('interactive: benchmark expectation failed')
		}
		if revision > 0 {
			samples << elapsed
		}
	}
	Latency.report('module-switch/${input.base.len}', samples)
}

fn (b Benchmark) interaction_mode(input InteractionInput, workspace bool) ! {
	methods := [
		'textDocument/documentSymbol',
		'textDocument/definition',
		'textDocument/references',
		'workspace/symbol',
	]
	for method in methods {
		println('interaction workspace=${workspace} method=${method}')
		mut client := Interaction.start(input, workspace)!
		client.run(input, b.iterations, method, .tail)!
	}
	println('interaction workspace=${workspace} mixed=true')
	mut mixed := Interaction.start(input, workspace)!
	mixed.run(input, b.iterations, 'textDocument/definition', .mixed)!
	if os.read_file(input.path)! != input.base {
		panic('interactive: benchmark expectation failed')
	}
	if !workspace {
		return
	}
	payload := mixed.request('workspace/symbol', '{"query":"Unopened"}')!
	symbols := payload.decode[[]SymbolInformation]()!
	if symbols.len != 1 {
		panic('interactive: benchmark expectation failed')
	}
	if symbols[0].name != 'Unopened' {
		panic('interactive: benchmark expectation failed')
	}
	path := input.root + '/unopened/item.v'
	target := TempDir.file_uri(path)!
	if symbols[0].location.uri != target {
		panic('interactive: benchmark expectation failed')
	}
}

fn (b Benchmark) run_reference_candidates() ! {
	fixture := InteractionInput.fixture(100)!
	defer { fixture.root.remove() }
	declaration := 'module dep0\npub struct RareTarget {}'
	content := 'import dep0\nfn use(value dep0.RareTarget) {}'
	paths := [fixture.root + '/dep0/item.v', fixture.path]
	texts := [declaration, content]
	mut expected := []Location{}
	for slot, path in paths {
		os.write_file(path, texts[slot])!
		target := TempDir.file_uri(path)!
		snapshot := Snapshot.new(texts[slot])!
		offset := texts[slot].index('RareTarget') or { -1 }
		if offset < 0 {
			panic('interactive: benchmark expectation failed')
		}
		start := snapshot.position(offset, .utf16)!
		end := snapshot.position(offset + 'RareTarget'.len, .utf16)!
		expected << Location{target, Range{start, end}}
	}
	caller := fixture.root + '/unopened/item.v'
	os.write_file(caller, content)!
	target := TempDir.file_uri(caller)!
	expected << Location{target, expected[1].range}
	input := InteractionInput{ ...fixture, base: content }
	println('reference-candidates modules=100')
	mut client := Interaction.start(input, true)!
	position := json2.encode(expected[1].range.start)
	params := '{"textDocument":{"uri":${json2.encode(client.uri)}},' +
		'"position":${position},"context":{"includeDeclaration":true}}'
	cold := client.reference_sample(params, expected)!
	println('reference-candidates/cold ns=${cold}')
	mut samples := []i64{}
	for _ in 0 .. int_max(20, b.iterations / 100) {
		samples << client.reference_sample(params, expected)!
	}
	Latency.report('reference-candidates/warm', samples)
	encoded := json2.encode(content)
	open := '{"textDocument":{"uri":${json2.encode(client.uri)},' +
		'"version":1,"languageId":"v","text":${encoded}}}'
	client.notify('textDocument/didOpen', open)!
	samples.clear()
	for version in 1 .. int_max(20, b.iterations / 100) + 1 {
		change := client.change(content + '\n// edit ${version}\n', none)
		watch := time.new_stopwatch()
		client.notify('textDocument/didChange', change)!
		client.reference_sample(params, expected)!
		samples << watch.elapsed().nanoseconds()
	}
	Latency.report('reference-candidates/edit+query', samples)
}

fn (b Benchmark) run_workspace_refresh() ! {
	for size in [100, 1000] {
		input := InteractionInput.fixture(size)!
		defer { input.root.remove() }
		b.workspace_refresh(input, size)!
	}
}

fn (b Benchmark) workspace_refresh(input InteractionInput, size int) ! {
	println('workspace-refresh modules=${size}')
	mut client := Interaction.start(input, true)!
	path := input.root + '/unopened/refreshed.v'
	target := TempDir.file_uri(path)!
	uri := json2.encode(target)
	mut samples := []i64{}
	for slot in 0 .. int_max(20, b.iterations / 100) {
		kind := slot % 3 + 1
		if kind == 3 {
			os.rm(path)!
		}
		if kind != 3 {
			os.write_file(path, 'struct Refreshed${slot} {}')!
		}
		params := '{"changes":[{"uri":${uri},"type":${kind}}]}'
		watch := time.new_stopwatch()
		client.notify('workspace/didChangeWatchedFiles', params)!
		response := client.request('workspace/symbol', '{"query":"Refreshed"}')!
		samples << watch.elapsed().nanoseconds()
		rows := response.decode[[]SymbolInformation]()!
		if rows.len != int(kind != 3) {
			panic('interactive: benchmark expectation failed')
		}
		if kind == 3 {
			continue
		}
		if rows[0].name != 'Refreshed${slot}' {
			panic('interactive: benchmark expectation failed')
		}
	}
	Latency.report('workspace-refresh/update+query', samples)
}

fn (b Benchmark) run_memory() ! {
	input := InteractionInput.fixture(1)!
	defer { input.root.remove() }
	for workspace in [false, true] {
		b.memory_mode(input, workspace)!
	}
}

fn (b Benchmark) memory_mode(input InteractionInput, workspace bool) ! {
	mut client := Interaction.start(input, workspace)!
	client.request('workspace/symbol', '{"query":"Unopened"}')!
	snapshot := Snapshot.new(input.base)!
	offset := input.base.index('Item') or { return error('missing type use') }
	point := snapshot.position(offset, .utf16)!
	target_uri := client.uri.all_before_last('/') + '/dep0/item.v'
	range := Range{Position{1, 11}, Position{1, 15}}
	expected := [Location{target_uri, range}]
	mut closed := uint(0)
	mut peak := uint(0)
	for round in 0 .. b.iterations {
		uri := client.uri.all_before_last('/') + '/virtual_${round}.v'
		mut document := Interaction{ uri: uri, session: client.session }
		document.open(Probe.new(input.base, uri, 0)!)!
		params := '{"textDocument":{"uri":${json2.encode(uri)}},' +
			'"position":${json2.encode(point)}}'
		result := document.request('textDocument/definition', params)!
		if result.decode[[]Location]()! != expected {
			panic('interactive: benchmark expectation failed')
		}
		active := gc_memory_use()
		if active > peak {
			peak = active
		}
		identifier := '{"textDocument":{"uri":${json2.encode(uri)}}}'
		document.notify('textDocument/didClose', identifier)!
		gc_collect()
		current := gc_memory_use()
		if round == 0 {
			closed = current
		}
		closed = current
	}
	println('memory workspace=${workspace} cycles=${b.iterations}')
	println('gc_peak_bytes=${peak} last_closed_gc_bytes=${closed}')
}
