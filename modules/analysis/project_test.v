module analysis

import modules.testkit.tokens { Highlights }
import modules.testkit.semantic { ProjectModel }
import modules.task { Control }
import modules.project {
	BuildConfig,
	Discovery,
	Membership,
	SourceSelection,
	Module,
	Workspace,
}
import modules.testkit.io { Memory }
import modules.hir { Span }
import modules.storage { CacheEntry }
import modules.text { Edit }
import modules.vfs { FileId, Store, View }

fn region_entry[T](source Source, selection T) ?&CacheEntry[RegionMemo] {
	region := $if T is int { Span{selection, selection} } $else { selection }
	id := source.query_id(region) or { return none }
	return source.queries.cached(id)
}

fn project_source(view View, mut registry analysis.Files) Source {
	registry.parse(view, .file) or { panic(err) }
	return registry.source(view) or { panic(err) }
}

fn (mut projects Projects) snapshot(input Workspace, base &Project) !&Project {
	membership := Membership.load(mut projects.files.store, input)!
	projects.files.seed(input.files)
	return projects.workspace(membership.groups[0], base)
}

fn test_oversized_region_keeps_reusable_syntax_and_other_bodies() {
	small := 'fn small(seed int) { use(seed) }'
	calls := 'use(seed)\n'.repeat(128)
	content := small + '\nfn large(seed int) {\n' + calls + '}'
	mut store := &Store{}
	id := store.open('untitled:oversized', 1, content)!
	mut files := Files.new(store)
	source := files.source(store.view(id)!)!
	first := content.index('use(seed)')? + 5
	last := content.last_index('use(seed)')? + 5
	source.completions(first, 8)!
	older := region_entry(source, first)?.value.prepared?
	old_cost := files.bodies.cost
	source.completions(last, 8)!
	entry := region_entry(source, last)?
	tree := entry.value.parsed?.tree
	syntax_cost := tree.packed_bytes() + sizeof(RegionEntry)
	limit := old_cost + syntax_cost
	assert entry.value.cache_cost() > limit
	files.budget(limit)
	for _ in 0 .. 2 {
		files.trim()
		assert files.bodies.cost <= limit
		assert entry.value.prepared == none
		assert voidptr(region_entry(source, first)?.value.prepared?) ==
			voidptr(older)
		found := source.completions(last, 8)!
		assert found.candidates.map(it.name) == ['seed']
		assert voidptr(region_entry(source, last)?.value.parsed?.tree) ==
			voidptr(tree)
	}
}

fn test_syntax_regions_do_not_reconstruct_or_retain_unrelated_bodies() {
	mut store := &Store{}
	content := 'fn first() { one() }\nfn second() { two() }'
	id := store.open('untitled:syntax-query', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	snapshot := projects.project(store.view(id)!)!
	source := snapshot.source(id)?
	offset := content.index('two()')?
	region := Span{offset, offset}
	node := source.region(region)!
	assert node.start == content.index('fn second')?
	assert node.end == content.len
	assert node.text() == 'fn second() { two() }'
	again := source.region(region)!
	assert voidptr(again.tree) == voidptr(node.tree)
	assert region_entry(source, content.index('one()')?) == none
	mut nodes := node.walk()
	assert nodes.seek(.call_expression)?.text() == 'two() '
	assert nodes.seek(.unparsed_body) == none
	files.budget(0)
	files.trim()
	assert source.queries.slots.len == 0
	files.clear()
	gc_collect()
	assert node.text() == 'fn second() { two() }'
}

fn test_eof_syntax_queries_do_not_publish_partial_input_as_a_full_parse() {
	mut store := &Store{}
	content := 'fn first(value int) int { return value }\n' +
		'fn last() { first(1) }'
	id := store.open('untitled:eof-query', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	mut snapshot := projects.project(store.view(id)!)!
	source := snapshot.source(id)?
	end := Span{content.len, content.len}
	tree := source.region(end)!.tree
	mut nodes := tree.walk()
	assert nodes.seek(.unparsed_body) == none
	assert source.queries.parsed() == none
	mut cold_projects := Projects.new(Files.new(store))
	cold := cold_projects.project(store.view(id)!)!
	range := Span{0, content.len}
	expected := Highlights.read(cold, id, range)!
	assert Highlights.read(snapshot, id, range)! == expected
	point := Span{content.len, content.len}
	assert source.query_id(point)! != 0
}

fn test_local_queries_reuse_current_full_bindings_and_reject_edited_input() {
	mut store := &Store{}
	uri := 'untitled:aggregate-bindings'
	content := 'fn target() {}\nfn first() { target() }\n' +
		'fn second() { target() }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	mut before := projects.project(store.view(id)!)!
	source := before.source(id)?
	full := source.bind(Span{0, content.len}, before.world)!
	point := content.last_index('target')?
	local := source.bind(Span{point, point}, before.world)!
	assert local.names == full.names
	for invalid in [Span{-1, 0}, Span{1, 0}, Span{0, content.len + 1}] {
		if _ := source.bind(invalid, before.world) {
			assert false, invalid.str()
		}
	}
	assert before.references(id, point).items.len == 3
	updated := content[..point] + 'absent' + content[point + 6..]
	store.change(uri, 2, [Edit{ text: updated }], .utf16)!
	mut after := projects.project(store.view(id)!)!
	assert after.definition(id, point) == none
	assert before.definition(id, point) != none
	assert full.definition_at(point) != none
	assert before.references(id, point).items.len == 3
}

fn test_semantic_reuse_retires_obsolete_regional_parse_inputs() {
	mut store := &Store{}
	uri := 'untitled:regional-input'
	content := 'fn f(value int) int { return value }\nfn next() {}'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	mut before := projects.project(store.view(id)!)!
	point := content.index('return value')? + 7
	bound := before.source(id)?.bind(Span{point, point}, before.world)!

	query := region_entry(before.source(id)?, point)?
	assert query.value.owner.parsed() == none
	region := Span{point, point}
	old_source := before.source(id)?
	parsed := old_source.region(region)!.tree
	updated := content + '\n'
	store.change(uri, 2, [Edit{ text: updated }], .utf16)!
	mut after := projects.project(store.view(id)!)!
	reused := after.source(id)?.bind(Span{point, point}, after.world)!
	reused_body := reused.semantics.bodies[0]
	original_body := bound.semantics.bodies[0]
	assert reused_body.locals == original_body.locals
	assert reused_body.references == original_body.references

	assert reused_body.types == original_body.types
	assert parsed.source == content
	new_source := after.source(id)?
	assert voidptr(new_source.queries) != voidptr(old_source.queries)
	assert new_source.region(region)!.tree.source == updated
	assert old_source.region(region)!.tree.source == content
}

fn test_captured_project_reuses_declarations_and_validates_source_identity() {
	mut store := &Store{}
	content := 'struct Item {}\nfn use(value Item) {}'
	uri := 'file:///app/item.v'
	id := store.set_disk(uri, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	source := files.source(store.view(id)!)!
	modules := [Module[Source]{'app', [source]}]
	before := Project.new(source.view.revision, modules, none)!
	listing := {
		'/app': ['item.v']
	}
	contents := {
		'/app/item.v': content
	}
	mut fs := Memory{ directories: listing, contents: contents }
	fs.directories['/'] = fs.directories.keys().map(it.all_after_last('/'))
	config := BuildConfig.from_platform('linux', 'amd64')!
	roots := ['/app']
	discovery := Discovery{ fs: &fs, config: config }
	workspace := discovery.discover(directories: roots)!
	captured := projects.snapshot(workspace, before)!
	retained := captured.source(id)?
	assert voidptr(retained.index()) == voidptr(source.index())
	offset := content.last_index('Item')?
	expected := before.definition(id, offset)?
	assert captured.definition(id, offset)? == expected
	mut other_store := &Store{}
	other_id := other_store.set_disk('file:///different.v', content)!
	assert other_id == id
	fs.contents['/app/item.v'] = 'struct Other {}\nfn use(value Other) {}'
	updated := discovery.discover(directories: roots)!
	current := projects.snapshot(updated, before)!
	assert current.source(id)?.index().surface.items[0].names == ['Other']
	assert before.source(id)?.view.uri == uri
	assert before.definition(id, offset)? == expected
}

fn test_project_links_pair_text_indices_and_module_inputs() {
	mut store := &Store{}
	lib := store.set_disk('file:///lib.v', 'pub struct Item {}')!
	content := 'import lib as api\nfn f[T](x T) api.Item {}'
	app := store.open('untitled:app', 1, content)!
	mut lib_registry := analysis.Files.new(store)
	mut app_registry := analysis.Files.new(store)
	library := project_source(store.view(lib)!, mut lib_registry)
	client := project_source(store.view(app)!, mut app_registry)
	modules := [
		Module[Source]{'lib', [library]},
		Module[Source]{'app', [client]},
	]
	before := Project.new(client.view.revision, modules, none)!
	offset := content.index('Item')?
	link := before.definition(app, offset)?
	assert link.target.symbol.owner.file == lib
	assert before.source(lib)?.view.uri == 'file:///lib.v'
	assert before.definition(app, -1) == none
	assert before.definition(FileId(999), offset) == none
	store.set_disk('file:///lib.v', '// 中😀\nstruct Item {}')!
	updated := project_source(store.view(lib)!, mut lib_registry)
	reused := app_registry.source(store.view(app)!)!
	assert voidptr(reused.index()) == voidptr(client.index())
	inputs := [
		Module[Source]{'lib', [updated]},
		Module[Source]{'app', [reused]},
	]
	after := Project.new(reused.view.revision, inputs, none)!
	assert after.definition(app, offset) == none
	assert before.definition(app, offset)? == link
	store.close('untitled:app')!
	assert before.source(app)?.view.text.content == content
	assert before.definition(app, offset)? == link
}

fn test_project_construction_rejects_mixed_revisions() {
	mut store := &Store{}
	file := store.open('untitled:input', 1, 'type Alias = int')!
	view := store.view(file)!
	mut registry := analysis.Files.new(store)
	source := registry.source(view)!
	store.change(view.uri, 2, [Edit{ text: 'type Alias = bool' }], .utf16)!
	current := store.view(file)!
	modules := [Module[Source]{'app', [source]}]
	if _ := Project.new(current.revision, modules, none) {
		assert false
	}
	assert source.index().surface.items.len == 1
	if _ := source.range(Span{5, 4}, .utf16) {
		assert false
	}
}

fn test_project_validates_membership_and_allows_empty_modules() {
	mut store := &Store{}
	id := store.open('untitled:x', 1, 'struct Item {}')!
	view := store.view(id)!
	mut registry := analysis.Files.new(store)
	source := project_source(view, mut registry)
	app := Module[Source]{'app', [source]}
	conflicts := [Module[Source]{'app', []}, Module[Source]{'other', [source]}]
	for other in conflicts {
		if _ := Project.new(view.revision, [app, other], none) {
			assert false
		}
	}
	invalid := Module[Source]{'', [source]}
	if _ := Project.new(view.revision, [invalid], none) {
		assert false
	}
	empty := Project.new(view.revision, [Module[Source]{'app', []}], none)!
	assert empty.revision == view.revision
	assert empty.definition(id, 0) == none
}

fn test_project_defers_bodies_and_reuses_queries_across_files() {
	mut store := &Store{}
	first := 'fn first(value int) int { return value }'
	second := 'fn second(value int) int { return value }'
	a := store.set_disk('file:///first.v', first)!
	b := store.set_disk('file:///second.v', second)!
	mut left := analysis.Files.new(store)
	mut right := analysis.Files.new(store)
	one := project_source(store.view(a)!, mut left)
	two := project_source(store.view(b)!, mut right)
	modules := [Module[Source]{'app', [two, one]}]
	snapshot := Project.new(one.view.revision, modules, none)!
	initial := snapshot.source(a)?.queries.cached(0)?
	assert initial.value.parsed != none
	assert initial.value.prepared == none
	assert initial.value.bound == none
	assert snapshot.occurrences == none
	point := first.last_index('value')?
	link := snapshot.definition(a, point)?

	bound := region_entry(snapshot.source(a)?, point)?.value.bound?
	assert bound.semantics.index.file == a
	assert snapshot.references(a, point).items.len == 2
	found := snapshot.references(a, point)
	uses := found.items.filter(it.kind == .reference)
	assert uses.len == 1
	assert snapshot.occurrences == none

	cached := region_entry(snapshot.source(a)?, point)?.value.bound?
	cached_body := cached.semantics.bodies[0]
	original_body := bound.semantics.bodies[0]
	assert voidptr(cached_body) == voidptr(original_body)
	assert snapshot.definition(b, second.last_index('value')?) != none
	second_point := second.last_index('value')?
	second_span := Span{second_point, second_point}

	second_query := region_entry(snapshot.source(b)?, second_span)?.value.bound?
	assert second_query.semantics.index.file == b
	assert bound.in_world(snapshot.world)?.definition_at(point)? == link
	assert snapshot.definition(a, point)? == link
}

fn test_project_revision_reuses_declarations_and_rebinds_current_positions() {
	mut store := &Store{}
	uri := 'file:///revision.v'
	content := 'struct Row {}\nfn make(value Row) Row { return value }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	view := store.view(id)!
	source := files.source(view)!
	initial := [Module[Source]{'app', [source]}]
	before := Project.new(source.view.revision, initial, none)!
	point := content.last_index('value')?
	old := before.definition(id, point)?
	edit := Edit{ text: '// changed\n' + content }
	store.change(uri, 2, [edit], .utf16)!
	current := store.view(id)!
	updated := files.source(current)!
	modules := [Module[Source]{'app', [updated]}]
	after := Project.new(updated.view.revision, modules, before)!
	cold := Project.new(updated.view.revision, modules, none)!
	assert before.definition(id, point)? == old

	inherited := region_entry(before.source(id)?, point)?.value
	inherited_scope := inherited.prepared?.region()?
	assert inherited_scope == Span{content.index('fn make')?, content.len}
	inherited_input := inherited.prepared?
	assert voidptr(inherited.bound?.semantics) == voidptr(inherited_input)
	shift := '// changed\n'.len
	expected := cold.definition(id, point + shift)?
	assert after.definition(id, point + shift)? == expected
	assert after.hover(id, point + shift)?.signature == 'parameter value Row'

	original_query := region_entry(before.source(id)?, point)?
	old_body := original_query.value.bound?.semantics.bodies[0]
	shifted := Span{point + shift, point + shift}

	current_query := region_entry(after.source(id)?, shifted)?
	current_body := current_query.value.bound?.semantics.bodies[0]
	assert current_body.locals == old_body.locals
	assert current_body.references == old_body.references

	assert current_body.types == old_body.types
	assert before.definition(id, point)? == old
	assert before.source(id)?.view.text.content == content
	assert before.definition(FileId(999), 0) == none
}

fn test_local_queries_lower_one_function_and_share_open_syntax() {
	mut store := &Store{}
	uri := 'untitled:regions'
	content := 'fn first(value int) int { return value }\n' +
		'fn second(value int) int { return value }\n' +
		'fn call() { first(1)\nsecond(2) }'
	id := store.open(uri, 1, content)!
	mut registry := Files.new(store)
	parsed := registry.parse(store.view(id)!, .file)!
	source := registry.source(store.view(id)!)!
	modules := [Module[Source]{'app', [source]}]
	snapshot := Project.new(source.view.revision, modules, none)!
	first := content.index('return value')? + 7
	second := content.last_index('return value')? + 7
	assert snapshot.definition(id, first)?.target.selection.start == 9
	first_query := region_entry(source, first)?.value
	before := first_query.bound?
	lines := content.split_into_lines()
	first_scope := first_query.prepared?.region()?
	assert content[first_scope.start..first_scope.end].trim_space() == lines[0]
	assert voidptr(before.semantics) == voidptr(first_query.prepared?)
	assert before.semantics.bodies.len == 1
	first_owner := before.semantics.bodies[0].owner
	assert source.index().item(first_owner)?.names == ['first']
	assert snapshot.definition(id, second) != none
	second_query := region_entry(source, second)?.value
	after := second_query.bound?
	second_scope := second_query.prepared?.region()?
	second_text := content[second_scope.start..second_scope.end]
	assert second_text.trim_space() == lines[1]
	assert voidptr(after.semantics) == voidptr(second_query.prepared?)
	assert after.semantics.bodies.len == 1
	second_owner := after.semantics.bodies[0].owner
	assert source.index().item(second_owner)?.names == ['second']
	assert before.in_world(snapshot.world)?.definition_at(first) != none
	assert after.in_world(snapshot.world)?.definition_at(first) == none
	assert snapshot.definition(id, first) != none

	retained := region_entry(snapshot.source(id)?, first)?.value.bound?
	assert voidptr(retained.semantics) == voidptr(before.semantics)
	assert retained.names == before.names
	uses := snapshot.references(id, content.index('first(1)')?)
	assert uses.items.len == 2
	assert uses.items[0].range.start == content.index('first(')?
	assert uses.items[1].range.start == content.index('first(1)')?
}

fn test_region_queries_equal_full_binding_at_every_identifier() {
	mut store := &Store{}
	content := 'struct Box[T] { value T\nother T = make[T]() }\n' +
		'fn make[T]() T { return T{} }\n' +
		'const handler = fn (n int) int { return n }\n' +
		'enum Mode { first\nsecond = int(first) + 1 }\n' +
		'__global ( total int = handler(1) )\n' +
		'$if linux { fn use[T](x Box[T]) T { return x.value } }\n'
	id := store.open('untitled:all-regions', 1, content)!
	mut registry := Files.new(store)
	parsed := registry.parse(store.view(id)!, .file)!
	source := registry.source(store.view(id)!)!
	modules := [Module[Source]{'app', [source]}]
	snapshot := Project.new(source.view.revision, modules, none)!
	root := parsed.syntax.tree.root()
	whole := source.index().lower(root)!
	bindings := snapshot.world.bind_source(whole)!
	for node in parsed.syntax.tree.walk() {
		if node.kind != .token || node.token != .identifier { continue }
		expected := bindings.definition_at(node.start)
		assert snapshot.definition(id, node.start) == expected, node.text()
	}
}

fn test_closed_sources_release_shared_syntax_and_disk_queries_stay_bounded() {
	mut store := &Store{}
	uri := 'file:///syntax-lifetime.v'
	content := 'fn value(n int) int { return n }'
	id := store.set_disk(uri, content)!
	mut registry := Files.new(store)
	mut projects := Projects.new(registry)
	disk := project_source(store.view(id)!, mut registry)
	assert disk.queries.syntax.tree.root().text() == content
	store.open(uri, 1, content)!
	reused := registry.source(store.view(id)!)!
	assert reused.view.version? == 1
	assert voidptr(reused.view.text) == voidptr(disk.view.text)
	opened := project_source(store.view(id)!, mut registry)
	assert opened.queries.syntax.tree.root().text() == content
	before := projects.project(opened.view)!
	assert before.definition(id, content.last_index('n }')?) != none
	store.close(uri)!
	projects.retain_open()
	closed := project_source(store.view(id)!, mut registry)
	assert closed.queries.syntax.tree.root().text() == content
	assert opened.queries.syntax.tree.root().text() == content
	snapshot := projects.project(closed.view)!
	initial := snapshot.source(id)?.queries.cached(0)?
	assert initial.value.parsed != none
	assert initial.value.prepared == none
	assert initial.value.bound == none
	assert snapshot.definition(id, content.last_index('n }')?) != none
	assert snapshot.source(id)?.queries.syntax.tree.root().text() == content
	point := content.last_index('n }')?

	query := region_entry(snapshot.source(id)?, point)?.value
	assert query.prepared?.region()? == Span{0, content.len}
	assert voidptr(query.bound?.semantics) == voidptr(query.prepared?)
}

fn test_unchanged_body_reuses_hir_but_rebinds_dependency_positions() {
	mut store := &Store{}
	library := 'pub struct Row {}'
	content := 'import lib\nfn read(value lib.Row) lib.Row { return value }'
	lib := store.set_disk('file:///rows.v', library)!
	app := store.open('untitled:reader', 1, content)!
	mut lib_registry := analysis.Files.new(store)
	mut app_registry := analysis.Files.new(store)
	dependency := project_source(store.view(lib)!, mut lib_registry)
	client := project_source(store.view(app)!, mut app_registry)
	app_module := Module[Source]{'app', [client]}
	lib_module := Module[Source]{'lib', [dependency]}
	inputs := [app_module, lib_module]
	before := Project.new(client.view.revision, inputs, none)!
	point := content.index('Row')?
	old := before.definition(app, point)?
	prepared := before.source(app)?.bind(Span{point, point}, before.world)!
	body := prepared.semantics.bodies[0]
	store.set_disk('file:///rows.v', '// shifted\n' + library)!
	updated := project_source(store.view(lib)!, mut lib_registry)
	reused := app_registry.source(store.view(app)!)!
	current_app := Module[Source]{'app', [reused]}
	current_lib := Module[Source]{'lib', [updated]}
	changed := [current_app, current_lib]
	after := Project.new(reused.view.revision, changed, before)!
	current := after.definition(app, point)?
	rebound := after.source(app)?.bind(Span{point, point}, after.world)!
	current_body := rebound.semantics.bodies[0]
	assert voidptr(current_body) == voidptr(body)
	assert current.target.selection.start == old.target.selection.start + 11
	assert before.definition(app, point)? == old
	isolated := Project.new(client.view.revision, [inputs[0]], before)!
	assert isolated.definition(app, point) == none
}

fn test_whole_file_queries_rebuild_current_positions_and_binding_targets() {
	mut store := &Store{}
	uri := 'untitled:whole-file'
	content := 'struct Row {}\nfn first(x Row) Row { return x }\n' +
		'fn second(y Row) Row { return y }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	view := store.view(id)!
	source := files.source(view)!
	inputs := [Module[Source]{'app', [source]}]
	before := Project.new(view.revision, inputs, none)!
	Highlights.read(before, id, Span{0, content.len})!
	old := before.source(id)?.queries.cached(0)?.value.bound?
	assert old.semantics.region() == none
	updated_text := '// moved\n' + content
	store.change(uri, 2, [Edit{ text: updated_text }], .utf16)!
	current := store.view(id)!
	updated_source := files.source(current)!
	changed := [Module[Source]{'app', [updated_source]}]
	after := Project.new(current.revision, changed, before)!
	cold := Project.new(current.revision, changed, none)!
	range := Span{0, updated_text.len}
	actual := Highlights.read(after, id, range)!
	assert actual == Highlights.read(cold, id, range)!
	bound := after.source(id)?.queries.cached(0)?.value.bound?
	assert bound.semantics.region() == none
	assert bound.semantics.bodies.len == 2
	for slot, body in bound.semantics.bodies {
		previous := old.semantics.bodies[slot]
		assert body.locals == previous.locals
		assert body.references == previous.references

		assert body.types == previous.types
	}
	assert old.in_world(after.world) == none
	cached := bound.in_world(cold.world)?
	rebuilt := after.world.bind_source(bound.semantics)!
	assert cached.names == rebuilt.names
	point := updated_text.last_index('return y')? + 7
	assert after.definition(id, point)? == cold.definition(id, point)?
}

fn test_equal_body_facts_do_not_prove_uniform_source_relocation() {
	mut store := &Store{}
	uri := 'untitled:body-mapping'
	content := 'fn read() { value := 1\nuse(value) }'
	id := store.open(uri, 1, content)!
	mut registry := analysis.Files.new(store)
	source := project_source(store.view(id)!, mut registry)
	inputs := [Module[Source]{'app', [source]}]
	before := Project.new(source.view.revision, inputs, none)!
	point := content.last_index('value')?
	old := before.definition(id, point)?

	previous := region_entry(before.source(id)?, point)?.value.bound?
	modified := content.replace('use(value)', '// 中😀\nuse(value)')
	store.change(uri, 2, [Edit{ text: modified }], .utf16)!
	updated := project_source(store.view(id)!, mut registry)
	changed := [Module[Source]{'app', [updated]}]
	after := Project.new(updated.view.revision, changed, before)!
	current := after.definition(id, modified.last_index('value')?)?
	assert current.target == old.target
	assert current.source.start == modified.last_index('value')?
	modified_point := modified.last_index('value')?
	modified_span := Span{modified_point, modified_point}

	bound := region_entry(after.source(id)?, modified_span)?.value.bound?
	left := previous.semantics.bodies[0]
	right := bound.semantics.bodies[0]
	assert left.locals == right.locals
	assert left.references == right.references

	assert left.types == right.types
	assert voidptr(left) != voidptr(right)
	assert before.definition(id, point)? == old
}

fn test_region_identity_survives_insertion_before_its_declaration() {
	mut store := &Store{}
	uri := 'untitled:region-slot'
	content := 'fn target(value int) int { return value }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	view := store.view(id)!
	source := files.source(view)!
	modules := [Module[Source]{'app', [source]}]
	before := Project.new(source.view.revision, modules, none)!
	point := content.last_index('value')?
	original := before.definition(id, point)?

	cached := region_entry(before.source(id)?, point)?.value.bound?
	prefix := 'fn inserted() {}\n'
	store.change(uri, 2, [Edit{ text: prefix + content }], .utf16)!
	view_after := store.view(id)!
	changed := files.source(view_after)!
	updated := [Module[Source]{'app', [changed]}]
	after := Project.new(changed.view.revision, updated, before)!
	input := changed.queries
	fresh := &Regions{ revision: input.revision, syntax: input.syntax }
	uncached := Source{ ...changed, queries: fresh }
	cold_inputs := [Module[Source]{'app', [uncached]}]
	cold := Project.new(changed.view.revision, cold_inputs, none)!
	expected := cold.definition(id, point + prefix.len)?
	assert after.definition(id, point + prefix.len)? == expected
	shifted := Span{point + prefix.len, point + prefix.len}

	current := region_entry(after.source(id)?, shifted)?.value.bound?
	assert before.definition(id, point)? == original
	region := Span{prefix.len, prefix.len + content.len}
	assert current.semantics.region()? == region
	previous_body := cached.semantics.bodies[0]
	queried_body := current.semantics.bodies[0]
	assert queried_body.locals == previous_body.locals
	assert queried_body.references == previous_body.references

	assert queried_body.types == previous_body.types
	assert cached.semantics.region()? == Span{0, content.len}
}

fn test_completion_and_calls_expand_only_the_requested_function() {
	mut store := &Store{}
	content := 'fn first(alpha int) { use(alpha) }\n' +
		'fn second(beta int) { first(beta) }'
	id := store.open('untitled:lazy-functions', 1, content)!
	view := store.view(id)!
	mut registry := Files.new(store)
	parsed := registry.parse(view, .declarations)!
	source := registry.source(view)!
	modules := [Module[Source]{'app', [source]}]
	snapshot := Project.new(view.revision, modules, none)!
	first := content.index('use(alpha)')? + 4
	completion := source.completions(first, 128)!
	assert completion.candidates[0].name == 'alpha'
	before := region_entry(source, first)?.value.prepared?
	assert source.queries.parsed() == none
	expanded_first := source.region(Span{first, first})!
	mut outlined := expanded_first.tree.walk()
	assert outlined.seek(.unparsed_body) == none
	assert expanded_first.start == 0
	second := content.index('first(beta)')? + 6
	site := source.call(second)?
	help := site.signature(snapshot)?
	assert help.signature == 'fn first(alpha int)'

	after := region_entry(snapshot.source(id)?, second)?.value.bound?
	assert source.queries.parsed() == none
	expanded_second := source.region(Span{second, second})!
	mut remaining := expanded_second.tree.walk()
	assert remaining.seek(.unparsed_body) == none
	assert expanded_second.start == content.index('fn second')?
	assert before.bodies.len == 1
	assert after.semantics.bodies.len == 1
	assert snapshot.occurrences == none
	assert snapshot.source(id)?.queries.syntax == parsed.syntax
}

fn test_binding_uses_body_prepared_by_lexical_query_after_edit() {
	mut store := &Store{}
	uri := 'untitled:prepare-once'
	content := 'fn f(seed int) { value := seed\nuse(value) }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	before := projects.project(store.view(id)!)!
	before.definition(id, content.last_index('value')?)?
	changed := content.replace('value', 'renamed')
	store.change(uri, 2, [Edit{ text: changed }], .utf16)!
	after := projects.project(store.view(id)!)!
	offset := changed.last_index('renamed')?
	source := after.source(id)?
	source.local(offset, none)?
	prepared := region_entry(source, offset)?.value.prepared?
	after.definition(id, offset)?

	bound := region_entry(after.source(id)?, offset)?.value.bound?
	assert voidptr(bound.semantics.bodies[0]) ==
		voidptr(prepared.bodies[0])
}

fn test_project_queries_validate_actual_inputs_and_preserve_old_snapshots() {
	mut store := &Store{}
	content := 'import dep\nfn f(value dep.Row) { value.cell }'
	app := store.open('untitled:app', 1, content)!
	dep := store.set_disk('file:///dep.v', 'pub struct Row { pub: cell int }')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	inputs := [Module[FileId]{'app', [app]}, Module[FileId]{'dep', [dep]}]
	projects.install(SourceSelection{}.membership([inputs]))
	before := projects.project(store.view(app)!)!
	point := content.index('cell')?
	link := before.definition(app, point)?
	store.open('untitled:outside', 1, 'import absent\nfn other() {}')!
	unchanged := projects.project(store.view(app)!)!
	assert voidptr(unchanged.world) == voidptr(before.world)
	assert unchanged.definition(app, point)? == link
	store.set_disk('file:///dep.v', 'pub struct Row { pub: renamed int }')!
	after := projects.project(store.view(app)!)!
	assert after.definition(app, point) == none
	assert before.definition(app, point)? == link
	store.remove_disk('file:///dep.v')
	if _ := projects.project(store.view(app)!) {
		assert false
	}
	assert voidptr(projects.cached(app)?) == voidptr(after)
}

fn test_local_and_project_queries_share_body_facts() {
	mut store := &Store{}
	content := 'fn f(seed int) { value := seed\nuse(value) }'
	id := store.open('untitled:shared-body', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	point := content.last_index('value')?
	source := files.source(store.view(id)!)!
	local := source.local(point, none)?
	assert projects.projects.len == 0
	prepared := region_entry(source, point)?.value.prepared?
	snapshot := projects.project(store.view(id)!)!
	assert snapshot.definition(id, point)? == local.link

	bound := region_entry(snapshot.source(id)?, point)?.value.bound?
	original := prepared.bodies[0]
	assert voidptr(bound.semantics.bodies[0]) == voidptr(original)
}

fn test_internal_trivia_preserves_body_facts_with_current_locations() {
	content := 'fn f(seed int) int { value := seed\nreturn value+seed }'
	variants := [
		content.replace('value :=', '/* 中😀 */ value :='),
		content.replace('return value', '// 中😀\nreturn  value'),
		content.replace('seed\n', 'seed /* 中😀 */\n\n'),
		content.replace('value+seed', 'value /* 中😀 */ + /* gap */ seed'),
	]
	mut store := &Store{}
	uri := 'untitled:body-map'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	before := projects.project(store.view(id)!)!
	point := content.last_index('value')?
	before.definition(id, point)?

	original := region_entry(before.source(id)?, point)?.value.bound?
	for version, text in variants {
		store.change(uri, i32(version + 2), [Edit{ text: text }], .utf16)!
		after := projects.project(store.view(id)!)!
		offset := text.last_index('value')?
		fresh_files := Files.new(store)
		mut fresh := Projects.new(fresh_files)
		cold := fresh.project(store.view(id)!)!
		points := [offset, text.last_index('seed')?]
		ProjectModel{after}.verify_fresh(cold, id, points)?

		query := region_entry(after.source(id)?, offset)?.value.bound?
		queried_body := query.semantics.bodies[0]
		expected_body := original.semantics.bodies[0]
		assert queried_body.locals == expected_body.locals
		assert queried_body.references == expected_body.references

		assert queried_body.types == expected_body.types
		assert after.references(id, offset) ==
			cold.references(id, offset)
	}
}

fn test_accounting_covers_query_graphs_and_releases_closed_owners() {
	content := 'struct Row { value int }\ntype Alias = Row\n' +
		'fn f(row Alias) int { copy := row\nreturn copy.value }'
	mut store := &Store{}
	uri := 'untitled:accounting'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	initial := files.len()
	snapshot := projects.project(store.view(id)!)!
	loaded := files.len()
	assert loaded > initial
	point := content.last_index('value')?
	expected := snapshot.definition(id, point)?
	snapshot.references(id, point)
	queried := files.bodies.cost
	assert queried > 0
	for version in 2 .. 30 {
		updated := '// 中😀\n'.repeat(version % 3) + content
		store.change(uri, version, [Edit{ text: updated }], .utf16)!
		current := projects.project(store.view(id)!)!
		current.definition(id, updated.last_index('value')?)?
		assert files.bodies.cost <= queried * 4
	}
	assert snapshot.definition(id, point)? == expected
	store.close(uri)!
	projects.retain_open()
	assert files.len() < loaded
	assert snapshot.definition(id, point)? == expected
}

fn test_empty_modules_do_not_determine_project_identity() {
	mut store := &Store{}
	id := store.open('untitled:empty-root', 1, 'fn f() {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	empty := Module[FileId]{'empty', []}
	root := Module[FileId]{'root', [id]}
	projects.install(SourceSelection{}.membership([[empty, root]]))
	first := projects.project(store.view(id)!)!
	second := projects.project(store.view(id)!)!
	assert voidptr(first) == voidptr(second)
	assert first.source(id) != none
}

fn test_document_versions_do_not_invalidate_semantic_projects() {
	mut store := &Store{}
	uri := 'untitled:version-projection'
	content := 'fn f(seed int) { value := seed\nuse(value) }'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	before := projects.project(store.view(id)!)!
	point := content.last_index('value')?
	expected := before.definition(id, point)?
	for version in 2 .. 12 {
		store.change(uri, version, [Edit{ text: content }], .utf16)!
		after := projects.project(store.view(id)!)!
		assert voidptr(before) == voidptr(after)
		assert after.definition(id, point)? == expected
		assert store.version(id)! == version
	}
}

fn test_trivia_mapping_preserves_incomplete_body_bounds() {
	content := 'fn f(seed int) { value := seed\nreturn value'
	mut store := &Store{}
	uri := 'untitled:incomplete-map'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	before := projects.project(store.view(id)!)!
	point := content.last_index('value')?
	expected := before.definition(id, point)?
	updated := content + ' /* 中😀 */\n'
	store.change(uri, 2, [Edit{ text: updated }], .utf16)!
	after := projects.project(store.view(id)!)!
	assert after.definition(id, point)? == expected
	source := after.source(id)?
	prepared := source.prepare(Span{point, point}, Control{})!.region
	assert prepared.bodies[0].range.end == updated.len
	result := source.completions(updated.len, 128)!
	assert result.candidates.map(it.name) == ['seed', 'value']
}

fn test_body_input_changes_reuse_equal_declarations_and_positions() {
	content := 'fn f(seed int) { first := seed\nuse(first) }'
	mut store := &Store{}
	uri := 'untitled:body-input'
	id := store.open(uri, 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	original := store.view(id)!
	before := projects.project(original)!
	point := content.last_index('first')?
	expected := before.definition(id, point)?
	positions := before.source(id)?.index().surface.origins
	changed := content.replace('first :=', 'other :=')
	store.change(uri, 2, [Edit{ text: changed }], .utf16)!
	view := store.view(id)!
	after := projects.project(view)!
	assert after.source(id)?.index().surface.origins == positions
	assert after.world.same_declarations(before.world)
	assert after.definition(id, point) == none
	assert before.source(id)?.view.text.content == content
	assert after.source(id)?.view.text.content == changed
	assert before.definition(id, point)? == expected
	assert after.definition(id, point) == none
}

fn test_workspace_queries_refresh_only_changed_inputs_and_membership() {
	mut store := &Store{}
	content := 'import dep\nfn main() { dep.target() }\n'
	app_uri := 'file:///app/main.v'
	dep_uri := 'file:///dep/lib.v'
	app := store.open(app_uri, 1, content)!
	dep := store.set_disk(dep_uri, 'pub fn target() {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	listing := {
		'/':    ['app', 'dep', 'lib']
		'/app': ['main.v']
		'/dep': ['lib.v']
	}
	contents := {
		'/app/main.v': content
		'/dep/lib.v':  'pub fn target() {}'
	}
	mut fs := Memory{ directories: listing, contents: contents }
	fs.directories['/'] = fs.directories.keys().map(it.all_after_last('/'))
	config := BuildConfig.from_platform('linux', 'amd64')!
	roots := ['/app', '/dep']
	discovery := Discovery.new(&fs, config, ['/'])!
	workspace := discovery.discover(directories: roots)!
	projects.install(Membership.load(mut store, workspace)!)
	local := projects.project(store.view(app)!)!
	before := projects.snapshot(workspace, local)!
	assert voidptr(before) == voidptr(local)
	offset := content.index('target')?
	link := before.definition(app, offset)?
	assert link.target.symbol.owner.file == dep
	mut hidden := workspace.groups[0].clone()
	original := hidden[1]
	hidden[1] = Module[string]{'unrelated', original.files}
	isolated := Workspace{ ...workspace, groups: [hidden] }
	if _ := projects.snapshot(isolated, local) {
		assert false, 'reused a graph with a missing import target'
	}
	assert local.definition(app, offset)? == link
	store.open('untitled:unrelated', 1, 'fn other() {}')!
	unchanged := projects.snapshot(workspace, local)!
	assert voidptr(unchanged) == voidptr(before)
	edited := content.replace('{ dep.target()', '{dep.target( )')
	store.change(app_uri, 2, [Edit{none, edited}], .utf16)!
	body := projects.snapshot(workspace, local)!
	assert body.world.same_declarations(before.world)
	assert body.definition(app, offset)?.target == link.target
	fs.contents['/dep/lib.v'] = 'pub fn renamed() {}'
	changed := discovery.discover(directories: roots)!
	after := projects.snapshot(changed, local)!
	assert after.definition(app, offset) == none
	assert before.definition(app, offset)? == link
	fs.directories['/dep'] = ['lib.v', 'extra.v']
	fs.contents['/dep/extra.v'] = 'pub fn target() {}'
	expanded := discovery.discover(directories: roots)!
	current := projects.snapshot(expanded, local)!
	extra := store.id('file:///dep/extra.v')?
	assert current.definition(app, offset)?.target.symbol.owner.file == extra
	assert after.definition(app, offset) == none
}

fn test_project_budget_releases_inactive_graphs_and_preserves_snapshots() {
	mut store := &Store{}
	content := 'fn use(value int) { other(value) }'
	a := store.open('untitled:left', 1, content)!
	b := store.open('untitled:right', 1, content)!
	large := 'pub fn member() {}\n'.repeat(256)
	left := store.set_disk('file:///left.v', large)!
	right := store.set_disk('file:///right.v', large)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	first := [Module[FileId]{'left', [a, left]}]
	second := [Module[FileId]{'right', [b, right]}]
	projects.install(SourceSelection{}.membership([first, second]))
	files.budget(4096)
	before := projects.project(store.view(a)!)!
	parsed := files.cached(left)?
	offset := content.last_index('value')?
	expected := before.definition(a, offset)?
	current := projects.project(store.view(b)!)!
	projects.trim()
	assert a !in projects.projects
	assert voidptr(projects.cached(b)?) == voidptr(current)
	assert voidptr(files.cached(left)?) == voidptr(parsed)
	assert files.cached(right) != none
	assert before.definition(a, offset)? == expected
	assert files.cached(a) != none
	assert files.cached(b) != none
	reloaded := projects.project(store.view(a)!)!
	assert reloaded.definition(a, offset)? == expected
	projects.trim()
	assert b !in projects.projects
	assert voidptr(files.cached(left)?) == voidptr(parsed)
	store.close('untitled:right')!
	projects.retain_open()
	assert files.cached(right) == none
	assert files.cached(left) != none
}

fn test_switching_roots_reuses_whole_file_bindings_within_budget() {
	mut store := &Store{}
	header := 'fn consume(value int) {}\n'
	calls := 'consume(42)\n'.repeat(128)
	code := header + 'fn run() {\n' + calls + '}'
	app := store.open('untitled:large', 1, code)!
	small := store.open('untitled:small', 1, 'fn idle() {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	range := Span{0, code.len}
	view := store.view(app)!
	files.parse(view, .file)!
	before := projects.project(view)!
	Highlights.read(before, app, range)!
	source := before.source(app)?
	bound := source.queries.cached(0)?.value.bound?
	cost := files.bodies.cost
	files.budget(cost)
	projects.project(store.view(small)!)!
	projects.trim()
	assert files.bodies.cost == cost
	after := projects.project(view)!
	assert voidptr(after) == voidptr(before)
	hints := after.inlay_hints(app, range)!
	assert hints.len == 128
	assert hints.all(it.label == 'value')
	current := source.queries.cached(0)?.value.bound?
	assert voidptr(current.semantics) == voidptr(bound.semantics)
}

fn test_switching_to_dependencies_and_peers_keeps_the_large_project() {
	mut store := &Store{}
	decls := []string{len: 512, init: 'fn f_${index}() {}'}
	app := store.open('untitled:app', 1, decls.join('\n'))!
	dep := store.open('untitled:dep', 1, 'pub struct Item {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	files.budget(4096)
	library := Module[FileId]{'lib', [dep]}
	parent := [Module[FileId]{'app', [app]}, library]
	projects.install(SourceSelection{}.membership([parent]))
	before := projects.project(store.view(app)!)!
	projects.install(SourceSelection{}.membership([[library]]))
	focused := projects.project(store.view(dep)!)!
	assert focused.source(app) == none
	projects.trim()
	assert voidptr(projects.cached(app)?) == voidptr(before)
	peer := store.open('untitled:peer', 1, 'fn peer() {}')!
	current := projects.project(store.view(peer)!)!
	projects.trim()
	assert voidptr(projects.cached(app)?) == voidptr(before)
	assert voidptr(projects.cached(dep)?) == voidptr(focused)
	files.budget(0)
	projects.trim()
	assert projects.cached(app) == none
	assert projects.cached(dep) == none
	assert voidptr(projects.cached(peer)?) == voidptr(current)
	assert before.source(dep) != none
}

fn test_body_dependencies_retain_only_the_member_scope_that_was_read() {
	fields := []string{len: 8192, init: 'field${index} int'}
	unrelated := 'struct Unrelated {\n' + fields.join('\n') + '\n}\n'
	content := unrelated + 'struct Row { cell int }\n' +
		'fn use(row Row) { row.cell }'
	mut store := &Store{}
	id := store.open('untitled:member-dependencies', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	snapshot := projects.project(store.view(id)!)!
	point := content.last_index('cell')?
	expected := snapshot.definition(id, point)?
	source := snapshot.source(id)?
	query := region_entry(source, point)?
	before := query.value.bound?
	files.budget(16 * 1024)
	projects.trim()
	retained := region_entry(source, point)?
	assert voidptr(retained.value.bound?.semantics) == voidptr(before.semantics)
	assert retained.value.bound?.names == before.names
	assert snapshot.definition(id, point)? == expected
}

fn test_module_root_changes_retire_previous_input_owners() {
	mut store := &Store{}
	content := 'fn use(value int) { other(value) }'
	app := store.open('file:///app/main.v', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	base := [Module[FileId]{'app', [app]}]
	projects.install(SourceSelection{}.membership([base]))
	before := projects.project(store.view(app)!)!
	point := content.last_index('value')?
	expected := before.definition(app, point)?
	for index in 0 .. 20 {
		uri := 'file:///app/first${index}.v'
		first := store.set_disk(uri, 'fn extra() {}')!
		inputs := [Module[FileId]{'app', [first, app]}]
		projects.install(SourceSelection{}.membership([inputs]))
		added := projects.project(store.view(app)!)!
		assert added.definition(app, point)? == expected
		assert projects.projects.len == 1
		store.remove_disk(uri)
		projects.install(SourceSelection{}.membership([base]))
		removed := projects.project(store.view(app)!)!
		assert removed.definition(app, point)? == expected
		assert projects.projects.len == 1
		assert files.cached(first) == none
	}
	assert before.definition(app, point)? == expected
}

fn test_project_budget_charges_inputs_no_longer_owned_by_files() {
	mut store := &Store{}
	content := 'import lib\nfn use() { lib.target() }'
	a := store.open('file:///left/main.v', 1, content)!
	b := store.open('file:///right/main.v', 1, content)!
	uri := 'file:///lib/item.v'
	small := 'pub fn target() {}'
	large := small + ' '.repeat(256 * 1024)
	lib := store.set_disk(uri, large)!
	dependency := Module[FileId]{'lib', [lib]}
	left := [Module[FileId]{'left', [a]}, dependency]
	right := [Module[FileId]{'right', [b]}, dependency]
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	projects.install(SourceSelection{}.membership([left, right]))
	files.budget(64 * 1024)
	before := projects.project(store.view(a)!)!
	point := content.index('target')?
	expected := before.definition(a, point)?
	projects.project(store.view(b)!)!
	projects.trim()
	assert a in projects.projects
	store.open(uri, 1, large)!
	projects.project(store.view(b)!)!
	projects.trim()
	assert a in projects.projects
	store.close(uri)!
	store.set_disk(uri, small)!
	projects.project(store.view(b)!)!
	projects.trim()
	assert a !in projects.projects
	assert before.definition(a, point)? == expected
}

fn test_shared_snapshot_candidates_retire_with_their_actual_owner() {
	mut store := &Store{}
	a := store.open('untitled:owner-a', 1, 'fn a() {}')!
	b := store.open('untitled:owner-b', 1, 'fn b() {}')!
	shared := store.set_disk('file:///shared.v', 'fn shared() {}')!
	one := Module[FileId]{'one', [a]}
	two := Module[FileId]{'two', [b]}
	library := Module[FileId]{'library', [shared]}
	one_group := [one, library]
	two_group := [two, library]
	membership := SourceSelection{}.membership([one_group, two_group])
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	projects.install(membership)
	first := projects.project(store.view(a)!)!
	second := projects.project(store.view(b)!)!
	assert first.source(shared) != none
	assert second.source(shared) != none
	store.close('untitled:owner-a')!
	projects.retain_open()
	assert a !in projects.projects
	assert projects.cached(b)?.source(shared) != none
	projects.install(SourceSelection{}.membership([[two]]))
	projects.project(store.view(b)!)!
	assert projects.cached(b)?.source(shared) == none
	assert second.source(shared) != none
}

fn test_local_query_preserves_inputs_of_the_installed_namespace() {
	mut store := &Store{}
	a := store.open('untitled:module-a', 1, 'fn a() {}')!
	b := store.open('untitled:module-b', 1, 'fn b() {}')!
	dependency := store.set_disk('file:///dependency.v', 'fn dep() {}')!
	app := Module[FileId]{'app', [a, b]}
	library := Module[FileId]{'library', [dependency]}
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	projects.install(SourceSelection{}.membership([[app, library]]))
	before := projects.project(store.view(a)!)!
	parsed := files.cached(dependency)?
	projects.project(store.view(b)!)!
	after := projects.cached(a)?
	assert voidptr(after) == voidptr(before)
	assert voidptr(files.cached(dependency)?) == voidptr(parsed)
	projects.project(store.view(b)!)!
	assert voidptr(files.cached(dependency)?) == voidptr(parsed)
}

fn test_aggregate_queries_own_inputs_across_interactive_project_switches() {
	mut store := &Store{}
	content := 'import dep\nfn use() { dep.target() }'
	app_uri := 'file:///app/main.v'
	dep_uri := 'file:///dep/lib.v'
	app := store.set_disk(app_uri, content)!
	dep := store.set_disk(dep_uri, 'pub fn target() {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	local := projects.project(store.view(app)!)!
	listing := {
		'/':    ['app', 'dep', 'lib']
		'/app': ['main.v']
		'/dep': ['lib.v']
	}
	contents := {
		'/app/main.v': content
		'/dep/lib.v':  'pub fn target() {}'
	}
	mut fs := Memory{ directories: listing, contents: contents }
	fs.directories['/'] = fs.directories.keys().map(it.all_after_last('/'))
	config := BuildConfig.from_platform('linux', 'amd64')!
	roots := ['/app', '/dep']
	discovery := Discovery.new(&fs, config, ['/'])!
	workspace := discovery.discover(directories: roots)!
	snapshot := projects.snapshot(workspace, local)!
	offset := content.index('target')?
	link := snapshot.definition(app, offset) or { panic('aggregate binding') }
	expected := link.target.symbol
	other := store.open('untitled:other', 1, 'fn other() {}')!
	projects.project(store.view(other)!)!
	projects.trim()
	target := projects.project(store.view(dep)!)!
	declaration := target.definition(dep, 7) or { panic('local declaration') }
	assert declaration.target.symbol == expected
	inputs := workspace.groups.inputs(store)![0]
	current := projects.workspace(inputs, local)!
	updated := current.definition(app, offset) or { panic('aggregate after') }
	assert updated.target.symbol == expected
}

fn test_closing_a_member_preserves_identity_owned_by_the_open_module() {
	mut store := &Store{}
	content := 'fn use() { provided() }'
	app := store.open('file:///app/main.v', 1, content)!
	uri := 'file:///app/lib.v'
	dep := store.set_disk(uri, 'fn provided() {}')!
	store.open(uri, 1, 'fn provided() {}')!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	input := Module[FileId]{'app', [app, dep]}
	projects.install(SourceSelection{}.membership([[input]]))
	before := projects.project(store.view(app)!)!
	offset := content.index('provided')?
	binding := before.definition(app, offset) or { panic('member binding') }
	expected := binding.target.symbol
	store.close(uri)!
	projects.retain_open()
	after := projects.project(store.view(app)!)!
	binding_after := after.definition(app, offset) or { panic('member after') }
	assert binding_after.target.symbol == expected
}

fn test_cold_file_eviction_preserves_unrelated_workspace_queries() {
	content := 'fn target() {}\nfn use() { target() }'
	mut store := &Store{}
	id := store.open('file:///app/main.v', 1, content)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	modules := [Module[FileId]{'app', [id]}]
	projects.install(SourceSelection{}.membership([modules]))
	previous := projects.project(store.view(id)!)!
	directories := {
		'/':    ['app', 'dep', 'lib']
		'/app': ['main.v']
	}
	contents := {
		'/app/main.v': content
	}
	mut fs := Memory{ directories: directories, contents: contents }
	fs.directories['/'] = fs.directories.keys().map(it.all_after_last('/'))
	config := BuildConfig.from_platform('linux', 'amd64')!
	discovery := Discovery{ fs: &fs, config: config }
	workspace := discovery.discover(directories: ['/app'])!
	loaded := projects.snapshot(workspace, previous)!
	point := content.last_index('target')?
	expected := loaded.definition(id, point)?
	uri := 'file:///unrelated/cold.v'
	cold := store.set_disk(uri, 'fn cold() {}')!
	files.parse(store.view(cold)!, .file)!
	files.budget(0)
	assert projects.trim() == [uri]
	inputs := workspace.groups.inputs(store)![0]
	retained := projects.workspace(inputs, previous)!
	assert voidptr(retained) == voidptr(loaded)
	assert retained.definition(id, point)? == expected
}

fn test_signature_type_queries_do_not_prepare_function_bodies() {
	mut store := &Store{}
	library := 'pub struct Row {}\npub struct Alt {}'
	content := 'import lib\nfn pick[T](row lib.Row, value T) &lib.Row {\n' +
		'not valid syntax := :=\n}'
	dependency := store.set_disk('file:///library.v', library)!
	uri := 'untitled:signature-types'
	file := store.open(uri, 1, content)!
	mut files := Files.new(store)
	lib := files.source(store.view(dependency)!)!
	input := files.source(store.view(file)!)!
	modules := [Module[Source]{'app', [input]}, Module[Source]{'lib', [lib]}]
	mut snapshot := Project.new(input.view.revision, modules, none)!
	parameter := content.index('value T')? + 6
	argument := content.index('lib.Row')? + 4
	result := content.last_index('lib.Row')? + 4
	points := [argument, result, parameter]
	for offset in points {
		link := snapshot.definition(file, offset)?
		assert link.source.contains(Span{offset, offset})
		query := region_entry(input, offset)?
		assert query.value.prepared == none
		assert query.value.owner.parsed() == none
	}
	assert snapshot.definition(file, argument)?.target.symbol.owner.file ==
		dependency
	assert snapshot.definition(file, parameter)?.target.selection.start ==
		content.index('[T]')? + 1
	for offset in points {
		bound := input.bind(Span{offset, offset}, snapshot.world)!
		actual := snapshot.definition(file, offset)?
		assert actual == bound.definition_at(offset)?
	}
	valid := content.replace('not valid syntax := :=', 'return &row')
	changed := valid.replace('lib.Row', 'lib.Alt')
	old := snapshot.definition(file, argument)?
	store.change(uri, 2, [Edit{ text: changed }], .utf16)!
	current := files.source(store.view(file)!)!
	mut after := snapshot.refresh(current.view.revision, [current])!
	actual := after.definition(file, argument)?
	assert actual.target.selection.start == library.index('Alt')?
	assert actual.target.symbol != old.target.symbol
	assert snapshot.definition(file, argument)? == old
	assert after.definition(file, argument)? == actual
	assert input.view.text.content == content
	assert current.view.text.content == changed
	assert voidptr(input.queries) != voidptr(current.queries)
}

fn test_whole_binding_rechecks_adopted_bodies_against_changed_imports() {
	content := 'import lib\nfn use() { lib.target() }\nfn other() {}'
	mut store := &Store{}
	file := store.open('untitled:caller', 1, content)!
	dependency := store.set_disk('file:///lib.v', 'pub fn target() {}')!
	mut files := Files.new(store)
	view := store.view(file)!
	files.parse(view, .file)!
	caller := files.source(view)!
	library := files.source(store.view(dependency)!)!
	app := Module[Source]{'app', [caller]}
	lib := Module[Source]{'lib', [library]}
	inputs := [app, lib]
	mut before := Project.new(view.revision, inputs, none)!
	point := content.index('target')?
	prior := before.source(file)?.bind(Span{point, point}, before.world)!
	expected := prior.definition_at(point)?
	assert expected.target.symbol.owner.file == dependency
	store.set_disk('file:///lib.v', 'pub fn other() {}')!
	changed := files.source(store.view(dependency)!)!
	mut after := before.refresh(changed.view.revision, [changed])!
	whole := after.source(file)?.bind(Span{0, content.len}, after.world)!
	original := prior.semantics.bodies[0]
	assert voidptr(whole.semantics.bodies[0]) == voidptr(original)
	assert whole.definition_at(point) == none
	assert prior.definition_at(point)? == expected
}

fn test_close_retires_every_unowned_project_in_one_pass() {
	mut store := &Store{}
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	uris := []string{len: 100, init: 'untitled:prune-${index}'}
	for uri in uris {
		id := store.open(uri, 1, 'fn main() {}')!
		projects.project(store.view(id)!)!
	}
	assert projects.projects.len == uris.len
	for uri in uris { store.close(uri)! }
	projects.retain_open()
	assert projects.projects.len == 0
	assert projects.cache.cost == 0
	assert files.len() == 0
}

fn test_source_overrides_are_stable_across_input_and_cache_order() {
	mut store := &Store{}
	base := 'file:///lib/api'
	body := 'module lib\npub fn read() {}'
	call := 'module lib\nfn use() { read() }'
	plain := store.set_disk(base + '.v', body)!
	native := store.set_disk(base + '.native.v', body)!
	backend := store.set_disk(base + '.c.v', body)!
	other := store.set_disk('file:///lib/other.c.v', body)!
	site := store.set_disk('file:///lib/use.v', call)!
	mut files := Files.new(store)
	point := call.index('read')?
	group := Module[FileId]{'lib', [plain, native, site]}
	first := files.snapshot([group], none)!
	initial := first.definition(site, point)?
	assert initial.target.symbol.owner.file == native
	reversed := Module[FileId]{'lib', [native, plain, site]}
	warm := files.snapshot([reversed], first)!
	cold := files.snapshot([reversed], none)!
	assert warm.definition(site, point) == cold.definition(site, point)
	assert warm.definition(site, point)?.target.symbol.owner.file == native
	preferred := Module[FileId]{'lib', [backend, plain, native, site]}
	current := files.snapshot([preferred], warm)!
	selected := current.definition(site, point)?
	assert selected.target.symbol.owner.file == backend
	conflict := Module[FileId]{'lib', [plain, other, site]}
	ambiguous := files.snapshot([conflict], current)!
	assert ambiguous.definition(site, point) == none
}

fn test_member_queries_share_checked_bodies_until_eviction() {
	code := [
		'struct User {}',
		'fn (x User) touch() {}',
		'fn visit[T](x T) { x.touch() }',
		'fn run() { visit(User{}) }',
	].join('\n')
	mut store := &Store{}
	id := store.open('untitled:shared-body', 1, code)!
	view := store.view(id)!
	mut files := Files.new(store)
	mut projects := Projects.new(files)
	mut model := projects.project(view)!
	source := model.source(id)?
	point := code.index('touch')?
	call := code.last_index('touch')?
	key := source.query_id(Span{call, call})!
	run := code.index('visit(User')?
	root := source.query_id(Span{run, run})!
	mut plan := ReferencePlan.new(source.declaration_at(point)?)
	plan.dispatch(model)!
	known := source.evaluated(root)?
	assert files.check(view, model)!.issues.len == 0
	assert voidptr(source.evaluated(root)?) == voidptr(known)
	base := source.evaluated(key)?
	assert model.definition(id, call)?.target.selection.start == point
	assert model.references(id, point).items.len == 2
	assert voidptr(source.evaluated(key)?) == voidptr(base)
	index := model.dispatches.cached(model.world, id)?
	core := model.dispatches.trim_results(max_u32)
	group := Module[FileId]{'app', [id]}
	peer := projects.workspace([group], model)!
	mut second := ReferencePlan.new(source.declaration_at(point)?)
	second.dispatch(peer)!
	assert model.dispatches.trim_calls(max_u32) > 0
	assert peer.dispatches.trim_calls(max_u32) > 0
	files.budget(core + peer.dispatches.trim_results(max_u32))
	projects.trim()
	assert peer.dispatches.cached(peer.world, id) != none
	assert peer.dispatches.trim_calls(max_u32) == 0
	retained := model.dispatches.cached(model.world, id)?
	assert voidptr(retained) == voidptr(index)
	assert model.dispatches.trim_calls(max_u32) == 0
	files.budget(0)
	projects.trim()
	assert source.evaluated(key) == none
	assert model.occurrences == none
	assert model.world.trim(max_u32) == 0
	assert model.dispatches.cached(model.world, id) == none
	assert model.definition(id, call)?.target.selection.start == point
}

fn test_plain_member_references_do_not_build_an_interface_index() {
	method := 'fn (x Disk) entries() {}'
	other := 'fn use[T](y T) { label := "entries"\nprintln(label) }'
	call := 'fn f() { Disk{}.entries() }'
	source := ['struct Disk {}', method, other, call].join('\n')
	mut model, id := ProjectModel.single(source)!
	point := source.index('entries')?
	assert model.references(id, point).items.len == 2
	assert model.dispatches.cached(model.world, id) == none
}
