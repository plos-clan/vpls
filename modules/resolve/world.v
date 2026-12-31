module resolve

import modules.sequence { PageWrite, Pages }
import modules.hir {
	DeclarationSet,
	DefinitionLink,
	HeaderReference,
	Index,
	ItemId,
	SymbolId,
}
import modules.project { Module, ModulePath, SourceFile }
import modules.task { Control }
import modules.lexer { Identifier }
import modules.vfs { FileId }

interface DeclarationSource {
	declarations() &hir.IndexRevision
}

interface SourceVariant {
	variant() ?SourceFile
}

enum InputMatch {
	surface
	revision
}

interface IndexInputs {
	identity(slot int, mode InputMatch) voidptr
	bodies(slot int) ?BodySource
	variant(slot int) ?SourceFile
	index(slot int) &Index
	candidate(slot int, set DeclarationSet) ?&Index
}

struct Indexes[T] {
	rows Pages[T]
}

fn (s &Indexes[T]) identity(slot int, mode InputMatch) voidptr {
	if mode == .surface { return voidptr(s.index(slot).Generation) }
	$if T is DeclarationSource {
		return voidptr(s.rows.at(slot).declarations())
	}
	return voidptr(s.index(slot))
}

fn (s &Indexes[T]) bodies(slot int) ?BodySource {
	$if T is BodySource {
		return s.rows.at(slot)
	}
	return none
}

fn (s &Indexes[T]) variant(slot int) ?SourceFile {
	$if T is SourceVariant {
		return s.rows.at(slot).variant()
	}
	return none
}

fn (s &Indexes[T]) index(slot int) &Index {
	input := s.rows.at(slot)
	$if T is &hir.Index {
		return input
	} $else {
		return input.index()
	}
}

fn (s &Indexes[T]) candidate(slot int, set DeclarationSet) ?&Index {
	$if T is DeclarationSource {
		mut revision := s.rows.at(slot).declarations()
		return revision.candidate(set)
	} $else {
		return s.index(slot)
	}
}

@[heap; noinit]
struct DeclarationKey {}

struct LookupCache {
mut:
	foreign    map[int]&Scope
	equalities map[&hir.Item]OperatorCalls
	consumers  map[int][]FileId
	catalog    ?&TypeCatalog
	bytes      uint
}

@[heap]
struct WorldFacts {
	LookupCache
	declarations &DeclarationKey = &DeclarationKey{}
mut:
	names           []?&Scope
	globals         map[int]&Scope
	indexed_links   ?&project.ModuleImports
	checking_bounds []hir.ItemId
	types           map[&hir.Item]&TypeFact
	members         &MemberIndex = &MemberIndex{}
}

struct ModuleScope {
	start int
	end   int
	path  ModulePath
}

fn (group ModuleScope) collect_globals(world &World,
	mut scope ScopeBuilder) ? {
	files := world.inputs
	for slot in group.start .. group.end {
		if world.control.checkpoint(0) { return none }
		index := files.candidate(slot, .globals) or { continue }
		scope.include_globals(index)
	}
}

fn (group ModuleScope) exports_values(w &World) bool {
	for slot in group.start .. group.end {
		index := w.inputs.candidate(slot, .globals) or { continue }
		globals := index.surface.globals
		if globals.any(w.exports_type(index.id(it))) { return true }
	}
	return false
}

fn (group ModuleScope) foreign(world &World, local bool,
	mut scope ScopeBuilder) ? {
	for slot in group.start .. group.end {
		if world.control.checkpoint(slot) { return none }
		index := world.inputs.candidate(slot, .foreign) or { continue }
		scope.foreign(index, local)
	}
}

struct FileSlot {
	input  int
	module int
}

@[heap; noinit]
pub struct World {
pub:
	control Control
mut:
	facts   &WorldFacts @[required]
	modules []ModuleScope
	imports project.ModuleImports
	slots   map[FileId]FileSlot
	ids     []FileId
	inputs  IndexInputs @[required]
}

pub fn (w &World) trim(limit uint) uint {
	mut facts := w.facts
	if facts.bytes > limit { facts.LookupCache = LookupCache{} }
	return facts.bytes
}

pub fn (w &World) same_declarations(other &World) bool {
	return voidptr(w.facts) == voidptr(other.facts)
}

pub fn (w &World) with_control(control Control) &World {
	if control.token == none && w.control.token == none { return w }
	return &World{ ...w, control: control }
}

pub fn (w &World) input[T](file FileId) ?T {
	slot := w.slots[file] or { return none }
	if w.inputs is Indexes[T] { return w.inputs.rows.at(slot.input) }
	return none
}

pub fn (w &World) lookup(file FileId, name string, via ?string) Resolution {
	scope := w.scope(file) or { return incomplete_scope }
	key := Identifier.unescape(name)
	module_name := via or { '' }
	if module_name == '' { return scope.lookup(key) }
	base := scope.binding(Identifier.unescape(module_name))
	if base is Unresolved { return base }
	if base !is ModuleName { return incomplete_scope }
	return base.member(w, key)
}

pub fn (w &World) header_definition(ref HeaderReference) ?DefinitionLink {
	index := ref.index
	w.index_scope(index)?
	context := TypeContext.from(index, ref.owner)?
	target := context.target(w, ref.site)?
	return DefinitionLink{ref.site.selection, target}
}

fn (w &World) item(id ItemId) ?&hir.Item {
	file := w.scope(id.file)?
	return file.index.item(id)
}

pub fn (w &World) definition(symbol SymbolId) ?hir.DefinitionTarget {
	file := w.scope(symbol.owner.file)?
	return file.index.definition(symbol)
}

pub fn (w &World) file_ids(module_file ?FileId) []FileId {
	file := module_file or { return w.ids }
	slot := w.slots[file] or { return [] }
	group := w.modules[slot.module]
	return w.ids[group.start..group.end]
}

pub fn (w &World) consumers(file FileId) []FileId {
	input := w.slots[file] or { return [] }
	mut facts := w.facts
	if known := facts.consumers[input.module] { return known }
	ids := w.consumer_files(input.module)
	facts.consumers[input.module] = ids
	facts.bytes += sizeof(int) + sizeof([]FileId)
	if ids.len == w.ids.len { return ids }
	facts.bytes += uint(ids.cap) * sizeof(FileId)
	return ids
}

fn (w &World) consumer_files(root int) []FileId {
	modules := w.imports.importers(root)
	if modules.len == w.modules.len { return w.ids }
	for slot in w.imports.providers {
		if slot !in modules { continue }
		if w.modules[slot].exports_values(w) { return w.ids }
	}
	mut ids := []FileId{}
	for slot in modules {
		group := w.modules[slot]
		ids << w.ids[group.start..group.end]
	}
	return ids
}

fn (w &World) exports_type(id ItemId) bool {
	typ := w.value_type(id, none) or { return true }
	return typ.head !is string
}

fn (w &World) interfaces(file FileId) bool {
	slot := w.slots[file] or { return false }
	index := w.inputs.candidate(slot.input, .interfaces)
	if index == none { return false }
	return index.surface.items.any(it.kind == .interface_declaration)
}

pub fn (w &World) contains(file FileId) bool {
	return file in w.slots
}

fn (w &World) scope(file FileId) ?FileScope {
	slot := w.slots[file] or { return none }
	input := w.inputs.index(slot.input)
	return FileScope{w, slot.module, input}
}

fn (w &World) index_scope(index &Index) ?FileScope {
	file := w.scope(index.file)?
	if voidptr(file.index) != voidptr(index) { return none }
	return file
}

pub fn (w &World) refresh[T](inputs []T) !&World {
	if inputs.len == 0 { return w }
	if w.inputs !is Indexes[T] {
		return error('incompatible snapshot input')
	}
	mut updates := []PageWrite[T]{cap: inputs.len}
	mut next := &World{ ...w }
	for source in inputs {
		index := $if T is &hir.Index { source } $else { source.index() }
		slot := w.slots[index.file] or { return error('unknown file') }
		updates << PageWrite[T]{slot.input, source}
		if w.inputs.index(slot.input).same_declarations(index) { continue }
		if next.same_declarations(w) {
			next.facts = &WorldFacts{ names: w.facts.names.clone() }
		}
		next.facts.names[slot.module] = none
	}
	rows := w.inputs.rows.update(mut updates)!
	next.inputs = Indexes[T]{rows}
	return next
}

pub fn World.new[T](modules []Module[T], previous ?&World) !&World {
	imports := project.ModuleImports.from(modules)!
	rows := Pages.from(...modules.map(it.files))
	facts := &WorldFacts{ names: []?&Scope{len: modules.len, init: none} }
	mut world := &World{
		facts:   facts
		imports: imports
		modules: []ModuleScope{cap: modules.len}
		ids:     []FileId{cap: rows.len}
		inputs:  Indexes[T]{rows}
	}
	world.slots.reserve(u32(rows.len))
	for group in modules { world.register(group)! }
	prior := previous or { return world }
	for i, cached in prior.facts.names {
		names := cached or { continue }
		slot := world.match_module(prior, i, .surface) or { continue }
		world.facts.names[slot] = names
	}
	return world
}

fn (mut w World) register[T](group Module[T]) ! {
	start := w.ids.len
	module_slot := w.modules.len
	for row in group.files {
		slot := w.ids.len
		id := $if T is &hir.Index { row.file } $else { row.file_id() }
		if id in w.slots { return error('duplicate project source') }
		w.slots[id] = FileSlot{slot, module_slot}
		w.ids << id
	}
	w.modules << ModuleScope{start, w.ids.len, group.path}
}

fn (w &World) match_module(before &World, module_id int,
	mode InputMatch) ?int {
	prior := before.modules[module_id]
	files := before.ids[prior.start..prior.end]
	first := files[0] or { return none }
	target := w.slots[first] or { return none }.module
	group := w.modules[target]
	if files.len != group.end - group.start { return none }
	if mode == .revision {
		if prior.path != group.path { return none }
	} else if prior.path.identity() != group.path.identity() {
		return none
	}
	for offset, id in files {
		slot := w.slots[id] or { return none }
		if slot.module != target { return none }
		old := before.inputs.identity(prior.start + offset, mode)
		if old != w.inputs.identity(slot.input, mode) { return none }
	}
	return target
}

fn (w &World) changes_since(base &World) ?DispatchDomain {
	providers := w.imports.providers
	if providers.len != base.imports.providers.len { return none }
	mut changed := []int{}
	for i, group in w.modules {
		if group.path is string { return none }
		if base.match_module(w, i, .revision) == none { changed << i }
	}
	w.imports.extend(mut changed, .consumers)
	if changed.len == w.modules.len { return none }
	mut files := DispatchDomain{}
	for slot in changed {
		group := w.modules[slot]
		for id in w.ids[group.start..group.end] { files[id] = true }
	}
	before := base.container_methods()?
	current := w.container_methods()?
	if before.variants != current.variants { return none }
	if current.variants.any(it.definition.id.owner.file in files) {
		return none
	}
	return files
}

pub fn (w &World) import_path(file FileId, target FileId) ?string {
	caller := w.scope(file)?
	module_id := w.slots[target] or { return none }.module
	imports := w.imports.bindings[caller.module]
	for edge in caller.index.surface.imports {
		id := imports[edge.path] or { continue }
		if id == module_id { return edge.path }
	}
	path := w.modules[module_id].path
	if path is &project.ResolvedModule && path.import_path != '' {
		return path.import_path
	}
	return none
}

fn (w &World) imported(caller int, path string, name string) Resolution {
	target := w.imports.bindings[caller][path] or { return incomplete_scope }
	scope := w.symbols(target) or { return incomplete_scope }
	return scope.resolve(name, .exported)
}

pub fn (w &World) import_file(file FileId, path string) ?FileId {
	caller := w.slots[file] or { return none }
	target := w.imports.bindings[caller.module][path] or { return none }
	group := w.modules[target]
	if group.start == group.end { return none }
	return w.ids[group.start]
}

fn (w &World) symbols(slot int) ?&Scope {
	mut facts := w.facts
	if names := facts.names[slot] { return names }
	module_scope := w.modules[slot]
	mut capacity := 0
	for input in module_scope.start .. module_scope.end {
		if w.control.checkpoint(0) { return none }
		capacity += w.inputs.index(input).surface.top_names
	}
	mut scope := ScopeBuilder{}
	scope.entries.reserve(u32(capacity))
	for input in module_scope.start .. module_scope.end {
		if w.control.checkpoint(0) { return none }
		scope.include(w.inputs.index(input))
	}
	result := scope.finish(w)
	facts.names[slot] = result
	return result
}

fn (w &World) function_override(variants []Definition) ?Definition {
	mut selected := variants[0]
	if selected.kind != .function { return none }
	mut previous := selected.id.owner.file
	slot := w.slots[previous].input
	mut source := w.inputs.variant(slot)?
	module_name := w.inputs.index(slot).surface.module_name
	for i in 1 .. variants.len {
		next := variants[i]
		file := next.id.owner.file
		if next.kind != .function || file == previous { return none }
		previous = file
		input := w.slots[file].input
		surface := w.inputs.index(input).surface
		if surface.module_name != module_name { return none }
		other := w.inputs.variant(input)?
		if !source.compatible(other, module_name) { return none }
		if other < source { selected, source = next, other }
	}
	return selected
}

fn (w &World) foreign_symbols(module_id int) ?&Scope {
	mut facts := w.facts
	if names := facts.foreign[module_id] { return names }
	mut scope := ScopeBuilder{}
	mut modules := [module_id]
	links := if w.modules[module_id].path is string {
		w.indexed_links()?
	} else {
		&w.imports
	}
	links.extend(mut modules, .dependencies)
	for slot in modules {
		w.modules[slot].foreign(w, slot == module_id, mut scope)?
	}
	result := scope.finish(w)
	facts.foreign[module_id] = result
	facts.bytes += sizeof(Scope) + sizeof(int)
	width := sizeof(string) + sizeof(Definition)
	facts.bytes += uint(result.entries.len) * width
	binding := sizeof(string) + sizeof(ModuleBinding)
	facts.bytes += uint(result.bindings.len) * binding
	return result
}

fn (w &World) globals(module_id int) ?&Scope {
	resolved := w.modules[module_id].path is &project.ResolvedModule
	key := if resolved { w.modules.len } else { module_id }
	mut facts := w.facts
	if cached := facts.globals[key] { return cached }
	providers := if resolved {
		w.imports.providers
	} else {
		w.indexed_links()?.linked(module_id)
	}
	mut scope := ScopeBuilder{}
	for slot in providers { w.modules[slot].collect_globals(w, mut scope)? }
	result := scope.finish(w)
	facts.globals[key] = result
	return result
}

fn (w &World) indexed_links() ?&project.ModuleImports {
	mut facts := w.facts
	if graph := facts.indexed_links { return graph }
	mut graph := project.ModuleImports.new(w.modules.len)
	for slot in 0 .. w.modules.len { w.link_sources(slot, mut graph)? }
	facts.indexed_links = &graph
	return &graph
}

fn (w &World) link_sources(slot int, mut graph project.ModuleImports) ? {
	group := w.modules[slot]
	targets := w.imports.bindings[slot]
	if builtin := targets['builtin'] { graph.connect(slot, builtin) }
	mut provider := false
	for input in group.start .. group.end {
		if w.control.checkpoint(input) { return none }
		file := FileScope{w, slot, w.inputs.index(input)}
		provider = provider || file.index.surface.globals.len > 0
		file.link(mut graph)
	}
	if provider { graph.providers << slot }
}

fn (w &World) type_scope(owner ItemId, args ?&Substitution,
	mode BoundCheck) ?TypeEnvironment {
	index := w.scope(owner.file)?.index
	ctx := TypeContext.from(index, owner)?
	return TypeEnvironment{
		world:        w
		context:      ctx
		substitution: args
		mode:         mode
	}
}

fn (w &World) bound(symbol SymbolId) ?ValueType {
	env := w.type_scope(symbol.owner, none, .template)?
	params := env.context.item().parameters?
	hint := params.bounds[symbol.slot] or { return none }
	return env.instantiate(hint)
}

fn (w &World) type_fact(owner ItemId) ?&TypeFact {
	file := w.scope(owner.file)?
	index := file.index
	item := index.item(owner)?
	mut facts := w.facts
	if known := facts.types[item] { return known }
	value := if item.kind == .enum_variant {
		nominal := Nominal{index.id(item.parent), .enumeration}
		?ValueType(nominal.value())
	} else if init := item.typ[hir.ConstantType]() {
		file.constant_type(owner, init)
	} else {
		hint := item.typ[hir.TypeHint]()?
		context := TypeContext.from(index, owner)?
		env := TypeEnvironment{ world: w, context: context }
		env.declared(hint)
	}
	if w.control.checkpoint(0) { return none }
	fact := &TypeFact{ value: value }
	facts.types[item] = fact
	return fact
}

fn (w &World) value_type(owner ItemId, env ?&Substitution) ?ValueType {
	if env == none { return w.type_fact(owner)?.value }
	scope := w.type_scope(owner, env, .instance)?
	return scope.declared(scope.context.item().typ[hir.TypeHint]()?)
}
