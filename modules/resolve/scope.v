module resolve

import modules.ast { DeclarationKind }
import modules.project { ResolvedModule }
import modules.hir { SymbolId, Index, ItemId, ValueUse, ConstantType }
import modules.lexer { Identifier }
import modules.sequence { SortedStrings }

pub struct Definition {
pub:
	id        SymbolId
	kind      DeclarationKind
	modifiers hir.Modifiers
}

pub fn (d Definition) is_type() bool {
	return Nominal.from(d) != none
}

fn (d Definition) importable() bool {
	return d.kind == .function || d.is_type()
}

fn Definition.collect[T](mut scope T, index &Index, slot int) {
	item := index.surface.items[slot]
	if item.kind == .comptime_for { scope.complete = false }
	if item.modifiers.has(.method) { return }
	kind := DeclarationKind.from(item.kind) or { return }
	owner := index.id(slot)
	for ordinal, name in item.names {
		if name == '_' || name.contains('.') { continue }
		id := SymbolId{.declaration, ordinal, owner}
		definition := Definition{id, kind, item.modifiers}
		scope.append(name, definition)
	}
}

fn (d Definition) visible(visibility Visibility) Resolution {
	if visibility == .exported && !d.modifiers.has(.exported) {
		return missing_name
	}
	if d.modifiers.has(.conditional) { return incomplete_scope }
	return d
}

pub enum Unresolved {
	missing
	ambiguous
	incomplete
}

enum Visibility {
	local
	exported
}

struct ModuleName {
	name       string
	slot       int
	visibility Visibility
}

fn (m ModuleName) member(world &World, name string) Resolution {
	scope := world.symbols(m.slot) or { return incomplete_scope }
	return scope.resolve(name, m.visibility)
}

pub type Resolution = Definition | ModuleName | Unresolved

fn (r Resolution) merge(other Resolution) Resolution {
	if r == incomplete_scope || other == incomplete_scope {
		return incomplete_scope
	}
	if r == missing_name { return other }
	if other == missing_name { return r }
	return ambiguous_name
}

pub const missing_name = Resolution(Unresolved.missing)
pub const ambiguous_name = Resolution(Unresolved.ambiguous)
pub const incomplete_scope = Resolution(Unresolved.incomplete)

struct ModuleBinding {
	local    Resolution
	exported Resolution
}

fn ModuleBinding.select(w &World, variants []Definition) ModuleBinding {
	if chosen := w.function_override(variants) {
		inside := chosen.visible(.local)
		outside := chosen.visible(.exported)
		return ModuleBinding{inside, outside}
	}
	mut local := missing_name
	mut exported := missing_name
	for def in variants {
		local = local.merge(def.visible(.local))
		exported = exported.merge(def.visible(.exported))
	}
	return ModuleBinding{local, exported}
}

struct ScopeBuilder {
	Scope
mut:
	duplicates map[string][]Definition
}

fn (mut s ScopeBuilder) include_globals(index &Index) {
	for slot in index.surface.globals {
		Definition.collect(mut s, index, slot)
	}
}

fn (mut s ScopeBuilder) include(index &Index) {
	for slot, item in index.surface.items {
		if item.modifiers.has(.scoped) { continue }
		Definition.collect(mut s, index, slot)
		receiver := item.nominal_receiver() or { continue }
		mut methods := s.methods[receiver] or { []ItemId{} }
		methods << index.id(slot)
		s.methods[receiver] = methods
	}
}

fn (mut s ScopeBuilder) append(name string, definition Definition) {
	key := Identifier.unescape(name)
	first := s.entries[key] or {
		s.entries[key] = definition
		return
	}
	mut variants := s.duplicates[key] or { [first] }
	variants << definition
	s.duplicates[key] = variants
}

fn (mut s ScopeBuilder) finish(w &World) &Scope {
	for name, variants in s.duplicates {
		s.bindings[name] = ModuleBinding.select(w, variants)
	}
	return &Scope{ ...s.Scope }
}

struct Scope {
mut:
	ordered  SortedStrings
	methods  map[string][]ItemId
	entries  map[string]Definition
	bindings map[string]ModuleBinding
	complete bool = true
}

fn (s &Scope) resolve(name string, visibility Visibility) Resolution {
	if !s.complete { return incomplete_scope }
	if binding := s.bindings[name] {
		if visibility == .local { return binding.local }
		return binding.exported
	}
	found := s.entries[name] or { return missing_name }
	return found.visible(visibility)
}

fn (mut s Scope) matching(prefix string) []string {
	s.ordered.load_keys(s.entries)
	return s.ordered.prefixed(prefix)
}

fn (s &Scope) receiver_methods(item &hir.Item) []ItemId {
	if item.names.len != 1 { return [] }
	name := Identifier.unescape(item.names[0])
	return s.methods[name] or { []ItemId{} }
}

fn (s &Scope) declared_type(index &Index, slot int) ?Nominal {
	item := &index.surface.items[slot]
	kind := NominalKind.owner(item.kind)?
	if item.parent >= 0 || item.names.len != 1 { return none }
	if item.modifiers.has(.incomplete) { return none }
	if item.parameters?.names.len != 0 { return none }
	name := Identifier.unescape(item.names[0])
	decl := s.resolve(name, .local)
	owner := index.id(slot)
	if decl !is Definition || decl.id.owner != owner { return none }
	return Nominal{owner, kind}
}

struct FileScope {
	world  &World
	module int
	index  &Index
}

fn (file FileScope) link(mut graph project.ModuleImports) {
	targets := file.world.imports.bindings[file.module]
	for edge in file.index.surface.imports {
		if edge.guard != '' { continue }
		target := targets[edge.path] or { continue }
		graph.connect(file.module, target)
	}
}

fn (file FileScope) lookup(name string) Resolution {
	binding := file.binding(name)
	if binding != missing_name && binding !is ModuleName { return binding }
	scope := file.world.globals(file.module) or { return incomplete_scope }
	found := scope.resolve(name, .local)
	return if found == missing_name { binding } else { found }
}

fn (file FileScope) binding(name string) Resolution {
	surface := file.index.surface
	if !surface.imports_complete { return incomplete_scope }
	mut selected := missing_name
	for slot in surface.selected[name] {
		selected = selected.merge(file.module_for(surface.imports[slot]))
	}
	imported := if selected is ModuleName {
		selected.member(file.world, name)
	} else {
		selected
	}
	found := file.select(name, imported)
	if name in ['', '_', 'C', 'JS'] { return found }
	if found is Definition && found.kind != .global { return found }
	if found is Unresolved && found != .missing { return found }
	mut qualifier := missing_name
	if surface.module_name == name {
		qualifier = ModuleName{name, file.module, .local}
	}
	for slot in surface.aliases[name] {
		edge := surface.imports[slot]
		target := file.module_for(edge)
		if target == qualifier { continue }
		qualifier = qualifier.merge(target)
	}
	return if qualifier == missing_name { found } else { qualifier }
}

fn (file FileScope) type_name(context TypeContext,
	hint hir.TypeName) Resolution {
	alias := hint.qualifier
	if alias == '' {
		if context.parameter(hint.name) != none { return incomplete_scope }
		return file.unqualified(hint.name)
	}
	target := file.namespace(alias, context) or { return incomplete_scope }
	return target.member(file.world, hint.name)
}

fn (file FileScope) namespace(name string, types ?TypeContext) ?ModuleName {
	surface := file.index.surface
	if name != surface.module_name && name !in surface.aliases {
		return none
	}
	if context := types {
		if context.parameter(name) != none { return none }
	}
	found := file.binding(name)
	if found is ModuleName { return found }
	return none
}

fn (file FileScope) module_for(edge &hir.Import) Resolution {
	if edge.guard != '' {
		path := file.world.modules[file.module].path
		if path !is &ResolvedModule { return incomplete_scope }
		active := path.conditions[edge.guard] or { return incomplete_scope }
		if !active { return missing_name }
	}
	slot := file.world.imports.bindings[file.module][edge.path] or {
		return incomplete_scope
	}
	return ModuleName{edge.alias, slot, .exported}
}

fn (file FileScope) select(name string, imported Resolution) Resolution {
	scope := file.world.symbols(file.module) or { return incomplete_scope }
	home := scope.resolve(name, .local)
	if imported !is Definition { return home.merge(imported) }
	if !imported.importable() { return home }
	if home !is Definition { return home.merge(imported) }
	if home.id.owner.file == file.index.file { return ambiguous_name }
	if home.is_type() && imported.is_type() { return imported }
	if home.kind == .function && imported.kind == .function { return home }
	return ambiguous_name
}

fn (file FileScope) unqualified(name string) Resolution {
	found := file.lookup(name)
	if found != missing_name { return found }
	return file.world.imported(file.module, 'builtin', name)
}

fn (s FileScope) from_builtin(id ItemId) bool {
	owner := s.world.slots[id.file] or { return false }
	imports := s.world.imports.bindings[s.module]
	builtin := imports['builtin'] or { return false }
	return owner.module == builtin
}

fn (s FileScope) project(receiver MemberReceiver,
	use ValueUse) ?MemberReceiver {
	w := s.world
	if receiver is hir.Never { return receiver }
	if receiver is CallResults {
		if !receiver.layer.unwraps(use) { return none }
		return MemberReceiver(CallResults{ ...receiver, layer: .nominal })
	}
	if receiver is ValueType {
		if use == .function { return TypedCall{ result: receiver } }
		return MemberReceiver(s.project_type(receiver, use)?)
	}
	if receiver is VariantConstructor {
		return MemberReceiver(w.variant_projection(receiver, use)?)
	}
	if use in [.application, .specialize] { return receiver }
	if receiver is TypedCall {
		if use != .call { return none }
		return MemberReceiver(receiver.result?)
	}
	if receiver is Callable {
		if use != .call { return none }
		return receiver.result(w)
	}
	typ := (receiver as TypeReceiver).ValueType
	if use == .call { return MemberReceiver(typ) }
	if use !in [.typed, .construct] { return none }
	if use == .construct && !w.constructible(typ) { return none }
	return MemberReceiver(typ)
}

fn (s FileScope) iterator_element(value ValueType) ?ValueType {
	w := s.world
	base := w.representation(value, .receiver)?
	if element := base.project(.iteration) { return element }
	lookup := s.members(value, .callee)?
	method := lookup.find(.method, 'next').member?
	owner := method.id.owner
	item := w.scope(owner.file)?.index.item(owner)?
	if item.formals.len > 0 { return none }
	args := method.arguments
	if args == none && item.parameters?.names.len > 0 { return none }
	if args != none && args.types.any(it == none) { return none }
	result := w.value_type(owner, args)?
	return result.project(.option)
}

fn (s FileScope) project_type(value ValueType, use ValueUse) ?ValueType {
	if use == .iteration { return s.iterator_element(value) }
	w := s.world
	nominal := value.nominal() or { return value.project(use) }
	if nominal.kind != .alias || use == .address {
		return value.project(use)
	}
	typ := w.representation(value, .value)?
	indexing := use in [.index, .application, .checked_index]
	if !indexing || typ.shape.head() != .reference {
		return typ.project(use)
	}
	pointee := typ.project(.dereference)?
	target := w.representation(pointee, .value)?
	return match target.shape.head() {
		.array, .fixed_array, .map { target.project(use) }
		else { pointee }
	}
}

fn (s FileScope) members(receiver MemberReceiver,
	role hir.ReferenceKind) ?MemberLookup {
	w := s.world
	mut typ := match receiver {
		ValueType { receiver }
		TypeReceiver { receiver.ValueType }
		else { return none }
	}
	head := typ.head
	open := head is SymbolId && typ.shape.dereferenced().head() == .nominal
	if open { typ = w.bound(head as SymbolId)? }
	instance := receiver is ValueType
	owner := if instance {
		s.member_owner(typ)?
	} else {
		if typ.shape.dereferenced().head() != .nominal { return none }
		typ.nominal()?
	}
	use := MemberUse.from(receiver, role, owner.kind)?
	fields := use.access in [.initializer, .layout]
	view := if fields { TypeView.initializer } else { .receiver }
	mut base := w.representation(typ, view)
	if fields && base?.nominal()?.kind != .aggregate { return none }
	root := w.member_scope(owner.owner)?
	promote := instance || role == .field
	reach := if promote { MemberReach.promoted } else { .aliases }
	if open { base = none }
	return MemberLookup{use, w, root, s.module, typ.arguments, reach, base}
}

fn (s FileScope) member_owner(typ ValueType) ?Nominal {
	shape := typ.shape.dereferenced().head()
	head := typ.head
	if shape == .nominal && head is Nominal { return head }
	if shape == .nominal && head !is string { return none }
	name := match shape {
		.nominal { head as string }
		.array, .fixed_array { 'array' }
		.map { 'map' }
		else { return none }
	}
	w := s.world
	builtin := w.imports.bindings[s.module]['builtin'] or { return none }
	found := w.symbols(builtin)?.resolve(name, .exported)
	if found !is Definition || found.kind != .structure { return none }
	return Nominal.from(found)
}

fn (s FileScope) base_scope(nominal Nominal) ?MemberBase {
	w := s.world
	if nominal.kind != .alias { return none }
	typ := w.alias_type(nominal.owner, .declared)?
	base := s.member_owner(typ)?
	return MemberBase{w.member_scope(base.owner)?, typ.arguments}
}

fn (file FileScope) member_at(source &hir.Region,
	offset int) ?MemberLookup {
	body := source.enclosing(hir.Span{offset, offset})?
	site := ReferenceCursor.at(body, offset)?
	binder := site.binder(file, none, none)
	return binder.member(body.reference(site.id))
}

fn (s FileScope) constant_type(id ItemId, init &ConstantType) ?ValueType {
	head := init.head
	typ := if head is hir.Literal {
		ValueType.literal(head)
	} else if head is hir.TypeHint {
		env := s.world.type_scope(id, none, .instance)?
		value := env.instantiate(head)?
		if !s.world.constructible(value) { return none }
		value
	} else {
		enum_values := head as hir.EnumMembers
		env := s.world.type_scope(id, none, .instance)?
		value := env.resolve(enum_values.owner)?
		members := s.members(TypeReceiver{value}, .value)?
		members.enum_type(enum_values)?
	}
	return ValueType{ ...typ, shape: init.shape.wrapping(typ.shape) }
}
