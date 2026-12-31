module resolve

import modules.ast { DeclarationKind }
import modules.project { ResolvedModule }
import modules.hir { SymbolId, Index, ItemId, ConstantType }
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
	kind := item.declaration_kind() or { return }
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

fn (m ModuleName) symbols(world &World) ?&Scope {
	if m.name == 'C' { return world.foreign_symbols(m.slot) }
	return world.symbols(m.slot)
}

fn (m ModuleName) member(world &World, name string) Resolution {
	scope := m.symbols(world) or { return incomplete_scope }
	found := scope.resolve(name, m.visibility)
	if m.name == 'C' && found == missing_name { return incomplete_scope }
	return found
}

struct Prototypes {
	Definition
	targets MemberSet
}

fn Prototypes.resolve(w &World, group []Definition) ?Resolution {
	first := group[0]
	if first.kind != .function { return none }
	owner := first.id.owner
	signature := w.item(owner)?
	if signature.kind != .foreign_function { return none }
	if signature.modifiers.has(.conditional) { return incomplete_scope }
	for decl in group[1..] {
		id := decl.id.owner
		other := w.item(id)?
		if *signature != *other { return ambiguous_name }
	}
	return Prototypes{first, MemberSet(group.map(it.id))}
}

pub type Resolution = Definition | ModuleName | Prototypes | Unresolved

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
	if declarations := Prototypes.resolve(w, variants) {
		return ModuleBinding{declarations, missing_name}
	}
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

fn (mut s ScopeBuilder) foreign(index &Index, local bool) {
	for slot in index.surface.foreign {
		item := &index.surface.items[slot]
		if !local && item.module_local() { continue }
		kind := item.declaration_kind() or { continue }
		name := item.identifier(0)
		id := index.id(slot).symbol()
		s.append(name, Definition{id, kind, item.modifiers})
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
	kind := NominalKind.owner(item)?
	if item.parent >= 0 || item.names.len != 1 { return none }
	if item.modifiers.has(.incomplete) { return none }
	params := item.parameters?
	if kind != .aggregate && params.names.len > 0 { return none }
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
	if name == 'C' { return ModuleName{name, file.module, .local} }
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
	if name in ['', '_', 'JS'] { return found }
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
	local := name == 'C' || name == surface.module_name
	if !local && name !in surface.aliases { return none }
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

fn (file FileScope) member_at(source &hir.Region,
	offset int) ?MemberLookup {
	body := source.enclosing(hir.Span{offset, offset})?
	site := ReferenceCursor.at(body, offset)?
	binder := site.bind(file, none)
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
		scope := ReceiverScope{ FileScope: s }
		members := scope.members(TypeReceiver{value}, .value)?
		members.enum_type(enum_values)?
	}
	return ValueType{ ...typ, shape: init.shape.wrapping(typ.shape) }
}
