module resolve

import arrays
import modules.ast
import modules.hir { Body, Candidate, Candidates, NameScope, TypeHint }
import modules.sequence { SortedStrings, sort_unique }
import modules.vfs { FileId }

pub struct Namespace {
pub:
	qualifier string
	type_at   ?int
}

fn (ns Namespace) context(index &hir.Index) ?TypeContext {
	at := ns.type_at?
	owner := index.owner(hir.Span{at, at})?
	return TypeContext.from(index, owner.item)
}

fn (ns Namespace) candidates(file FileScope,
	filter CompletionFilter) ?Candidates {
	context := ns.context(file.index)
	names := CompletionFilter{ ...filter, types_only: ns.type_at != none }
	if ns.qualifier == '' {
		scope := VisibleNames{file, none, context}
		return scope.candidates(names)
	}
	target := file.namespace(ns.qualifier, context)?
	return names.members(file, target, none)
}

pub struct ImportSelection {
pub:
	source  &hir.Import @[required]
	editing string
}

fn (s ImportSelection) accepts(file FileScope, name string,
	found Definition) bool {
	if file.select(name, found) != Resolution(found) { return false }
	selected := file.index.surface.selected
	if name !in selected { return true }
	if name != s.editing { return false }
	if file.binding(name) != Resolution(found) { return false }
	return s.source.symbols.includes(name)
}

struct ModuleMembers {
	FileScope
	symbols    &Scope
	visibility Visibility
	edit       ?ImportSelection
}

fn (m ModuleMembers) candidate(name string) ?Candidate {
	found := m.symbols.resolve(name, m.visibility)
	if found !is Definition { return none }
	if edit := m.edit {
		if !edit.accepts(m.FileScope, name, found) { return none }
	}
	return Candidate.declared(name, found.kind, found.id)
}

struct FieldScope {
	owner ?ValueType
	value ?NameScope
}

pub struct RecordFields {
	ReferenceCursor
	ast.FieldSlot
}

fn (s RecordFields) scope(file FileScope) FieldScope {
	arg := s.argument or { return FieldScope{ owner: s.constructor(file) } }
	binder := s.bind(file, arg)
	params := binder.parameters(s.id)
	owner := if p := params { p.type_at(arg.record) } else { none }
	return FieldScope{owner, s.arguments(binder.body, params)}
}

fn (s RecordFields) arguments(body &Body, params ?Parameters) ?NameScope {
	arg := s.argument?
	at := arg.positional?
	if at != arg.record && params != none && params.at(at) == none {
		return none
	}
	return body.argument_names(s.id)
}

fn (s RecordFields) constructor(file FileScope) ?ValueType {
	site := s.ReferenceCursor
	env := TypeEnvironment{
		world:   file.world
		context: TypeContext.from(file.index, site.body.owner)?
		site:    site
	}
	hint := TypeHint.reference(site.body, site.id)?
	return env.instantiate(hint)
}

fn (s RecordFields) candidates(file FileScope,
	filter CompletionFilter) Candidates {
	group := s.scope(file)
	keys := CompletionFilter{ ...filter, excluded: s.used }
	fields := keys.fields(file, group.owner) or { Candidates{} }
	if fields.incomplete { return fields }
	site := group.value or { return fields }
	visible := VisibleNames{file, site, none}
	if fields.candidates.len == 0 { return visible.candidates(filter) }
	remaining := filter.limit - fields.candidates.len
	budget := CompletionFilter{ ...filter, limit: int_max(1, remaining) }
	names := visible.candidates(budget)
	if remaining == 0 {
		more := names.incomplete || names.candidates.len > 0
		return Candidates{fields.candidates, more}
	}
	items := arrays.concat(fields.candidates, ...names.candidates)
	return Candidates{items, names.incomplete}
}

struct VisibleNames {
	FileScope
	local ?NameScope
	types ?TypeContext
}

fn (s VisibleNames) keys(prefix string) []string {
	mut home := s.world.symbols(s.module) or { return [] }
	mut keys := []string{}
	imports := s.world.imports.bindings[s.module]
	builtin := if slot := imports['builtin'] { ?int(slot) } else { none }
	if types := s.types {
		types.parameter_names(prefix, mut keys)
	} else {
		keys << s.global_names(prefix, builtin)
	}
	if prefix != '' && builtin != none {
		mut exports := s.world.symbols(builtin) or { return [] }
		keys << exports.matching(prefix)
	}
	for edge in s.index.surface.imports {
		if s.module_for(edge) !is ModuleName { continue }
		if edge.alias.starts_with(prefix) { keys << edge.alias }
		keys << edge.symbols.prefixed(prefix)
	}
	declared := home.matching(prefix)
	if keys.len == 0 { return declared }
	keys << declared
	sort_unique(mut keys)
	return keys
}

fn (s VisibleNames) global_names(prefix string, builtin ?int) []string {
	mut visible := s.world.globals(s.module) or { return [] }
	names := visible.matching(prefix)
	if prefix != '' { return names }
	prelude := builtin or { return names }
	mut explicit := []string{}
	for name in names {
		item := visible.entries[name] or { continue }
		file := item.id.owner.file
		if s.world.slots[file].module != prelude { explicit << name }
	}
	return explicit
}

fn (s VisibleNames) candidate(name string) ?Candidate {
	if site := s.local {
		if site.visible(name) != none { return none }
	}
	if types := s.types {
		if id := types.parameter(name) {
			return Candidate{name, .type_parameter, id}
		}
		if s.namespace(name, types) != none {
			return Candidate{ name: name, kind: .module_name }
		}
	}
	found := s.unqualified(name)
	if found is ModuleName {
		return Candidate{ name: name, kind: .module_name }
	}
	if found !is Definition { return none }
	return Candidate.declared(name, found.kind, found.id)
}

fn (s VisibleNames) candidates(filter CompletionFilter) Candidates {
	names := if s.index.surface.imports_complete {
		filter.collect(s.keys(filter.prefix), s) or { return Candidates{} }
	} else {
		Candidates{}
	}
	local := if site := s.local {
		site.completions(filter.prefix, filter.limit)
	} else {
		Candidates{}
	}
	ambient := filter.prefix == ''
	deferred := ambient && 'builtin' in s.world.imports.bindings[s.module]
	result := filter.merge(names, local)
	return Candidates{result.candidates, deferred || result.incomplete}
}

fn (s VisibleNames) shadows(name string) bool {
	if site := s.local {
		if site.visible(name) != none { return true }
	}
	context := s.types or { return false }
	return context.parameter(name) != none
}

pub type CompletionScope = ImportSelection
	| Namespace
	| RecordFields
	| ReferenceCursor

pub fn (s CompletionScope) locals(filter CompletionFilter) Candidates {
	if s is RecordFields {
		names := s.arguments(s.body, none) or { return Candidates{} }
		return names.completions(filter.prefix, filter.limit)
	}
	if s !is ReferenceCursor { return Candidates{} }
	if !s.body.reference(s.id).unqualified() { return Candidates{} }
	names := s.body.names_at(s.id)
	return names.completions(filter.prefix, filter.limit)
}

pub fn (s CompletionScope) imports(world &World, id FileId) ?ImportSearch {
	caller := world.scope(id)?
	if !caller.index.surface.imports_complete { return none }
	if s is Namespace {
		types := s.context(caller.index)
		typed := s.type_at != none
		visible := VisibleNames{caller, none, types}
		return ImportSearch{visible, s.qualifier, typed}
	}
	if s is RecordFields {
		arg := s.argument?
		if arg.positional == none { return none }
		local := s.scope(caller).value?
		visible := VisibleNames{caller, local, none}
		return ImportSearch{visible, '', false}
	}
	if s !is ReferenceCursor { return none }
	site := s as ReferenceCursor
	body := site.bind(caller, none).body
	ref := body.reference(site.id)
	visible := VisibleNames{caller, body.names_at(site.id), none}
	if ref.unqualified() { return ImportSearch{visible, '', false} }
	base := ref.qualifier(body)?
	receiver := body.reference(base)
	root := body.names_at(base)
	receiver_scope := VisibleNames{caller, root, none}
	return ImportSearch{receiver_scope, receiver.name, false}
}

pub fn (w &World) completions(file FileId, scope CompletionScope,
	filter CompletionFilter) ?Candidates {
	caller := w.scope(file)?
	if scope is ImportSelection {
		target := caller.module_for(scope.source)
		if target !is ModuleName { return none }
		return filter.members(caller, target, scope)
	}
	if scope is RecordFields { return scope.candidates(caller, filter) }
	if scope is Namespace { return scope.candidates(caller, filter) }
	site := scope as ReferenceCursor
	binder := site.bind(caller, none)
	ref := site.body.reference(site.id)
	if ref.unqualified() {
		names := VisibleNames{caller, binder.body.names_at(site.id), none}
		return names.candidates(filter)
	}
	return filter.selector_names(&binder, ref)
}

pub struct CompletionFilter {
	types_only bool
	excluded   SortedStrings
pub:
	prefix string
	limit  int
}

fn (f CompletionFilter) collect[T](keys []string, scope T) ?Candidates {
	mut items := []Candidate{cap: int_min(keys.len, f.limit)}
	for i, name in keys {
		if scope.world.control.checkpoint(i) { return none }
		if f.excluded.len > 0 && f.excluded.includes(name) { continue }
		item := scope.candidate(name) or { continue }
		if f.types_only && !item.kind.in_type_position() { continue }
		if items.len == f.limit { return Candidates{items, true} }
		items << item
	}
	return Candidates{items, false}
}

fn (f CompletionFilter) members(file FileScope, target ModuleName,
	edit ?ImportSelection) ?Candidates {
	mut symbols := target.symbols(file.world)?
	members := ModuleMembers{file, symbols, target.visibility, edit}
	return f.collect(symbols.matching(f.prefix), members)
}

fn (f CompletionFilter) fields(file FileScope, typ ?ValueType) ?Candidates {
	record := file.world.representation(typ?, .initializer)?
	owner := TypeReceiver{record}
	scope := ReceiverScope{ FileScope: file }
	members := scope.members(owner, .field)?
	return members.candidates(f)
}

fn (filter CompletionFilter) selector_names(b &BodyBinder,
	ref hir.Reference) ?Candidates {
	target := b.namespace(ref) or {
		return b.member(ref)?.candidates(filter)
	}
	exports := filter.members(b.FileScope, target, none)?
	globals := b.world.globals(b.module)?
	global := globals.resolve(target.name, .local)
	if global !is Definition || global.kind != .global { return exports }
	typ := b.world.value_type(global.id.owner, none) or { return exports }
	members := b.members(typ, ref.kind) or { return exports }
	names := SortedStrings(exports.candidates.map(it.name))
	unique := CompletionFilter{ ...filter, excluded: names }
	return filter.merge(exports, members.candidates(unique)?)
}

fn (f CompletionFilter) merge(top Candidates, rest Candidates) Candidates {
	first, second := top.candidates, rest.candidates
	more := top.incomplete || rest.incomplete
	if first.len == 0 { return Candidates{second, more} }
	if second.len == 0 { return Candidates{first, more} }
	items := arrays.merge(first, second)
	end := int_min(items.len, f.limit)
	return Candidates{items[..end], more || end < items.len}
}

pub struct ImportBinding {
pub:
	alias     string
	selective bool
}

pub struct ImportSearch {
	VisibleNames
pub:
	qualifier  string
	types_only bool
}

fn (s ImportSearch) available(name string) bool {
	if s.shadows(name) { return false }
	if s.lookup(name) != missing_name { return false }
	if 'builtin' !in s.world.imports.bindings[s.module] { return true }
	return s.world.imported(s.module, 'builtin', name) == missing_name
}

pub fn (s ImportSearch) accepts_query(name string, exact bool) bool {
	if s.qualifier != '' { return s.available(s.qualifier) }
	return name != '' && (!exact || s.available(name))
}

pub fn (s ImportSearch) binding(path string, name string,
	kind ast.DeclarationKind) ?ImportBinding {
	typ := NominalKind.from(kind) != none
	if s.types_only && !typ { return none }
	base := path.all_after_last('.')
	qualified := s.qualifier != ''
	if qualified && base != s.qualifier { return none }
	if !qualified && !s.available(name) { return none }
	symbol := typ || kind == .function
	selectable := symbol && !qualified && name != base
	for edge in s.index.surface.imports {
		if edge.path != path { continue }
		if qualified { return none }
		if edge.guard != '' || edge.alias == '_' { return none }
		if s.shadows(edge.alias) { return none }
		module_name := s.FileScope.binding(edge.alias)
		if module_name !is ModuleName { return none }
		return ImportBinding{module_name.name, selectable}
	}
	binding := ImportBinding{base, selectable}
	if qualified || s.available(base) { return binding }
	parts := path.split('.')
	for start := parts.len - 2; start >= 0; start-- {
		alias := parts[start..].join('_')
		if !s.available(alias) { continue }
		return ImportBinding{alias, false}
	}
	return none
}
