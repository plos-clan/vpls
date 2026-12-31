module resolve

import arrays
import modules.sequence { sort_unique }
import modules.ast { DeclarationKind }
import modules.hir { Candidate, Candidates, ReferenceKind, SymbolId }

struct BoundDefinition {
	Definition
	arguments ?&Substitution
}

fn (f BoundDefinition) result(w &World) ?ValueType {
	return w.value_type(f.id.owner, f.arguments)
}

struct MemberSelection {
	fit    TypeMatch
	member ?BoundDefinition
}

fn (a MemberSelection) merge(other MemberSelection) MemberSelection {
	if int(a.fit) > int(other.fit) { return a }
	if int(a.fit) < int(other.fit) { return other }
	left := a.member or { return a }
	right := other.member or { return other }
	if left.id == right.id { return a }
	return MemberSelection{ fit: a.fit }
}

const uncertain_member = MemberSelection{ fit: .unknown }

enum MemberAccess as u8 {
	selector
	type_value
	initializer
	layout
	implicit
	contract
}

struct MemberUse {
	access    MemberAccess
	primary   DeclarationKind
	secondary DeclarationKind
}

fn MemberUse.from(receiver MemberReceiver, role ReferenceKind,
	owner ?Nominal) ?MemberUse {
	instance := receiver is ValueType
	field := DeclarationKind.field
	value := match true {
		instance { field }
		owner?.kind == .sum_type { DeclarationKind.variant }
		else { DeclarationKind.enum_member }
	}
	call := if instance { DeclarationKind.method } else { .function }
	if role.enum_shorthand() {
		if owner?.kind != .enumeration { return none }
		return MemberUse{.selector, value, value}
	}
	if role == .type_name && value != .variant { return none }
	if instance && role in [.field, .layout_field] { return none }
	if !instance && role == .value {
		return MemberUse{.type_value, value, call}
	}
	return match role {
		.value, .discarded, .write { MemberUse{.selector, value, call} }
		.callee { MemberUse{.selector, call, value} }
		.type_name { MemberUse{.selector, value, value} }
		.field { MemberUse{.initializer, field, field} }
		.layout_field { MemberUse{.layout, field, field} }
		else { none }
	}
}

enum MemberReach {
	direct
	aliases
	promoted
}

struct ReceiverMatch {
	rank     TypeMatch = .exact
	bindings ?&Substitution
}

struct MemberQuery {
	kind      DeclarationKind
	access    MemberAccess
	module_id int
	name      string
	arguments ?&Substitution
}

fn (q &MemberQuery) bind(world &World,
	entry &Definition) ?ReceiverMatch {
	interface_method := entry.kind == .method && entry.modifiers.has(.scoped)
	if interface_method || entry.kind in [.field, .variant] {
		return ReceiverMatch{ bindings: q.arguments }
	}
	if !entry.modifiers.has(.parameterized) { return ReceiverMatch{} }
	actual := q.arguments?
	owner := entry.id.owner
	env := world.type_scope(owner, none, .receiver)?
	item := env.context.item()
	params := item.parameters?
	mut inference := CallInference.start(env, params, none)
	template := item.method?.receiver
	rank := inference.match_arguments(template.arguments, actual.types)
	if rank == .mismatch { return none }
	if rank == .unknown { return ReceiverMatch{ rank: rank } }
	checked := env.substitute(inference.bindings, params, false)?
	return ReceiverMatch{rank, checked}
}

fn (q MemberQuery) search(world &World, start ?MemberBase,
	reach MemberReach) MemberSelection {
	mut root := start or { return MemberSelection{} }
	mut aliases := AliasChain{ world: world, view: .declared }
	for {
		set := world.scope_names(root.slot) or { return uncertain_member }
		active := MemberQuery{ ...q, arguments: root.arguments }
		found := set.select(active, world)
		if found.fit != .mismatch || reach == .direct { return found }
		root = aliases.base(root) or { break }
	}
	if reach != .promoted { return MemberSelection{} }
	mode := if q.kind == .method { Promotion.methods } else { .fields }
	slots := world.promoted(root, mode) or {
		return uncertain_member
	}
	depth := if q.kind == .method { MemberReach.direct } else { .aliases }
	mut selected := MemberSelection{}
	for i, parent in slots {
		if world.control.checkpoint(i) { return uncertain_member }
		found := q.search(world, parent.MemberBase, depth)
		selected = selected.merge(found)
	}
	return selected
}

struct ContainerQuery {
	MemberQuery
	actual ValueType
}

fn (q &ContainerQuery) bind(world &World,
	entry &Definition) ?ReceiverMatch {
	actual := q.actual
	unknown := ReceiverMatch{ rank: .unknown }
	owner := entry.id.owner
	env := world.type_scope(owner, none, .template) or { return unknown }
	method := env.context.item().method or { return unknown }
	shape := method.receiver.shape.dereferenced()
	head := actual.shape
	if head.head() != shape.head() { return none }
	want := env.instantiate(method.receiver) or { return unknown }
	fit := head.strip(shape)?
	if fit.remainder.head() != .nominal { return none }
	if !fit.known || actual.head is SymbolId { return unknown }
	base := ValueType{ ...want, shape: shape }
	if base.same(actual) { return ReceiverMatch{} }
	return if base.head == actual.head { unknown } else { none }
}

const no_methods = []string{}
const enum_conversions = ['from', 'from_string']
const flag_conversions = arrays.concat(enum_conversions, 'zero')
const enum_methods = ['str']
const flag_methods = arrays.concat(enum_methods, 'all', 'clear', 'clear_all',
	'has', 'is_empty', 'set', 'set_all', 'toggle')

enum MemberIntent {
	resolve
	complete
}

@[noinit]
struct MemberLookup {
	MemberUse
	world     &World
	root      ?MemberBase
	module_id int
	reach     MemberReach
	base      ?ValueType
	sum       ?MemberBase
}

fn (m MemberLookup) enum_type(members hir.EnumMembers) ?ValueType {
	base := m.base?
	if base.nominal()?.kind != .enumeration { return none }
	for index, name in members.names {
		if m.world.control.checkpoint(index) { return none }
		m.find(.enum_member, name).member?
	}
	return base
}

fn (m MemberLookup) select(name string, use MemberIntent) MemberSelection {
	first := m.find(m.primary, name)
	if first.member != none || m.primary == m.secondary { return first }
	allow_method := use == .complete && m.secondary == .method
	if first.fit != .mismatch && !allow_method { return first }
	second := m.find(m.secondary, name)
	if m.access != .type_value || second.member != none { return second }
	if second.fit != .mismatch && use == .resolve { return second }
	return m.find(.method, name)
}

fn (m MemberLookup) find(kind DeclarationKind, name string) MemberSelection {
	key := kind.member_name(name)
	query := MemberQuery{kind, m.access, m.module_id, key, none}
	selected := query.search(m.world, m.root, m.reach)
	if selected.fit != .mismatch || kind != .method { return selected }
	if parent := m.sum {
		found := query.search(m.world, parent, .direct)
		if found.fit != .mismatch { return found }
	}
	actual := m.container() or { return selected }
	extensions := m.world.container_methods() or { return uncertain_member }
	method := ContainerQuery{query, actual}
	return extensions.select(method, m.world)
}

fn (m MemberLookup) container() ?ValueType {
	if m.access != .selector || m.reach != .promoted { return none }
	typ := m.base?
	layer := typ.shape.head()
	return if layer in [.array, .fixed_array, .map] { typ } else { none }
}

fn (m MemberLookup) missing(ref hir.Reference) ?MissingMember {
	name := ref.name
	if name == '' { return none }
	base := m.base?
	if head := base.nominal() {
		open := head.kind in [.sum_type, .interface_type]
		if open && base.shape.head() == .nominal { return none }
	}
	if ref.kind == .callee {
		if m.primary == .method && name in ['str', 'free'] { return none }
	}
	w := m.world
	root := w.facts.members.scopes[m.root?.slot]
	file := w.scope(root.owner.file)?
	item := file.index.item(root.owner)?
	owner := item.names[0] or { return none }
	builtin := w.imports.bindings[m.module_id]['builtin'] or {
		return MissingMember{owner}
	}
	erased := file.module == builtin && owner in ['array', 'map']
	if erased && m.container() == none {
		extensions := w.container_methods()?
		if name in extensions.entries { return none }
	}
	return MissingMember{owner}
}

fn (m &MemberLookup) candidates(filter CompletionFilter) ?Candidates {
	w := m.world
	mut names := []string{}
	prefix := filter.prefix
	forms := [prefix, '@' + prefix]!
	if root := m.root {
		m.collect_names(root, forms, mut names, m.reach)?
	}
	if parent := m.sum { m.collect_names(parent, forms, mut names)? }
	if m.container() != none {
		mut extensions := w.container_methods()?
		extensions.collect(forms, mut names)
	}
	for name in m.enum_methods() {
		if name.starts_with(prefix) { names << name }
	}
	sort_unique(mut names)
	return filter.collect(names, m)
}

fn (m &MemberLookup) collect_names(start MemberBase, forms [2]string,
	mut names []string, reach ?MemberReach) ? {
	mut active := start
	mut aliases := AliasChain{ world: m.world, view: .declared }
	for {
		mut group := m.world.scope_names(active.slot)?
		group.collect(forms, mut names)
		active = aliases.base(active) or { break }
	}
	if reach != ?MemberReach(.promoted) { return }
	parents := m.world.promoted(active, .names) or { return }
	for p in parents { m.collect_names(p.MemberBase, forms, mut names)? }
}

fn (m MemberLookup) enum_methods() []string {
	if m.primary == m.secondary { return no_methods }
	primary := m.root or { return no_methods }
	root := m.world.facts.members.scopes[primary.slot].Nominal
	if root.kind !in [.alias, .enumeration] { return no_methods }
	base := m.world.representation(root.value(), .receiver) or {
		return no_methods
	}
	if base.shape.head() != .nominal { return no_methods }
	head := base.nominal() or { return no_methods }
	if head.kind != .enumeration { return no_methods }
	file := m.world.scope(head.owner.file) or { return no_methods }
	item := file.index.item(head.owner) or { return no_methods }
	flags := item.modifiers.has(.flag_enum)
	if m.primary in [.enum_member, .function] {
		return if flags { flag_conversions } else { enum_conversions }
	}
	return if flags { flag_methods } else { enum_methods }
}

fn (m MemberLookup) enum_call(ref hir.Reference) ?TypedCall {
	if ref.kind != .callee || ref.name !in m.enum_methods() { return none }
	return match ref.name {
		'has', 'all' { TypedCall{bool_type, none, m.base?} }
		'set', 'clear', 'toggle' { TypedCall{none, none, m.base?} }
		'zero' { TypedCall{m.base?, none, CallForm.empty} }
		'is_empty' { TypedCall{bool_type, none, CallForm.empty} }
		'set_all', 'clear_all' { TypedCall{none, none, CallForm.empty} }
		else { TypedCall{} }
	}
}

fn (m &MemberLookup) candidate(name string) ?Candidate {
	selected := m.select(name, .complete)
	if found := selected.member {
		if found.kind.member_name(name) != name { return none }
		return Candidate.declared(name, found.kind, found.id)
	}
	if selected.fit != .mismatch || name !in m.enum_methods() { return none }
	return Candidate{ name: name, kind: .method }
}
