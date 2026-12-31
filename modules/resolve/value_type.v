module resolve

import hash { wyhash64_c }
import strings
import modules.hir {
	TypeClass,
	ResultTypes,
	ItemId,
	SymbolId,
	TypeHint,
	TypeShape,
	DefinitionLink,
	DefinitionTarget,
	Compatibility,
}
import modules.vfs { FileId }
import modules.ast { DeclarationKind }

enum NominalKind as u8 {
	aggregate
	sum_type
	alias
	enumeration
	interface_type
}

fn NominalKind.owner(item &hir.Item) ?NominalKind {
	return NominalKind.from(item.declaration_kind()?)
}

fn NominalKind.from(declaration DeclarationKind) ?NominalKind {
	return match declaration {
		.structure, .union_type { NominalKind.aggregate }
		.type_alias { NominalKind.alias }
		.enumeration { NominalKind.enumeration }
		.sum_type { NominalKind.sum_type }
		.interface_type { NominalKind.interface_type }
		else { return none }
	}
}

struct TypeReceiver {
	ValueType
}

@[noinit]
struct Callable {
	owner     ItemId
	arguments ?&Substitution
	unbound   bool
	diverges  bool
}

fn (c Callable) parameters(world &World) ?Parameters {
	env := world.type_scope(c.owner, c.arguments, .instance)?
	return Parameters{env, c.unbound}
}

fn (c Callable) result(world &World) ?MemberReceiver {
	if c.diverges { return MemberReceiver(hir.Never{}) }
	args := c.arguments
	if args != none && args.types.any(it == none) { return none }
	if typ := world.value_type(c.owner, args) { return MemberReceiver(typ) }
	env := world.type_scope(c.owner, args, .instance)?
	types := env.context.item().typ[ResultTypes]()?
	tuple := CallResults{env.TypeInstance, types, types.layer}
	return MemberReceiver(tuple)
}

enum ParameterPresence {
	required
	optional
}

struct Parameters {
	TypeEnvironment
	unbound bool
}

fn (p Parameters) at(slot int) ?hir.Formal {
	item := p.context.item()
	if p.unbound && slot == 0 {
		method := item.method?
		return hir.Formal{&method.receiver, method.passing}
	}
	return item.formal_at(slot - int(p.unbound))
}

fn (p Parameters) type_at(slot int) ?ValueType {
	formal := p.at(slot)?
	return p.instantiate(formal.typ?)
}

fn (e Parameters) presence(formal hir.Formal) ?ParameterPresence {
	if formal.passing == .variadic { return .optional }
	value := e.instantiate(formal.typ?)?
	typ := e.world.representation(value, .value)?
	match typ.shape.head() {
		.optional { return .optional }
		.nominal {}
		else { return .required }
	}
	head := typ.nominal() or { return .required }
	file := e.world.scope(head.owner.file)?
	item := file.index.item(head.owner)?
	return if item.modifiers.has(.options) { .optional } else { .required }
}

struct VariantConstructor {
	Callable
}

enum CallForm as u8 {
	unknown
	empty
	value
	comparison
}

type CallInput = CallForm | ValueType

struct TypedCall {
	result ?ValueType
	method ?Callable
	input  CallInput = CallForm.unknown
}

struct CallResults {
	TypeInstance
	types &hir.ResultTypes
	layer hir.LayerKind
}

fn (r CallResults) same(other CallResults, world &World) bool {
	arity := r.types.parts.len
	if r.layer != other.layer || arity != other.types.parts.len { return false }
	plain := r.substitution == none && other.substitution == none
	if plain && voidptr(r.types) == voidptr(other.types) { return true }
	expected := TypeEnvironment{r.TypeInstance, world, none}
	found := TypeEnvironment{other.TypeInstance, world, none}
	for i, part in r.types.parts {
		if world.control.checkpoint(i) { return false }
		actual := other.types.parts[i]
		expected.check_hint(part, found, actual) or { return false }
	}
	return true
}

type MemberReceiver = Callable
	| TypedCall
	| CallResults
	| ValueType
	| TypeReceiver
	| VariantConstructor
	| ReflectedField
	| bool
	| hir.TypeChoices
	| hir.Never

fn (r MemberReceiver) subject_type() ?ValueType {
	return match r {
		TypeReceiver { r.ValueType }
		ValueType { r }
		else { none }
	}
}

fn (r MemberReceiver) callable() ?Callable {
	return match r {
		Callable { r }
		TypedCall { r.method }
		else { none }
	}
}

fn (r MemberReceiver) instance(kind hir.ReferenceKind) ?&Substitution {
	if r is TypeReceiver { return r.arguments }
	if kind != .callee { return none }
	return r.callable()?.arguments
}

fn (r MemberReceiver) agrees(other MemberReceiver, w &World) bool {
	return match r {
		ValueType { other is ValueType && r.same(other) }
		CallResults { other is CallResults && r.same(other, w) }
		else { false }
	}
}

fn (call MemberReceiver) arity_violation(world &World, count int) ?int {
	if call is TypedCall {
		input := call.input
		form := if input is CallForm { input } else { CallForm.value }
		if form == .unknown { return none }
		optional := form == .comparison && count == 0
		expected := int(form != .empty && !optional)
		return if count == expected { none } else { expected }
	}
	if call !is Callable { return none }
	params := call.parameters(world)?
	item := params.context.item()
	formals := item.formals
	declared := formals.len + int(call.unbound)
	if count == declared || item.modifiers.has(.incomplete) { return none }
	if count > declared {
		variadic := formals.len > 0 && formals.last().passing == .variadic
		return if variadic { none } else { declared }
	}
	for end := declared; end > count; end-- {
		formal := params.at(end - 1)?
		presence := params.presence(formal) or { continue }
		if presence == .required { return end }
	}
	return none
}

@[noinit]
struct Nominal {
	owner ItemId      @[required]
	kind  NominalKind @[required]
}

fn Nominal.from(definition Definition) ?Nominal {
	kind := NominalKind.from(definition.kind)?
	return Nominal{definition.id.owner, kind}
}

fn (n Nominal) value() ValueType {
	return ValueType{ head: n, shape: hir.nominal_shape }
}

fn (n Nominal) template(index &hir.Index) ValueType {
	value := n.value()
	item := index.item(n.owner) or { return value }
	params := item.parameters or { return value }
	if params.names.len == 0 { return value }
	mut types := []?ValueType{cap: params.names.len}
	for slot in 0 .. params.names.len {
		id := index.parameter(n.owner, slot) or { return value }
		types << ValueType{ head: id, shape: hir.nominal_shape }
	}
	args := Substitution.new(n.owner, TypeBindings{types, params.names})
	return ValueType{ ...value, arguments: args }
}

type TypeHead = Nominal | hir.SymbolId | string

fn (head TypeHead) alias_owner() ?ItemId {
	if head !is Nominal { return none }
	return if head.kind == .alias { head.owner } else { none }
}

fn (head TypeHead) symbol() ?SymbolId {
	return match head {
		Nominal { head.owner.symbol() }
		SymbolId { head }
		string { none }
	}
}

@[noinit]
struct ValueType {
	head      TypeHead  @[required]
	shape     TypeShape @[required]
	arguments ?&Substitution
}

fn ValueType.parameter(symbol SymbolId, shape TypeShape,
	args ?&Substitution) ?ValueType {
	parameter := ValueType{ head: symbol, shape: shape }
	bound := args or { return parameter }
	if bound.owner != symbol.owner { return parameter }
	return bound.apply(symbol.slot, shape)
}

fn ValueType.literal(literal hir.Literal) ValueType {
	typ := literal.builtin()
	return ValueType{ head: typ.name, shape: typ.shape }
}

fn (v ValueType) key(seed u64) u64 {
	mut key := wyhash64_c(seed, u64(v.shape.head()))
	if args := v.arguments { key = wyhash64_c(key, args.key) }
	head := v.head
	if head is string { return hash.sum64_string(head, key) }
	symbol := head.symbol() or { return key }
	return wyhash64_c(key, symbol.owner.hash() + u64(symbol.slot))
}

fn (typ ValueType) value_class() TypeClass {
	layer := typ.shape.head()
	match layer {
		.array { return .array }
		.fixed_array { return .fixed_array }
		.map { return .map }
		.optional { return .optional }
		.nominal {}
		else { return .opaque }
	}
	head := typ.head
	if head is string {
		kind := TypeClass.builtin(head) or { return .opaque }
		return if kind == .character { TypeClass.integer } else { kind }
	}
	if head !is Nominal { return .opaque }
	return match head.kind {
		.aggregate { TypeClass.aggregate }
		.enumeration { .enumeration }
		else { .opaque }
	}
}

fn (v ValueType) in_group(pattern string) ?bool {
	layer := v.shape.head()
	return match pattern {
		'\$array' { layer in [.array, .fixed_array] }
		'\$array_dynamic' { layer == .array }
		'\$array_fixed' { layer == .fixed_array }
		'\$map' { layer == .map }
		'\$pointer' { layer == .reference }
		'\$option' { layer == .optional }
		'\$struct' { v.value_class() == .aggregate }
		'\$enum' { v.value_class() == .enumeration }
		'\$string' { v.value_class() == .text }
		'\$float' { v.value_class() == .floating }
		else { none }
	}
}

fn (t ValueType) nominal() ?Nominal {
	head := t.head
	if head is Nominal { return head }
	return none
}

fn (t ValueType) project(use hir.ValueUse) ?ValueType {
	return ValueType{ ...t, shape: t.shape.project(use)? }
}

fn (a ValueType) identity(b ValueType) Compatibility {
	if a.head != b.head { return .mismatch }
	fit := a.shape.strip(b.shape) or { return .mismatch }
	if fit.remainder.head() != .nominal { return .mismatch }
	return if fit.known { .compatible } else { .unknown }
}

fn (a ValueType) compare_arguments(b ValueType) Compatibility {
	if a.arguments == none && b.arguments == none {
		return .compatible
	}
	left := a.arguments or { return .unknown }
	right := b.arguments or { return .unknown }
	return left.compare(right)
}

fn (a ValueType) same(other ValueType) bool {
	if a.identity(other) != .compatible { return false }
	return a.compare_arguments(other) == .compatible
}

fn (first ValueType) operation(op hir.Operation, arity int) ?ValueType {
	if op is hir.TypeLayer {
		return ValueType{ ...first, shape: first.shape.prepend(op, 1) }
	}
	if arity != 2 || first.shape.head() != .nominal { return none }
	kind := first.value_class()
	if op is hir.Operator {
		if op != .integral { return none }
		return if kind in [.integer, .enumeration] { first } else { none }
	}
	if first.head !is string { return none }
	number := kind in [.integer, .floating]
	valid := match op as hir.Infix {
		'+' { number || kind == .text }
		'-', '*', '/', '**' { number }
		'%' { kind == .integer }
		'==', '<' { return bool_type }
		else { false }
	}
	return if valid { first } else { none }
}

fn (v ValueType) map_call(name string, method ?Callable) ?TypedCall {
	if name in ['clone', 'move'] {
		return TypedCall{v, method, CallForm.empty}
	}
	if name !in ['keys', 'values'] { return none }
	mut element := v.project(.index)?
	if name == 'keys' {
		key := v.shape.map_key()
		if key == none { return TypedCall{none, method, CallForm.empty} }
		element = ValueType{key, hir.nominal_shape, none}
	}
	shape := element.shape.prepend(hir.LayerKind.array, 1)
	result := ValueType{ ...element, shape: shape }
	return TypedCall{result, method, CallForm.empty}
}

@[heap]
struct TypeFact {
	value ?ValueType
mut:
	alias AliasTarget = unchecked_alias
}

pub struct InferredType {
pub:
	offset int
	label  string
	typ    ?SymbolId
}

struct LabelArguments {
	args &Substitution
	slot int
}

@[noinit]
pub struct TypeLabels {
	FileScope
mut:
	names map[&hir.Item]string
}

fn (s &TypeLabels) spelling(owner ItemId, name string) ?string {
	w := s.world
	file := s.index.file
	plain := s.unqualified(name)
	if plain is Definition && plain.id.owner == owner { return name }
	for edge in s.index.surface.imports {
		found := w.lookup(file, name, edge.alias)
		if found !is Definition { continue }
		target := found as Definition
		if target.id.owner == owner { return edge.alias + '.' + name }
	}
	return none
}

pub fn (mut labels TypeLabels) collect[T](source &RangeBindings,
	range hir.Span, mut out []T) ! {
	control := labels.world.control
	first := hir.NameSite.first_at(source.inferred, range.start - 1)
	for slot in first .. source.inferred.len {
		control.poll(slot)!
		site := source.inferred[slot]
		offset := site.selection.end
		if offset >= range.end { break }
		local := site.id
		if local.kind !in [.variable, .pattern, .guard] { continue }
		typ := local.typ
		label := labels.format(typ) or { continue }
		out << InferredType{offset, label, typ.head.symbol()}
	}
}

fn (mut labels TypeLabels) head(typ ValueType) ?string {
	head := typ.head
	if head is string { return typ.shape.label(head) }
	symbol := head.symbol()?
	index := labels.world.scope(symbol.owner.file)?.index
	item := index.item(symbol.owner)?
	if symbol.kind == .parameter {
		return typ.shape.label(item.parameters?.names[symbol.slot])
	}
	if typ.arguments == none && item.parameters?.names.len > 0 { return none }
	name := labels.names[item] or {
		spelling := labels.spelling(symbol.owner, item.names[0])?
		labels.names[item] = spelling
		spelling
	}
	return typ.shape.label(name)
}

fn (mut labels TypeLabels) format(value ValueType) ?string {
	head := labels.head(value)?
	args := value.arguments or { return head }
	mut text := strings.new_builder(head.len + 8)
	text.write_string(head)
	mut pending := [LabelArguments{args, 0}]
	for pending.len > 0 {
		group := pending.pop()
		closed := group.slot == group.args.types.len
		separator := if group.slot == 0 { '[' } else { ', ' }
		text.write_string(if closed { ']' } else { separator })
		if closed { continue }
		entry := group.args.types[group.slot]
		typ := entry?
		text.write_string(labels.head(typ)?)
		pending << LabelArguments{group.args, group.slot + 1}
		nested := typ.arguments or { continue }
		pending << LabelArguments{nested, 0}
	}
	return text.str()
}

pub type TypeDestination = BodyType | hir.DefinitionTarget

pub enum BodyType {
	local
	field
}

pub fn (kind BodyType) at(bound &SourceBindings,
	link DefinitionLink) ?DefinitionTarget {
	if kind == .local { return bound.local_type(link.target) }
	file := bound.world.index_scope(bound.semantics.index)?
	lookup := file.member_at(bound.semantics, link.source.start)?
	owner := link.target.symbol.owner
	typ := bound.world.value_type(owner, lookup.root?.arguments?)?
	return bound.world.definition(typ.head.symbol()?)
}

pub fn (w &World) type_labels(file FileId) ?TypeLabels {
	return TypeLabels{ FileScope: w.scope(file)? }
}

pub fn (w &World) type_destination(target DefinitionTarget) ?TypeDestination {
	symbol := target.symbol
	if symbol.kind == .local { return BodyType.local }
	if symbol.kind == .parameter { return target }
	file := w.scope(symbol.owner.file)?
	item := file.index.item(symbol.owner)?
	if NominalKind.owner(item) != none { return target }
	if item.kind == .sum_variant {
		parent := file.index.id(item.parent)
		return TypeDestination(w.definition(parent.symbol())?)
	}
	match item.kind {
		.foreign_struct, .foreign_union { return target }
		.function_declaration, .foreign_function { return none }
		.interface_method { return none }
		else {}
	}
	typ := w.value_type(symbol.owner, none) or {
		if item.kind != .field_declaration { return none }
		item.typ[TypeHint]()?
		return BodyType.field
	}
	return TypeDestination(w.definition(typ.head.symbol()?)?)
}
