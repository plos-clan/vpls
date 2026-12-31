module resolve

import modules.hir {
	TypeClass,
	Body,
	NameSite,
	Reference,
	ReferenceId,
	SymbolId,
	SymbolReference,
	ValueOrigin,
}

struct ReceiverSlot {
mut:
	value ?MemberReceiver
}

type ReceiverSlots = []ReceiverSlot

type ReceiverStore = ReceiverSlots | &ReceiverQuery | &BoundBody

const bool_type = ValueType.literal(.boolean)
const int_type = ValueType.literal(.integer)

pub fn (w &World) argument_scope(body &Body) ?&Body {
	file := w.scope(body.owner.file)?
	context := TypeContext.from(file.index, body.owner)
	scope := ReceiverScope{ FileScope: file }
	binder := BodyBinder{scope, body, context, &ReceiverQuery{}, []}
	return binder.scoped().body
}

struct BodyBinder {
	ReceiverScope
	body    &Body
	context ?TypeContext
	values  ReceiverStore
mut:
	elements []?ValueType
}

fn (b BodyBinder) scoped() BodyBinder {
	count := b.body.shorthand.len
	if count == 0 { return b }
	mut resolver := b
	if b.values is ReceiverSlots {
		resolver = BodyBinder{ ...b, values: &ReceiverQuery{} }
	}
	resolver.elements = []?ValueType{len: count, init: none}
	body := b.body.bind_arguments(mut resolver)
	return BodyBinder{ ...resolver, body: body, values: b.values }
}

fn (mut b BodyBinder) classify(body &Body, slot int) hir.ArgumentBinding {
	call := body.shorthand[slot]
	ref := body.reference(call)
	binder := BodyBinder{ ...b, body: body }
	if binder.namespace(ref) != none { return .ordinary }
	value := binder.member_receiver(ref) or { return .unknown }
	if value !is ValueType { return .ordinary }
	world := b.world
	base := world.representation(value, .receiver) or { return .unknown }
	layer := base.shape.head()
	if layer in [.array, .fixed_array] {
		if binder.array_override(value, ref) { return .ordinary }
		b.elements[slot] = base.project(.index)
		return .array
	}
	if layer != .nominal { return .ordinary }
	if base.head is SymbolId { return .unknown }
	head := base.nominal() or { return .ordinary }
	builtin := world.imported(b.module, 'builtin', 'array')
	if builtin is Definition && builtin.id.owner == head.owner {
		return .array
	}
	return .ordinary
}

fn (b &BodyBinder) array_override(value ValueType, ref Reference) bool {
	alias := value.nominal() or { return false }
	if alias.kind != .alias { return false }
	members := b.members(value, .callee) or { return false }
	method := members.select(ref.identifier(), .resolve).member or {
		return false
	}
	return !b.from_builtin(method.id.owner)
}

fn (b &BodyBinder) references(template bool, mut out SourceBinder) {
	body := b.body
	name := out.name
	for id in body.uses() {
		if b.world.control.checkpoint(id.index) { return }
		matches := name == '' || body.reference(id).identifier() == name
		if !matches && body.inputs.slot(id) == none { continue }
		target := b.target(id)
		if !matches { continue }
		deferred := template && target == none && b.dependent(id)
		out.reference(ReferenceCursor{body, id}, target, deferred)
	}
}

fn (b &BodyBinder) dependent(id ReferenceId) bool {
	if b.values is &BoundBody { return b.values.open[id.index] }
	ref := b.body.reference(id)
	if ref.unqualified() { return false }
	if ref.kind == .computed {
		formula := b.body.formula(id) or { return false }
		operand := b.body.arguments(formula.range)[0] or { return false }
		value := b.instance(operand) or { return true }
		return value.head is SymbolId || value.arguments != none
	}
	receiver := b.member_receiver(ref) or { return true }
	if receiver !is ValueType { return true }
	if ref.kind == .implicit_call && ref.name == 'next' {
		if receiver.project(.iteration) != none { return false }
	}
	return receiver.head is SymbolId || receiver.arguments != none
}

fn (b &BodyBinder) output(id ReferenceId) ?&ReceiverSlot {
	store := &b.values
	if store is &ReceiverQuery {
		active := store.active?
		if active != id { return none }
		return &store.output
	}
	slot := b.body.inputs.slot(id)?
	if store is &BoundBody { return &store.receivers[slot] }
	slots := store as ReceiverSlots
	return &slots[slot]
}

fn (b &BodyBinder) value(root hir.ValueRoot) ?MemberReceiver {
	if root is hir.Never { return MemberReceiver(root) }
	if root is hir.Literal { return MemberReceiver(ValueType.literal(root)) }
	id := root as ReferenceId
	mut store := &b.values
	if mut store is &ReceiverQuery { return store.read(id, b) }
	return b.output(id)?.value
}

fn (b &BodyBinder) target(id ReferenceId) ?ReferenceTarget {
	if b.values is &BoundBody { return b.values.targets[id.index] }
	reference := b.body.reference(id)
	if reference.kind.implicit_call() { return b.operation(id)?.target() }
	if reference.unqualified() { return b.unqualified(id, reference) }
	receiver := b.member_receiver(reference) or {
		return b.imported(id, reference)
	}
	if receiver is hir.TypeChoices {
		return b.choices(receiver, reference)
	}
	if receiver is TypeReceiver && reference.name == 'unaliased_typ' {
		mut slot := b.output(id)?
		base := b.world.representation(receiver.ValueType, .value)?
		slot.value = MemberReceiver(TypeReceiver{base})
		return none
	}
	if receiver is ReflectedField {
		mut slot := b.output(id)?
		slot.value = receiver.property(reference.name)
		return none
	}
	lookup := b.member(reference, receiver)
	mut selected := MemberSelection{}
	if members := lookup {
		selected = members.select(reference.name, .resolve)
	}
	if call := b.collection_call(id, receiver, selected) {
		if mut slot := b.output(id) { slot.value = call }
		return selected.member?.id
	}
	if member := selected.member { return b.bind(id, member) }
	if selected.fit != .mismatch { return none }
	members := lookup or { return b.imported(id, reference) }
	call := members.enum_call(reference) or {
		return members.missing(reference)
	}
	if mut slot := b.output(id) { slot.value = call }
	return none
}

fn (b &BodyBinder) collection_call(id ReferenceId, receiver MemberReceiver,
	selected MemberSelection) ?TypedCall {
	if receiver !is ValueType { return none }
	ref := b.body.reference(id)
	if ref.kind != .callee { return none }
	base := b.world.representation(receiver, .receiver)?
	layer := base.shape.head()
	if layer !in [.array, .fixed_array, .map] { return none }
	mut decl := ?Callable(none)
	if member := selected.member {
		if !b.from_builtin(member.id.owner) { return none }
		decl = Callable{ owner: member.id.owner }
	} else if selected.fit != .mismatch {
		return none
	}
	name := ref.identifier()
	if layer == .map { return base.map_call(name, decl) }
	if name in ['first', 'last', 'pop', 'pop_left'] {
		return TypedCall{base.project(.index), decl, CallForm.empty}
	}
	if name in ['clone', 'reverse'] {
		return TypedCall{base.project(.slice), decl, CallForm.empty}
	}
	return match name {
		'filter' { TypedCall{base.project(.slice), decl, bool_type} }
		'map' { TypedCall{b.mapped_type(id, base), decl, CallForm.value} }
		'sort' { TypedCall{none, decl, CallForm.comparison} }
		'sorted' { TypedCall{base, decl, CallForm.comparison} }
		'sorted_with_compare' { TypedCall{base, decl, CallForm.value} }
		'repeat' { TypedCall{base, decl, int_type} }
		'any', 'all' { TypedCall{bool_type, decl, bool_type} }
		'count' { TypedCall{int_type, decl, bool_type} }
		else { none }
	}
}

fn (b &BodyBinder) mapped_type(id ReferenceId, base ValueType) ?ValueType {
	args := b.body.call_inputs(id)?
	if args.len != 1 { return none }
	source := args[0]
	if source !is hir.ValueOrigin { return none }
	mut item := b.projected(source)?
	if item is Callable || item is TypedCall {
		item = b.project(item, .call)?
	}
	if item !is ValueType { return none }
	shape := base.shape.map_elements(item.shape)
	return ValueType{ ...item, shape: shape }
}

fn (b &BodyBinder) member(r Reference, at ?MemberReceiver) ?MemberLookup {
	receiver := at or { b.member_receiver(r)? }
	lookup := b.members(receiver, r.kind)
	original := b.narrowed_sum(r) or { return lookup }
	query := lookup or { return b.members(original, r.kind) }
	slot := b.world.member_scope(original.nominal()?.owner)?
	base := MemberBase{slot, original.arguments}
	return MemberLookup{ ...query, sum: base }
}

fn (b &BodyBinder) narrowed_sum(ref Reference) ?ValueType {
	source := ref.operand(b.body)?.source
	if source !is ValueOrigin { return none }
	if !source.plain() { return none }
	value := b.body.reference(source.reference()?)
	subject := value.refinement?.subject?
	original := b.value(subject)?.subject_type()?
	base := b.world.representation(original, .receiver)?
	if base.nominal()?.kind != .sum_type { return none }
	return base
}

fn (b &BodyBinder) member_receiver(ref Reference) ?MemberReceiver {
	if ref.kind.enum_shorthand() {
		typ := b.expected(ref.ReferenceUse)?
		return MemberReceiver(TypeReceiver{typ})
	}
	source := ref.operand(b.body)?.source
	if source is ValueOrigin {
		value := b.projected(source)?
		if b.body.bounds.len == 0 { return value }
		return b.constrained(source, value) or { value }
	}
	if source !is hir.ArgumentSlot { return none }
	value := b.formal(source)?
	record := b.world.representation(value, .initializer)?
	return MemberReceiver(TypeReceiver{record})
}

fn (b &BodyBinder) constrained(origin ValueOrigin,
	value MemberReceiver) ?MemberReceiver {
	if value !is ValueType { return none }
	head := value.head
	if head !is SymbolId { return none }
	if value.shape.dereferenced().head() != .nominal { return none }
	site := b.body.reference_range(origin.reference()?)?
	for i := b.body.bounds.len - 1; i >= 0; i-- {
		test := b.body.bounds[i]
		if !test.branch.contains(site) { continue }
		actual, typ := b.type_test(test) or { continue }
		if actual.head == value.head { return typ }
	}
	return none
}

fn (b &BodyBinder) choices(types hir.TypeChoices,
	ref Reference) ?MemberSet {
	mut symbols := []SymbolId{cap: types.len}
	for proof in types {
		typ := b.tested(proof)?
		members := b.members(typ, ref.kind)?
		member := members.select(ref.name, .resolve).member?
		if !symbols.any(it == member.id) { symbols << member.id }
	}
	return MemberSet(symbols)
}

fn (b &BodyBinder) tested(proof hir.TestedType) ?ValueType {
	expected := b.value(proof.head)?
	if expected !is TypeReceiver { return none }
	return ValueType{ ...expected.ValueType, shape: proof.shape }
}

fn (b &BodyBinder) type_test(test hir.TypeGuard) ?(ValueType, ValueType) {
	actual := b.value(test.subject)?.subject_type()?
	return actual, b.tested(test.proof)?
}

fn (b &BodyBinder) expected(use hir.ReferenceUse) ?ValueType {
	value := b.expected_type(use.operand(b.body)?)?
	mut typ := b.world.representation(value, .value)?
	if typ.shape.head() != .nominal && use.kind != .pattern {
		typ = b.world.representation(typ.project(.unwrap)?, .value)?
	}
	if typ.shape.head() != .nominal { return none }
	return typ
}

fn (b &BodyBinder) expected_type(expected hir.ExpectedType) ?ValueType {
	source := expected.source
	mut typ := match source {
		hir.ResultSlot { b.result_type(source)? }
		ValueOrigin { b.instance(source)? }
		hir.Write { b.value(source.target)?.subject_type()? }
		hir.ArgumentSlot { b.formal(source)? }
		hir.FieldIndex { b.field_at(source)?.result(b.world)? }
		hir.FieldUpdate { b.value(source.receiver)?.subject_type()? }
	}
	for _ in 0 .. expected.elements { typ = b.project_type(typ, .index)? }
	return typ
}

fn (b &BodyBinder) callback_key(key hir.CollectionKey) CallbackKey {
	if key is hir.KeyForm { return key }
	if key is string { return key }
	at := (key as hir.Span).start
	site := b.body.reference_sites.at(at) or { return hir.KeyForm.dynamic }
	return b.constant(site.id) or { return hir.KeyForm.dynamic }
}

fn (b &BodyBinder) constant(id ReferenceId) ?hir.ItemId {
	target := b.target(id)?
	if target !is SymbolId { return none }
	symbol := target as SymbolId
	if symbol.kind != .declaration { return none }
	item := b.world.item(symbol.owner)?
	if item.kind != .const_declaration { return none }
	return symbol.owner
}

fn (b &BodyBinder) value_source(id ReferenceId) ?(ReferenceId, ?int) {
	if local, source := b.body.binding(id) { return source, local }
	if b.body.reference(id).kind != .callee { return none }
	if b.value(id)? !is TypeReceiver { return none }
	inputs := b.body.call_inputs(id)?
	if inputs.len != 1 { return none }
	value := inputs[0]
	if value !is ValueOrigin { return none }
	return value.reference()?, none
}

fn (b &BodyBinder) field_at(slot hir.FieldIndex) ?BoundDefinition {
	receiver := b.value(slot.receiver)?
	if receiver !is TypeReceiver { return none }
	typ := b.world.representation(receiver.ValueType, .initializer)?
	root := b.world.member_scope(typ.nominal()?.owner)?
	names := b.world.scope_names(root)?
	entry := names.variants[slot.index] or { return none }
	member := entry.definition
	if !names.complete || member.kind != .field { return none }
	return BoundDefinition{member, typ.arguments}
}

fn (b &BodyBinder) result_type(slot hir.ResultSlot) ?ValueType {
	owner := b.body.owner
	args := b.instance_args
	if slot.arity == 1 { return b.world.value_type(owner, args) }
	env := b.world.type_scope(owner, args, .instance)?
	types := env.context.item().typ[hir.ResultTypes]()?
	return env.instantiate(types.at(slot)?)
}

fn (b &BodyBinder) parameters(id ReferenceId) ?Parameters {
	b.body.actuals.get(id)?
	return b.value(id)?.callable()?.parameters(b.world)
}

fn (b &BodyBinder) formal(slot hir.ArgumentSlot) ?ValueType {
	callee := b.projected(slot.callee)?
	if callee is TypedCall {
		if slot.index != 0 { return none }
		input := callee.input
		if input is ValueType { return input }
		if input as CallForm == .comparison { return bool_type }
		return none
	}
	if callee is TypeReceiver {
		if slot.index != 0 { return none }
		return b.world.interface_type(callee.ValueType)
	}
	if callee !is Callable { return none }
	params := callee.parameters(b.world)?
	item := params.context.item()
	builtin_copy := 'copy' in item.names && item.method == none
	if builtin_copy && b.from_builtin(callee.owner) {
		return b.copy_parameter(slot, params)
	}
	return params.type_at(slot.index)
}

fn (b &BodyBinder) copy_parameter(slot hir.ArgumentSlot,
	params Parameters) ?ValueType {
	id := slot.callee.reference()?
	args := b.body.call_inputs(id)?
	if args.len != 2 { return none }
	dst := b.world.representation(b.instance(args[0])?, .receiver)?
	array := dst.project(.slice) or { return params.type_at(slot.index) }
	if slot.index == 0 { return dst }
	src := b.world.representation(b.instance(args[1])?, .receiver)?
	if src.value_class() != .text { return array }
	element := b.world.representation(array.project(.index)?, .value)?
	if element.shape.head() != .nominal { return array }
	return if element.head == TypeHead('u8') { src } else { array }
}

fn (b &BodyBinder) variant(id ReferenceId, owner hir.ItemId,
	explicit ?&Substitution) ?MemberReceiver {
	index := b.world.scope(owner.file)?.index
	item := index.item(owner)?
	parent := Nominal{index.id(item.parent), .sum_type}
	mut result := ValueType{parent, hir.nominal_shape, explicit}
	if pattern := b.body.patterns.get(id) {
		subject := b.expected(pattern)?
		if subject.head != result.head { return none }
		if explicit != none && !subject.same(result) { return none }
		result = subject
	}
	if !item.modifiers.has(.payload) { return MemberReceiver(result) }
	call := Callable{ owner: owner, arguments: result.arguments }
	return MemberReceiver(VariantConstructor{call})
}

fn (b &BodyBinder) unqualified(id ReferenceId,
	reference Reference) ?ReferenceTarget {
	body := b.body
	names := body.names_at(id)
	first := names.visible(reference.name) or {
		return b.module_target(id, reference)
	}
	local := names.binding(first)?
	original := body.original(local)?
	binding := body.local(original)
	if site := body.argument_site(binding) {
		if site.binding != .array { return none }
		mut slot := b.output(id)?
		element := b.elements[site.slot]
		slot.value = MemberReceiver(element?)
		return none
	}
	target := b.local_symbol(original)?
	visible := if original == local { target } else { local.symbol(body.owner) }
	mut slot := b.output(id) or { return visible }
	if target.kind == .parameter {
		slot.value = b.type_arg(id, target)
		return visible
	}
	origin := body.types.get(original) or { return visible }
	projected := b.projected(origin) or { return visible }
	slot.value = match projected {
		TypeReceiver, CallResults { return visible }
		ValueType { b.refined(reference, projected) }
		else { projected }
	}
	return visible
}

fn (b &BodyBinder) type_arg(id ReferenceId, sym SymbolId) ?MemberReceiver {
	shape := b.body.annotation(id)
	mut typ := ValueType{ head: sym, shape: shape }
	if args := b.instance_args {
		name := b.body.reference(id).name
		slot := args.names.index(name)
		if slot >= 0 { typ = args.apply(slot, shape)? }
	}
	return TypeReceiver{typ}
}

fn (b &BodyBinder) refined(ref Reference, value ValueType) MemberReceiver {
	refinement := ref.refinement or { return value }
	if id := refinement.call {
		source := b.value(id) or { return value }
		call := source.callable() or { return value }
		if !call.diverges { return value }
	}
	proof := refinement.proof
	if proof != none && proof is hir.TypeChoices {
		if proof.all(b.tested(it) != none) { return proof }
		return value
	}
	if proof != none && proof is hir.TestedType {
		return b.tested(proof) or { value }
	}
	if proof != none && proof is ValueOrigin {
		actual := b.instance(proof) or { return value }
		if actual.shape.head() == .optional { return value }
	}
	return b.project_type(value, .option) or { value }
}

fn (b &BodyBinder) local_symbol(original hir.LocalId) ?SymbolId {
	body := b.body
	symbol := original.symbol(body.owner)
	local := body.local(original)
	if local.kind in [.implicit, .contextual] { return none }
	if local.kind == .pattern {
		origin := body.types.get(original)?
		receiver := b.value(origin.root)?
		if receiver !is VariantConstructor { return none }
	}
	if local.kind != .type_parameter || local.scope != hir.root_scope {
		return symbol
	}
	context := b.context or { return symbol }
	return context.parameter(local.name) or { symbol }
}

fn (b &BodyBinder) projected(origin ValueOrigin) ?MemberReceiver {
	mut projected := b.value(origin.root)?
	if origin.plain() { return projected }
	uses := b.body.projections(origin)
	for use in uses { projected = b.project(projected, use)? }
	return projected
}

fn (b &BodyBinder) operation(id ReferenceId) ?OperatorCalls {
	ref := b.body.reference(id)
	if ref.kind == .computed { return b.calculation(id) }
	if ref.kind == .element_call { return b.comparison(ref) }
	value := b.member_receiver(ref)?
	if value !is ValueType { return none }
	if ref.name != 'next' { return [b.implicit(value, ref.name)?] }
	base := b.world.representation(value, .receiver)?
	if element := base.project(.iteration) {
		mut slot := b.output(id)?
		slot.value = MemberReceiver(element)
		return none
	}
	method := b.implicit(value, 'next')?
	result := method.result(b.world)?
	element := result.project(.option)?
	if mut slot := b.output(id) { slot.value = MemberReceiver(element) }
	return [method]
}

fn (b &BodyBinder) calculation(id ReferenceId) ?OperatorCalls {
	formula := b.body.formula(id)?
	calls := b.infix(formula) or {
		mut slot := b.output(id)?
		slot.value = b.compute(formula)
		return none
	}
	if mut slot := b.output(id) {
		typ := calls[0].result(b.world)?
		slot.value = MemberReceiver(typ)
	}
	return calls
}

fn (b &BodyBinder) comparison(ref Reference) ?OperatorCalls {
	source := ref.operand(b.body)?.source
	if source !is ValueOrigin { return none }
	call := b.body.reference(source.reference()?)
	receiver := b.member_receiver(call)?
	if receiver !is ValueType { return none }
	if b.array_override(receiver, call) { return none }
	element := b.array_element(receiver)?
	if ref.name == '==' {
		return Equality.resolve(b.ReceiverScope, element)
	}
	return [b.implicit(element, ref.name)?]
}

fn (b &BodyBinder) array_element(value ValueType) ?ValueType {
	base := b.world.representation(value, .receiver)?
	if base.shape.head() !in [.array, .fixed_array] { return none }
	return base.project(.index)
}

fn (b &BodyBinder) infix(formula hir.Formula) ?OperatorCalls {
	op := formula.op
	if op !is hir.Infix { return none }
	operands := b.body.arguments(formula.range)
	if operands.len != 2 { return none }
	left := b.instance(operands[0])?
	if left.head is string { return none }
	right := b.instance(operands[1])?
	if op == 'in' {
		if !left.same(b.array_element(right)?) { return none }
		return Equality.resolve(b.ReceiverScope, left)
	}
	if !left.same(right) { return none }
	if op != '==' { return [b.implicit(left, op)?] }
	shape := left.shape.dereferenced()
	value := ValueType{ ...left, shape: shape }
	return Equality.resolve(b.ReceiverScope, value)
}

fn (b &BodyBinder) compute(formula hir.Formula) ?MemberReceiver {
	inputs := b.body.arguments(formula.range)
	op := formula.op
	if op is hir.ResultSlot {
		source := inputs[0]
		if source !is hir.ValueOrigin { return none }
		results := b.projected(source)?
		if results !is CallResults { return none }
		tuple := results as CallResults
		if tuple.layer != .nominal { return none }
		hint := tuple.types.at(op)?
		env := TypeEnvironment{tuple.TypeInstance, b.world, none}
		return MemberReceiver(env.instantiate(hint)?)
	}
	if op is hir.Operator && op == .reflected {
		return ReflectedField.project(b, inputs)
	}
	choice := op is hir.Operator && op == .choice
	mut head := ?MemberReceiver(none)
	mut complete := true
	for slot, input in inputs {
		if b.world.control.checkpoint(slot) { return none }
		if input !is hir.ValueOrigin { return none }
		projected := b.projected(input)
		complete = complete && projected != none
		value := projected or { continue }
		if value is hir.Never && choice { continue }
		if value !is ValueType && value !is CallResults { return none }
		if head != none && !head.agrees(value, b.world) { return none }
		if head == none { head = value }
	}
	if !complete { return none }
	if choice { return head or { MemberReceiver(hir.Never{}) } }
	value := head?
	if value !is ValueType { return none }
	return MemberReceiver(value.operation(op, inputs.len)?)
}

fn (b &BodyBinder) instance(source hir.ValueInput) ?ValueType {
	if source !is ValueOrigin { return none }
	value := b.projected(source)?
	if value is ValueType { return value }
	return none
}

fn (b &BodyBinder) locals(mut out SourceBinder) {
	body := b.body
	for site in body.local_sites.ordered {
		id := site.id
		selection := site.selection
		symbol := b.local_symbol(id) or { continue }
		reference := symbol.occurrence(body, .declaration) or { continue }
		out.sites << NameSite[SymbolReference]{reference, selection}
		origin := body.types.get(id) or { continue }
		typ := b.instance(origin) or { continue }
		local := TypedLocal{body.local(id).kind, typ}
		out.inferred << NameSite[TypedLocal]{local, selection}
	}
}

fn (b &BodyBinder) namespace(reference Reference) ?ModuleName {
	body := b.body
	id_root := reference.qualifier(body)?
	root := body.reference(id_root)
	if body.names_at(id_root).visible(root.name) != none { return none }
	return b.FileScope.namespace(root.name, b.context?)
}

fn (b &BodyBinder) imported(id ReferenceId, ref Reference) ?ReferenceTarget {
	module_name := b.namespace(ref)?
	found := module_name.member(b.world, ref.identifier())
	if found is Prototypes {
		b.declaration(id, found.Definition, ref.kind)?
		return found.targets
	}
	if found == missing_name && ref.name != '' {
		return MissingExport{module_name.name}
	}
	return b.declaration(id, found, ref.kind)
}

fn (b &BodyBinder) module_target(id ReferenceId,
	reference Reference) ?ReferenceTarget {
	if reference.kind == .capture { return none }
	context := b.context?
	name := reference.name
	if symbol := context.parameter(name) { return symbol }
	if name in ['', '_'] { return none }
	kind := reference.kind
	builtin := TypeClass.builtin(name) != none
	if builtin && kind in [.type_name, .signature_type, .callee, .value] {
		mut slot := b.output(id)?
		typ := ValueType{ head: name, shape: b.body.annotation(id) }
		slot.value = b.type_receiver(id, typ)
		return none
	}
	if symbol := context.receiver_symbol(name, b.FileScope) {
		mut slot := b.output(id) or { return symbol }
		slot.value = b.type_arg(id, symbol)
		return symbol
	}
	found := b.FileScope.unqualified(name)
	if found is Definition && found.kind == .global {
		if b.qualifies_module(id) { return none }
	}
	if found != missing_name { return b.declaration(id, found, kind) }
	if builtin || kind == .signature_type { return none }
	if name[0].is_capital() && kind != .type_name { return none }
	if name in ['C', 'JS'] || context.receiver_parameter(name) { return none }
	return match kind {
		.type_name { MissingName.type_name }
		.callee { MissingName.function }
		else { MissingName.value }
	}
}

fn (b &BodyBinder) qualifies_module(root ReferenceId) bool {
	member := b.body.references[root.index + 1] or { return false }
	qualifier := member.qualifier(b.body) or { return false }
	if qualifier != root { return false }
	target := b.namespace(member) or { return false }
	return target.member(b.world, member.identifier()) != missing_name
}

fn (b &BodyBinder) declaration(id ReferenceId, found Resolution,
	kind hir.ReferenceKind) ?SymbolId {
	if found !is Definition { return none }
	definition := found as Definition
	if kind in [.type_name, .signature_type] && !definition.is_type() {
		return none
	}
	return b.bind(id, BoundDefinition{definition, none})
}

fn (b &BodyBinder) bind(id ReferenceId, target BoundDefinition) SymbolId {
	if mut slot := b.output(id) { slot.value = b.receiver(id, target) }
	return target.id
}

fn (b &BodyBinder) receiver(id ReferenceId, target BoundDefinition) ?MemberReceiver {
	owner := target.id.owner
	args := target.arguments
	if target.kind == .variant { return b.variant(id, owner, args) }
	if target.kind in [.function, .method] {
		return CallInference.resolve(b, id, target)
	}
	head := Nominal.from(target.Definition) or {
		value := b.world.value_type(owner, args)?
		return b.refined(b.body.reference(id), value)
	}
	typ := ValueType{head, b.body.annotation(id), args}
	return b.type_receiver(id, typ)
}

fn (b &BodyBinder) type_receiver(id ReferenceId,
	typ ValueType) ?MemberReceiver {
	if b.body.reference(id).kind == .callee {
		values := b.body.call_inputs(id)?
		if values.len != 1 { return none }
		arg := values[0]
		contextual := arg is hir.InputKind && arg == .contextual
		if contextual && typ.head is string { return none }
	}
	actual := b.body.applications.get(id) or {
		return MemberReceiver(TypeReceiver{typ})
	}
	env := b.type_environment(id)?
	applied := env.apply(typ, env.arguments(actual))?
	return MemberReceiver(TypeReceiver{applied})
}

fn (b &BodyBinder) type_environment(id ReferenceId) ?TypeEnvironment {
	return TypeEnvironment{
		world:        b.world
		context:      b.context?
		site:         ReferenceCursor{b.body, id}
		substitution: b.instance_args
	}
}
