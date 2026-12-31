module hir

import modules.ast { NamePath, NominalHead, Selector }
import modules.syntax { Element, Kind, Walk }

pub enum ValueUse as u8 {
	identity
	invalid
	payload
	construct
	typed
	function
	call
	application
	specialize
	address
	dereference
	index
	slice
	option
	result
	unwrap
	optional_fallback
	checked_index
	iteration
}

fn ValueUse.from(node Element) ?ValueUse {
	match node.kind {
		.bracket_application { return ValueUse.application }
		.index_expression { return ValueUse.index }
		.slice_expression { return ValueUse.slice }
		.prefix_expression, .postfix_expression {}
		else { return none }
	}
	mut children := node.children()
	use := match children.token()?.token {
		.ampersand { ValueUse.address }
		.star { ValueUse.dereference }
		.question { ValueUse.option }
		.bang { ValueUse.result }
		else { return none }
	}
	prefix := use in [.address, .dereference]
	if prefix != (node.kind == .prefix_expression) { return none }
	return use
}

fn (use ValueUse) indexed(arguments Walk) ?ValueUse {
	if use == .slice { return use }
	mut children := arguments
	argument := children.node()?
	single := children.node() == none
	indexable := single && ast.TypeRef.cast(argument) == none
	if indexable { return use }
	return ValueUse.specialize
}

pub struct Never {}

pub type ValueRoot = Literal | ReferenceId | Never

@[noinit]
pub struct ValueOrigin {
	start int
	end   int
pub:
	root ValueRoot @[required]
}

pub fn (o ValueOrigin) plain() bool {
	return o.start == o.end
}

pub fn (o ValueOrigin) reference() ?ReferenceId {
	root := o.root
	if root is ReferenceId { return root }
	return none
}

fn (o ValueOrigin) direct_reference() ?ReferenceId {
	if !o.plain() { return none }
	return o.reference()
}

fn (callee ValueOrigin) call_target(state &BodyLowering) ?ReferenceId {
	id := callee.reference()?
	if state.references[id.index].kind != .callee { return none }
	if callee.plain() { return id }
	if callee.end - callee.start != 1 { return none }
	use := state.projections[callee.start]
	return if use in [.specialize, .application] { id } else { none }
}

pub struct ArgumentSlot {
pub:
	callee ValueOrigin
	index  int
}

pub struct FieldIndex {
pub:
	receiver ReferenceId
	index    int
}

pub struct FieldUpdate {
pub:
	receiver ReferenceId
	replaced []string
}

pub struct Write {
pub:
	target ReferenceId
	end    int
}

pub type TypeSource = ArgumentSlot
	| Write
	| FieldIndex
	| FieldUpdate
	| ResultSlot
	| ValueOrigin

fn (want TypeSource) input() ?ValueOrigin {
	return match want {
		ValueOrigin { want }
		Write { ValueOrigin{ root: want.target } }
		ArgumentSlot { want.callee }
		FieldIndex, FieldUpdate { ValueOrigin{ root: want.receiver } }
		ResultSlot { none }
	}
}

pub struct Expected[T] {
pub:
	source   T
	elements int
}

pub type ExpectedType = Expected[TypeSource]

fn (hint ExpectedType) in_scope(scope ScopeId,
	mut body BodyLowering) ?ExpectedType {
	source := hint.source
	if source !is ResultSlot { return hint }
	return ExpectedType{body.result_type(source, scope)?, hint.elements}
}

type EnumSource = CallSlot | TypeSource

type EnumContext = Expected[EnumSource]

fn (hint EnumContext) nested(layers int) EnumContext {
	return EnumContext{hint.source, hint.elements + layers}
}

fn (hint EnumContext) member(token Element, scope ScopeId,
	mut lowering BodyLowering) ValueInput {
	source := hint.source
	if source is CallSlot {
		member := ArgumentMember{source.index, hint.elements, scope, token}
		lowering.calls[source.call].members << member
		return InputKind.contextual
	}
	expected := ExpectedType{source as TypeSource, hint.elements}
	use := lowering.member(.implicit_member, expected)
	return ValueOrigin{ root: lowering.path_part(token, scope, use) }
}

pub struct TypeCheck {
pub:
	range    Span
	expected ExpectedType
	actual   ValueInput
}

pub fn (c TypeCheck) site() ?ReferenceId {
	dest := c.expected.source
	if dest is Write { return dest.target }
	if c.actual is ValueOrigin { return c.actual.reference() }
	return none
}

pub fn (c TypeCheck) expand(body &Body, mut checks []TypeCheck) {
	if c.actual !is ValueOrigin { return }
	id := c.actual.direct_reference() or { return }
	formula := body.formula(id) or { return }
	op := formula.op
	choice := op is Operator && op == .choice
	if !choice && op !is TypeLayer { return }
	depth := c.expected.elements + int(!choice)
	hint := ExpectedType{c.expected.source, depth}
	for input in body.arguments(formula.range) {
		if input !is ValueOrigin { continue }
		checks << TypeCheck{c.range, hint, input as ValueOrigin}
	}
}

pub enum InputKind as u8 {
	unknown
	spread
	contextual
}

pub type ValueInput = ValueOrigin | InputKind

pub enum Operator as u8 {
	append
	integral
	reflected
	choice
}

pub type Operation = TypeLayer | Operator | Infix | ResultSlot | BranchTest

fn (op Operation) context_depth() ?int {
	if op is TypeLayer { return 1 }
	if op is Operator && op == .integral { return 0 }
	return none
}

pub struct Formula {
pub:
	op    Operation
	range Span
}

@[params]
struct ValueRequest {
	sink     ?ValueTarget
	implicit ?ImplicitCall
	role     ReferenceKind
	use      ValueUse
}

struct Operand {
	node     Element
	role     ReferenceKind
	needed   bool = true
	compound bool
}

fn Operand.handles(kind syntax.Kind) bool {
	return match kind {
		.name, .group_expression { true }
		.member_expression, .comptime_member { true }
		.prefix_expression, .postfix_expression, .or_expression { true }
		.call_expression, .bracket_application, .index_expression { true }
		.array_initializer, .array_literal, .fixed_array_literal { true }
		.map_expression, .struct_expression, .slice_expression { true }
		.function_expression, .cast_expression, .binary_expression { true }
		else { false }
	}
}

struct MemberStep {
	site Element
	role ReferenceKind
}

struct Specialization {
	arguments Walk
	use       ValueUse
}

type ValueTarget = ExpectedValue
	| &BranchResult
	| Walk
	| BindingSlot
	| ResultBindings

type ValueStep = ScopeId
	| Operand
	| MemberStep
	| Specialization
	| Operands
	| Element
	| InputSlot
	| Calculation
	| ImplicitCall
	| ValueUse

struct InputSlot {
	index int
	hint  ?EnumContext
}

type BindingSlot = int

struct ResultBindings {
	slots Span
	check ?Span
}

fn (r ResultBindings) bind(value ValueInput, scope ScopeId,
	mut lowering BodyLowering) {
	defer {
		if r.check != none { lowering.binding_values.trim(r.slots.start) }
	}
	if value !is ValueOrigin { return }
	check := lowering.mode != .bindings || lowering.guards.len > 0
	if r.check != none && !check { return }
	first := lowering.evidence.len
	lowering.evidence << value
	input := Span{first, first + 1}
	arity := r.slots.end - r.slots.start
	for i in 0 .. arity {
		if lowering.control.checkpoint(i) { return }
		formula := Formula{ResultSlot{i, arity}, input}
		range := r.check or {
			lowering.binding_values << lowering.formula(formula, scope)
			continue
		}
		target := lowering.binding_values[r.slots.start + i]
		if target !is ValueOrigin { continue }
		want := target as ValueOrigin
		actual := lowering.formula(formula, scope)
		lowering.required.include(want.root)
		expected := want.destination(range.end)
		lowering.check(ExpectedValue{range, expected}, actual)
	}
}

struct ExpectedValue {
	range    Span
	expected ExpectedType
}

struct ValueRun {
	base   int
	scope  ScopeId
	target ?ValueTarget
}

const contextual_values = [
	Kind.match_expression,
	.if_expression,
	.comptime_if,
	.group_expression,
	.binary_expression,
	.array_literal,
	.fixed_array_literal,
	.map_expression,
]!

fn (mut l BodyLowering) value(node Element, scope ScopeId,
	request ValueRequest) {
	run := ValueRun{l.value_steps.len, scope, request.sink}
	if request.use != .identity { l.value_steps << request.use }
	if call := request.implicit { l.value_steps << call }
	update := request.role == .write && request.implicit != none
	input := Operand{node, request.role, request.sink != none, update}
	origin := l.operand(input, run)
	l.resume(run, origin)
}

fn (mut l BodyLowering) resume(run ValueRun, value ValueInput) {
	mut active := run
	mut origin := value
	for turn := 0; l.value_steps.len > run.base; turn++ {
		if l.control.checkpoint(turn) { return }
		step := l.value_steps.pop()
		if step is ScopeId {
			active = ValueRun{ ...active, scope: step }
			continue
		}
		if step is Element {
			l.start_choice(step, active, origin)
			return
		}
		origin = l.evaluate(step, active, origin)
	}
	if target := run.target { l.deliver(target, active.scope, origin) }
}

fn (mut l BodyLowering) evaluate(step ValueStep, run &ValueRun,
	value ValueInput) ValueInput {
	scope := run.scope
	if step is Operand { return l.operand(step, run) }
	if step is Calculation {
		seed := l.evidence[step.range.start]
		if seed is InputKind && seed == .contextual { return seed }
		return l.formula(step.Formula, scope, step.site)
	}
	if step is Operands {
		step.finish(run, value, mut l)
		return InputKind.unknown
	}
	if step is InputSlot {
		l.evidence[step.index] = value
		return InputKind.unknown
	}
	if step is ValueUse && step == .call {
		inputs := l.calls.pop()
		if value is ValueOrigin { inputs.bind(value, mut l) }
	}
	if value !is ValueOrigin { return InputKind.unknown }
	origin := value as ValueOrigin
	if step is ImplicitCall {
		return step.apply(origin, scope, mut l)
	}
	if step is MemberStep {
		use := l.member(step.role, source: origin)
		id := l.path_part(step.site, scope, use)
		return ValueOrigin{ root: id }
	}
	if step is Specialization {
		if id := origin.direct_reference() { l.specialize(id, step) }
		return l.project(origin, step.use)
	}
	return l.project(origin, step as ValueUse)
}

fn (mut l BodyLowering) deliver(target ValueTarget, scope ScopeId,
	value ValueInput) {
	mut sink := target
	match mut sink {
		&BranchResult { sink.record(value, l) }
		Walk {
			patterns := l.patterns(value, none)
			l.frames << BodyFrame{patterns, scope, sink}
		}
		BindingSlot { l.binding_values[int(sink)] = value }
		ResultBindings { sink.bind(value, scope, mut l) }
		ExpectedValue { l.check(sink, value) }
	}
}

fn (mut l BodyLowering) operand(input Operand, run &ValueRun) ValueInput {
	scope := run.scope
	unknown := InputKind.unknown
	mut current := input
	for step := 1; current.node.kind != .name; step++ {
		if l.control.checkpoint(step) { return unknown }
		member := Selector.cast(current.node) or {
			current = l.projection(current, scope) or { break }
			continue
		}
		parent := member.receiver or {
			hint := l.enum_context(run, 0) or { return unknown }
			return hint.member(member.site, scope, mut l)
		}
		if parent.kind != .name {
			l.value_steps << MemberStep{member.site, current.role}
			current = Operand{ node: parent }
			continue
		}
		name := NamePath.cast(parent) or { return unknown }
		root := l.path_part(name.root, scope, ReferenceUse{})
		use := l.direct_member(root, current.role, .path)
		id := l.path_part(member.site, scope, use)
		return ValueOrigin{ root: id }
	}
	node := current.node
	role := current.role
	if origin := l.atom(node, scope, role) { return origin }
	if call := ast.Invocation.cast(node) {
		l.invocation(call, scope)
		return unknown
	}
	if l.expression(current, scope) { return unknown }
	if node.kind == .binary_expression {
		test := Condition{ node: node }
		if !l.narrow(test, scope, false) { l.match_subject(node, scope) }
		return unknown
	}
	kind := node.kind
	if kind == .function_expression {
		return l.closure(node, scope) or { return unknown }
	}
	if kind == .struct_expression {
		return l.construction(node, scope) or { return unknown }
	}
	if kind in [.array_initializer, .map_expression, .cast_expression] {
		return l.typed_expression(node, scope) or { return unknown }
	}
	if kind == .postfix_expression {
		l.children(node, scope, .write)
		return unknown
	}
	if Operand.handles(kind) {
		l.children(node, scope, role)
	} else {
		l.frames << BodyFrame.region(node, scope)
	}
	return unknown
}

fn (mut l BodyLowering) expression(input Operand, scope ScopeId) bool {
	node := input.node
	if node.kind in [.if_expression, .comptime_if] {
		if !input.needed { return false }
		l.value_steps << node
		return true
	}
	if node.kind == .match_expression {
		if !input.needed { return false }
		inputs := l.match_inputs(node, scope) or { return false }
		l.value_steps << inputs.pattern
		l.value_steps << Operand{ node: inputs.subject }
		return true
	}
	mut inputs := Operands.from(input) or { return false }
	op := inputs.op
	if op is Infix && op in ['==', 'in'] {
		if ast.MatchInputs.cast(node) != none { return false }
	}
	first := inputs.items.node() or { return true }
	value := l.element_value(first, scope)
	l.value_steps << inputs
	l.value_steps << Operand{ node: value }
	return true
}

fn (mut l BodyLowering) atom(node Element, scope ScopeId,
	role ReferenceKind) ?ValueOrigin {
	if node.kind in [.name, .named_type, .qualified_type] {
		path := NamePath.cast(node)?
		return ValueOrigin{ root: l.path(path, scope, role) }
	}
	if node.kind == .type_expression && role == .callee {
		typ := ShapedType.argument(node)?
		id := l.nominal(typ.head, scope, role)
		l.annotations.append(id, typ.shape)
		return ValueOrigin{ root: id }
	}
	literal := Literal.from(node)?
	if node.kind != .literal { l.children(node, scope, .value) }
	return ValueOrigin{ root: literal }
}

fn (mut l BodyLowering) projection(input Operand, scope ScopeId) ?Operand {
	node := input.node
	if node.kind in [.group_expression, .expression_list] {
		return Operand{ ...input, node: node.children().only_node()? }
	}
	if node.kind == .or_expression { return l.handler(node, scope) }
	mut use := ValueUse.from(node)?
	child, children := node.split_node()?
	if use in [.index, .application, .slice] {
		use = use.indexed(children)?
		l.frames << BodyFrame{ scope: scope, walk: children }
	}
	if use !in [.index, .application, .specialize] {
		l.value_steps << use
		return Operand{ node: child }
	}
	l.value_steps << Specialization{children, use}
	if use != .specialize { l.index_site(input, children) }
	role := if use == .index { ReferenceKind.value } else { input.role }
	return Operand{ node: child, role: role }
}

fn (mut l BodyLowering) project(origin ValueOrigin,
	use ValueUse) ValueOrigin {
	if use == .identity { return origin }
	last := origin.end - 1
	previous := l.projections[last] or { ValueUse.invalid }
	if previous == .checked_index && use == .option { return origin }
	indexed := !origin.plain() && previous in [.index, .application]
	indexed_use := match use {
		.option { ValueUse.invalid }
		.result, .unwrap { ValueUse.checked_index }
		else { use }
	}
	if indexed && indexed_use != use {
		l.projections[last] = indexed_use
		return origin
	}
	start := if origin.plain() { l.projections.len } else { origin.start }
	l.projections << use
	return ValueOrigin{start, l.projections.len, origin.root}
}

fn (v ValueOrigin) destination(end int) ExpectedType {
	id := v.direct_reference() or { return ExpectedType{ source: v } }
	return ExpectedType{ source: Write{id, end} }
}

fn (mut l BodyLowering) check(sink ExpectedValue, value ValueInput) {
	dest := sink.expected.source
	if value !is ValueOrigin && dest !is Write { return }
	check := TypeCheck{sink.range, sink.expected, value}
	if l.mode != .bindings { l.checks << check }
	if value is ValueOrigin { l.required.include(value.root) }
	if l.guards.len == 0 { return }
	if dest is Write { l.writes[dest.target.index] = check }
}

fn (mut l BodyLowering) expected_value(node Element, scope ScopeId,
	hint ExpectedType) {
	token := Selector.implicit(node)
	plain := token == none && node.kind !in contextual_values
	track := l.guards.len > 0 && hint.source is Write
	if plain && !track && l.mode == .bindings {
		l.visit(node, scope, .value)
		return
	}
	expected := hint.in_scope(scope, mut l) or {
		l.visit(node, scope, .value)
		return
	}
	if token != none {
		use := l.member(.implicit_member, expected)
		l.path_part(token, scope, use)
		return
	}
	if input := expected.source.input() { l.required.include(input.root) }
	range := Span.trimmed(node)
	l.value(node, scope, sink: ExpectedValue{range, expected})
}

fn (l &BodyLowering) same_witness(lhs ValueInput, rhs ValueInput) bool {
	if lhs !is ValueOrigin { return false }
	if rhs !is ValueOrigin { return false }
	if !lhs.plain() || !rhs.plain() { return false }
	left, right := lhs.root, rhs.root
	if left is Literal { return right is Literal && left == right }
	if left !is ReferenceId || right !is ReferenceId { return false }
	ref := l.references[left.index]
	if ref.kind != .implicit_member { return false }
	other := l.references[right.index]
	return ref.ReferenceUse == other.ReferenceUse && ref.name == other.name
}

fn (mut l BodyLowering) enum_context(run &ValueRun, depth int) ?EnumContext {
	mut layers := depth
	for i := l.value_steps.len - 1; i >= run.base; i-- {
		step := l.value_steps[i]
		if step is InputSlot { return step.hint?.nested(layers) }
		if step !is Operands { return none }
		layers += step.op.context_depth()?
	}
	mut target := run.target?
	if mut target is &BranchResult {
		return target.context(mut l)?.nested(layers)
	}
	if target !is ExpectedValue { return none }
	expected := target.expected
	return EnumContext{expected.source, expected.elements + layers}
}

fn (mut l BodyLowering) formula(step Formula, scope ScopeId,
	site ?Span) ValueOrigin {
	id := ReferenceId{l.references.len}
	slot := l.operations.len
	mut facts := unnamed
	op := step.op
	if op is Infix && site != none && l.mode != .diagnostics {
		name := if op == 'in' { '==' } else { string(op) }
		facts = l.names.intern(name)
		l.reference_spans << NameSite[ReferenceId]{id, site}
		l.required.include(id)
	}
	use := ReferenceUse{ slot: slot, kind: .computed }
	l.references << Reference{use, facts, scope}
	l.actuals.append(id, InputRange{scope, step.range})
	l.operations << step.op
	if l.mode == .checked { l.element_checks(step, id) }
	return ValueOrigin{ root: id }
}

fn (mut l BodyLowering) element_checks(step Formula, id ReferenceId) {
	append := step.op is Operator && step.op == .append
	if !append && step.op !is TypeLayer { return }
	start, end := step.range.start, step.range.end
	if end - start < 2 { return }
	first := l.evidence[start]
	if first !is ValueOrigin || first.root !is ReferenceId { return }
	l.required.include(id)
	source := first as ValueOrigin
	want := ExpectedType{ source: source }
	for input in l.evidence[start + 1..end] {
		if input !is ValueOrigin { continue }
		actual := input as ValueOrigin
		l.checks << TypeCheck{ expected: want, actual: actual }
		if !append { continue }
		element := ExpectedType{source, 1}
		l.checks << TypeCheck{ expected: element, actual: actual }
	}
}

fn (mut l BodyLowering) construction(node Element,
	scope ScopeId) ?ValueOrigin {
	name, walk := node.split_node()?
	head := NominalHead.cast(name) or {
		l.frames << BodyFrame{ scope: scope, walk: walk }
		typ := BodyFrame{
			scope:  scope
			action: ReferenceKind.type_name
			walk:   Walk.single(name)
		}
		l.frames << typ
		return none
	}
	receiver := l.nominal(head, scope, .type_name)
	origin := ValueOrigin{ root: receiver }
	if fields := node.lookup(.construction_body) {
		use := l.member(.field, source: origin)
		inputs := FieldInputs{ owner: use }
		l.frames << BodyFrame{inputs, scope, fields.children()}
	}
	return l.project(origin, .construct)
}

struct FieldInputs {
mut:
	owner ReferenceUse
	index int
}

fn (mut f FieldInputs) visit(node Element, scope ScopeId,
	mut l BodyLowering) {
	if binding := ast.KeyValue.read(node, .field_initializer) {
		id := l.path_part(binding.key, scope, f.owner)
		origin := ValueOrigin{ root: id }
		l.expected_value(binding.value, scope, source: origin)
		return
	}
	if node.kind == .update_expression && l.mode == .checked {
		value := node.children().only_node() or { return }
		update := f.update(l.frames.last().walk) or { return }
		l.expected_value(value, scope, source: update)
		return
	}
	if node.kind != .field_initializer || f.owner.source != .reference {
		l.frames << BodyFrame.region(node, scope)
		return
	}
	value := node.children().only_node() or { return }
	slot := FieldIndex{ReferenceId{f.owner.slot}, f.index}
	f.index++
	l.expected_value(value, scope, source: slot)
}

fn (f FieldInputs) update(fields Walk) ?FieldUpdate {
	if f.owner.source != .reference { return none }
	mut rest := fields
	mut replaced := []string{}
	for {
		node := rest.node() or { break }
		key := ast.KeyValue.read(node, .field_initializer) or { continue }
		replaced << key.key.text()
	}
	return FieldUpdate{ReferenceId{f.owner.slot}, replaced}
}
