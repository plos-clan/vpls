module resolve

import modules.ast { DeclarationKind }
import modules.hir {
	TypeHint,
	ResultTypes,
	ItemId,
	SymbolId,
	Compatibility,
}
import modules.sequence { sort_unique }

enum AssignmentMode {
	value
	argument
	element
}

struct Requirement {
	TypeEnvironment
	name string
	kind DeclarationKind
}

fn (r &Requirement) bind(root MemberBase) ?BoundDefinition {
	world := r.world
	query := MemberQuery{ kind: r.kind, access: .contract, name: r.name }
	member := query.search(world, root, .promoted).member?
	found := world.type_scope(member.id.owner, member.arguments, .template)?
	if r.kind == .field {
		mutable := r.context.item().modifiers.has(.mutable)
		if mutable && !member.modifiers.has(.mutable) { return none }
	} else {
		r.check_method(found)?
		if r.context.item().returns != .typed { return member }
	}
	r.check_result(found)?
	return member
}

fn (spec &Requirement) check_method(found TypeEnvironment) ? {
	method := spec.context.item()
	item := found.context.item()
	if !method.accepts_method_shape(item) { return none }
	if item.parameters?.names.len > 0 {
		args := found.substitution?
		if args.types.any(it == none) { return none }
	}
	for slot, formal in method.formals {
		candidate := item.formals[slot]
		if formal.passing != candidate.passing { return none }
		spec.check_hint(formal.typ, found, candidate.typ)?
	}
}

fn (spec &Requirement) check_result(found TypeEnvironment) ? {
	left := spec.context.item()
	right := found.context.item()
	parts := left.typ[ResultTypes]() or {
		hint := left.typ[TypeHint]()?
		return spec.check_hint(hint, found, right.typ[TypeHint]())
	}
	actual := right.typ[ResultTypes]()?
	want := CallResults{spec.TypeInstance, parts, parts.layer}
	got := CallResults{found.TypeInstance, actual, actual.layer}
	if !want.same(got, spec.world) { return none }
}

struct ContractMatch {
	target ?SymbolId
mut:
	found ?ItemId
}

fn (mut s ContractMatch) record(_ &Requirement, member BoundDefinition) {
	if s.target == ?SymbolId(member.id) { s.found = member.id.owner }
}

fn (w &World) contract(owner ItemId, args ?&Substitution) ?InterfaceContract {
	e := w.type_scope(owner, args, .template)?
	root := w.member_scope(owner)?
	mut contract := InterfaceContract{ world: w }
	contract.include(e)?
	base := MemberBase{root, args}
	for parent in w.promoted(base, .methods)? {
		owner_id := w.facts.members.scopes[parent.slot].owner
		env := w.type_scope(owner_id, parent.arguments, .template)?
		contract.include(env)?
	}
	return contract
}

struct InterfaceContract {
	world &World
mut:
	members []Requirement
}

fn (mut c InterfaceContract) include(environment TypeEnvironment) ? {
	index := environment.context.index
	if environment.context.item().modifiers.has(.incomplete) { return none }
	for slot in index.children(environment.context.slot, c.world.control) {
		context := TypeContext{slot, environment.context.nearest, index}
		spec := TypeEnvironment{ ...environment, context: context }
		c.require(spec)?
	}
	if c.world.control.checkpoint(0) { return none }
}

fn (mut c InterfaceContract) require(env TypeEnvironment) ? {
	item := env.context.item()
	if item.kind == .embedded_type { return }
	if item.modifiers.has(.conditional) || item.names.len == 0 { return none }
	kind := DeclarationKind.from(item.kind)?
	if kind !in [.field, .method] { return none }
	if item.parameters?.names.len != 0 { return none }
	for spelling in item.names {
		name := kind.member_name(spelling)
		c.members << Requirement{env, name, kind}
	}
}

fn (c &InterfaceContract) implementation(actual ValueType,
	selection ?SymbolId) ?ItemId {
	mut query := ContractMatch{ target: selection }
	owner := c.verify(actual, mut query)?
	return if selection == none { owner } else { query.found }
}

fn (c &InterfaceContract) verify[T](actual ValueType, mut out T) ?ItemId {
	if actual.shape.dereferenced().head() != .nominal { return none }
	owner := actual.nominal()?.owner
	if c.members.len == 0 { return owner }
	root := MemberBase{c.world.member_scope(owner)?, actual.arguments}
	for slot in 0 .. c.members.len {
		if c.world.control.checkpoint(slot) { return none }
		req := &c.members[slot]
		member := req.bind(root)?
		method := member.modifiers.has(.method)
		if req.kind == .method && !method { continue }
		out.record(req, member)
	}
	return owner
}

fn (c &InterfaceContract) direct(children []InterfaceContract) ![]ItemId {
	types := TypeCatalog.load(c.world)!
	control := c.world.control
	mut ids := []ItemId{}
	for slot in types.candidates(c).slots {
		control.poll(0)!
		value := types.concrete[slot]
		matched := c.implementation(value, none) or { continue }
		inherited := children.any(it.implementation(value, none) != none)
		if inherited { continue }
		ids << matched
	}
	sort_unique(mut ids)
	control.poll(0)!
	return ids
}

struct TypePair {
	world &World
	left  ValueType
	right ValueType
}

fn (p &TypePair) check_bound(proofs ?&BoundProofs) ? {
	world := p.world
	expected, actual := p.left, p.right
	if actual.same(expected) { return }
	mut witness := actual
	parameter := actual.head
	if parameter is SymbolId {
		if actual.shape.head() != .nominal { return none }
		witness = world.bound(parameter)?
		if witness.same(expected) { return }
		if witness.nominal()?.kind != .interface_type { return none }
	}
	if expected.shape.head() != .nominal { return none }
	head := expected.nominal()?
	args := expected.arguments
	if head.kind == .interface_type {
		contract := world.contract(head.owner, args)?
		return contract.check(p, witness, proofs)
	}
	if parameter is SymbolId { return none }
	if head.kind == .aggregate {
		if args != none { return none }
		fit := p.embedding()
		if fit != .compatible { return none }
		return
	}
	env := world.type_scope(head.owner, args, .template)?
	choices := env.context.item().choices?
	for option in env.arguments(choices) {
		member := option or { continue }
		if member.same(actual) { return }
	}
	return none
}

fn (c &InterfaceContract) check(pair &TypePair, witness ValueType,
	proofs ?&BoundProofs) ? {
	spec := pair.left
	value := pair.right
	concrete := if proofs != none { c.world.concrete(value) } else { none }
	if actual := concrete {
		if mut out := proofs { out.uses << c.prove(spec, actual)? }
		return
	}
	if c.members.len > 0 { c.implementation(witness, none)? }
}

fn (p &TypePair) embedding() Compatibility {
	world := p.world
	base := p.left.nominal() or { return .unknown }
	head := p.right.nominal() or { return .mismatch }
	if p.right.shape.head() != .nominal || head.kind != .aggregate {
		return .mismatch
	}
	root := world.member_scope(head.owner) or { return .unknown }
	receiver := MemberBase{root, p.right.arguments}
	slots := world.promoted(receiver, .fields) or { return .unknown }
	members := world.facts.members
	found := slots.any(members.scopes[it.slot].Nominal == base)
	return if found { .compatible } else { .mismatch }
}

fn (p &TypePair) assign(mode AssignmentMode) Compatibility {
	world := p.world
	mut want := p.left
	mut got := p.right
	mut use := mode
	for {
		want = world.representation(want, .value) or { return .unknown }
		got = world.representation(got, .value) or { return .unknown }
		layer := want.shape.head()
		other := got.shape.head()
		if layer == .nominal && other == .nominal { break }
		fallible := layer == .fallible && other == .nominal
		if fallible && got.head is Nominal { return .unknown }
		wrapped := layer in [.optional, .fallible]
		if use == .element && layer != other { break }
		unwrap := wrapped && layer != other
		slice := layer == .array && other == .fixed_array
		if unwrap { want = want.project(.unwrap) or { return .unknown } }
		if slice { got = got.project(.slice) or { return .unknown } }
		if unwrap || slice { continue }
		if layer != other || layer == .reference { break }
		mut left, mut right := want.shape, got.shape
		fit := left.align(mut right)
		if fit != .compatible { return fit }
		want = ValueType{ ...want, shape: left }
		got = ValueType{ ...got, shape: right }
		if !wrapped { use = .element }
	}
	return TypePair{world, want, got}.classify(use)
}

fn (p &TypePair) classify(mode AssignmentMode) Compatibility {
	want, got := p.left, p.right
	plain := want.shape.head() == .nominal && got.shape.head() == .nominal
	if plain && want.head == got.head { return want.compare_arguments(got) }
	left, right := want.value_class(), got.value_class()
	if left == .opaque || right == .opaque { return .unknown }
	if mode == .argument && left == .aggregate {
		return p.embedding()
	}
	numeric := match left {
		.integer { right == .integer }
		.floating { right in [.integer, .floating] }
		else { false }
	}
	allowed := numeric && mode != .element
	return if allowed { .compatible } else { .mismatch }
}
