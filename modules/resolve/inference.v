module resolve

import modules.ast { FieldArgument }
import modules.hir {
	Compatibility,
	ItemId,
	ReferenceId,
	TypeHint,
	TypeArguments,
	ValueInput,
}

struct TypeBindings {
mut:
	types []?ValueType
	names []string
}

fn (mut b TypeBindings) unify(slot int, actual ValueType) TypeMatch {
	known := b.types[slot] or {
		b.types[slot] = actual
		return .pattern
	}
	return if known.same(actual) { .pattern } else { .mismatch }
}

fn (b &TypeBindings) size() ?int {
	if b.types.len == 0 { return none }
	mut count := 0
	for entry in b.types {
		value := entry?
		if value.head is hir.SymbolId { return none }
		count += 1 + value.shape.depth()?
		if nested := value.arguments { count += nested.extent? }
	}
	return count
}

struct ArgumentPair {
	left  &Substitution
	right &Substitution
}

fn (p ArgumentPair) compare(mut nested []ArgumentPair) Compatibility {
	a, b := p.left, p.right
	if voidptr(a) == voidptr(b) { return .compatible }
	same_owner := a.owner == b.owner
	if !same_owner || a.types.len != b.types.len { return .mismatch }
	for slot, entry in a.types {
		left := entry or { return .unknown }
		right := b.types[slot] or { return .unknown }
		fit := left.identity(right)
		if fit != .compatible { return fit }
		if left.arguments == none && right.arguments == none { continue }
		first := left.arguments or { return .unknown }
		second := right.arguments or { return .unknown }
		nested << ArgumentPair{first, second}
	}
	return .compatible
}

struct Expansion[T] {
	value  T
	parent int
}

@[heap; noinit]
struct Substitution {
	TypeBindings
	owner  ItemId
	key    u64
	extent ?int
	proofs ?&BoundProofs
}

fn Substitution.new(owner ItemId, bindings TypeBindings,
	proofs ?&BoundProofs) &Substitution {
	mut key := owner.hash()
	for entry in bindings.types {
		typ := entry or { continue }
		key = typ.key(key)
	}
	return &Substitution{bindings, owner, key, bindings.size(), proofs}
}

fn (s &Substitution) expands[T](path []Expansion[T], parent int) bool {
	size := s.extent or { return false }
	mut ancestor := parent
	for ancestor >= 0 {
		step := path[ancestor]
		ancestor = step.parent
		if ancestor < 0 { break }
		last := step.value.arguments or { continue }
		if last.extent != none && last.extent >= size { continue }
		if !s.same_heads(last) { continue }
		from := path[parent].value.arguments
		prior := path[ancestor].value.arguments
		if from == none && prior == none { return false }
		if from != none && from.same_heads(prior) { return false }
	}
	return true
}

fn (s &Substitution) same_heads(prior ?&Substitution) bool {
	base := prior or { return false }
	if s.owner != base.owner { return false }
	for i, arg in s.types {
		current := arg or { return false }
		old := base.types[i] or { return false }
		if current.head != old.head { return false }
		if current.shape.head() != old.shape.head() { return false }
	}
	return true
}

fn (s &Substitution) compare(other &Substitution) Compatibility {
	mut pair := ArgumentPair{s, other}
	mut nested := []ArgumentPair{}
	for {
		fit := pair.compare(mut nested)
		if fit != .compatible || nested.len == 0 { return fit }
		pair = nested.pop()
	}
	return .unknown
}

fn (s &Substitution) apply(slot int, shape hir.TypeShape) ?ValueType {
	value := s.types[slot] or { return none }
	return ValueType{ ...value, shape: shape.wrapping(value.shape) }
}

enum BoundCheck {
	instance
	receiver
	partial
	template
}

struct TypeInstance {
	context      TypeContext
	substitution ?&Substitution
	mode         BoundCheck
}

struct TypeEnvironment {
	TypeInstance
	world &World
	site  ?ReferenceCursor
}

fn (env TypeEnvironment) declared(hint TypeHint) ?ValueType {
	item := env.context.item()
	generic := env.context.nearest != none && env.substitution == none
	if item.kind == .type_declaration && generic { return none }
	return env.instantiate(hint)
}

fn (e TypeEnvironment) instantiate(hint TypeHint) ?ValueType {
	value := e.resolve(hint.TypeName)?
	if hint.arguments.terms.len == 0 { return value }
	return e.apply(value, e.arguments(hint.arguments))
}

fn (e TypeEnvironment) apply(value ?ValueType, types []?ValueType) ?ValueType {
	head := value?
	owner := head.nominal()?.owner
	env := e.world.type_scope(owner, none, e.mode)?
	params := env.context.item().parameters?
	if types.len == 0 || params.names.len != types.len { return none }
	bindings := TypeBindings{types, params.names}
	record := e.site != none && e.site.body.effects != none
	checked := env.substitute(bindings, params, record)?
	return ValueType{ ...head, arguments: checked }
}

fn (e TypeEnvironment) arguments(arguments TypeArguments) []?ValueType {
	terms := arguments.terms
	mut end := terms.len
	mut values := []?ValueType{len: end, init: none}
	for i := terms.len - 1; i >= 0; i-- {
		term := terms[i]
		values[i] = e.resolve(term.TypeName)
		if term.arity == 0 { continue }
		start := end - term.arity
		values[i] = e.apply(values[i], values[start..end])
		end = start
	}
	return values[..end]
}

fn (e TypeEnvironment) resolve(name hir.TypeName) ?ValueType {
	key := if name.qualifier == '' { name.name } else { name.qualifier }
	if site := e.site {
		local := site.body.names_at(site.id).visible(key)
		if local != none { return site.parameter(local, name, e) }
	}
	if name.qualifier == '' && hir.TypeClass.builtin(key) != none {
		return ValueType{ head: key, shape: name.shape }
	}
	if name.qualifier == '' && e.substitution != none {
		args := e.substitution
		local := e.context.index.id(e.context.slot) == args.owner
		slot := args.names.index(key)
		if local && slot >= 0 { return args.apply(slot, name.shape) }
	}
	if param := e.context.parameter(key) {
		args := e.substitution?
		if name.qualifier != '' || args.owner != param.owner { return none }
		return args.apply(param.slot, name.shape)
	}
	file := e.world.scope(e.context.index.file)?
	if name.qualifier == '' {
		symbol := e.context.receiver_symbol(key, file)
		if symbol != none { return ValueType{symbol, name.shape, none} }
	}
	definition := file.type_name(e.context, name)
	if definition !is Definition { return none }
	return ValueType{ head: Nominal.from(definition)?, shape: name.shape }
}

fn (env TypeEnvironment) substitute(bindings TypeBindings,
	params &hir.TypeParameters, record bool) ?&Substitution {
	owner := env.context.index.id(env.context.slot)
	if params.bounds.len == 0 || env.mode == .template {
		return Substitution.new(owner, bindings)
	}
	proofs := if record { &BoundProofs{} } else { none }
	args := Substitution.new(owner, bindings, proofs)
	mut facts := env.world.facts
	if owner in facts.checking_bounds { return none }
	facts.checking_bounds << owner
	defer { facts.checking_bounds.delete_last() }
	proof := TypeEnvironment{ ...env, substitution: args, mode: .template }
	for slot, hint in params.bounds {
		bound := hint or { continue }
		value := args.types[slot]
		if value == none && env.mode != .instance { continue }
		actual := value or { return none }
		expected := proof.instantiate(bound)?
		TypePair{env.world, expected, actual}.check_bound(proofs)?
	}
	return args
}

fn (e TypeEnvironment) check_hint(left ?&TypeHint, other TypeEnvironment,
	right ?&TypeHint) ? {
	expected := e.instantiate(left?)?
	actual := other.instantiate(right?)?
	if !expected.same(actual) { return none }
}

enum TypeMatch as u8 {
	mismatch
	pattern
	exact
	unknown
}

struct CallEvidence {
	sources []ValueInput
mut:
	edit ?FieldArgument
}

fn (e CallEvidence) at(slot int) ?ValueInput {
	mut at := slot
	if edit := e.edit {
		if slot == edit.record { return none }
		value := edit.positional or { edit.record }
		if value != edit.record && slot >= value { at++ }
	}
	return e.sources[at] or { none }
}

struct CallInference {
	env    TypeEnvironment
	params &hir.TypeParameters
mut:
	bindings TypeBindings
}

fn CallInference.resolve(binder &BodyBinder, id ReferenceId,
	target BoundDefinition) ?MemberReceiver {
	owner := target.id.owner
	mut unbound := false
	if target.kind == .method {
		receiver := binder.member_receiver(binder.body.reference(id))?
		unbound = receiver is TypeReceiver
	}
	world := binder.world
	index := world.scope(owner.file)?.index
	item := index.item(owner)?
	diverges := item.modifiers.has(.no_return)
	call := Callable{owner, target.arguments, unbound, diverges}
	params := item.parameters?
	explicit := binder.body.applications.get(id)
	if params.names.len == 0 && explicit == none {
		return MemberReceiver(call)
	}
	context := TypeContext.from(index, owner)?
	env := TypeEnvironment{ world: world, context: context, mode: .partial }
	mut inference := CallInference.start(env, params, target.arguments)
	if inputs := explicit {
		actual := binder.type_environment(id)?.arguments(inputs)
		inference.pin(actual)?
	} else {
		inference.infer(binder, id, int(unbound))?
	}
	record := binder.body.effects != none
	args := env.substitute(inference.bindings, params, record)?
	return MemberReceiver(Callable{ ...call, arguments: args })
}

fn CallInference.start(env TypeEnvironment, params &hir.TypeParameters,
	receiver ?&Substitution) CallInference {
	if seed := receiver {
		bindings := TypeBindings{seed.types.clone(), seed.names}
		return CallInference{env, params, bindings}
	}
	types := []?ValueType{len: params.names.len, init: none}
	return CallInference{env, params, TypeBindings{types, params.names}}
}

fn (mut i CallInference) infer(binder &BodyBinder, id ReferenceId,
	start int) ? {
	values := binder.body.call_inputs(id) or { return }
	query := &binder.values
	mut args := CallEvidence{ sources: values }
	if query is &ReceiverQuery && query.focus == ?ReferenceId(id) {
		args.edit = query.edit
	}
	item := i.env.context.item()
	for slot in start .. values.len {
		if binder.world.control.checkpoint(slot) { return none }
		entry := item.formal_at(slot - start) or { break }
		formal := entry.typ or { continue }
		if !i.mentions(formal) { continue }
		source := args.at(slot) or { continue }
		value := binder.instance(source) or { continue }
		i.unify(formal, value)?
	}
}

fn (mut i CallInference) pin(actual []?ValueType) ? {
	if actual.len == 0 { return none }
	declared := i.params.names.len
	mut at := 0
	for slot in 0 .. declared {
		known := i.bindings.types[slot]
		if known != none && actual.len != declared { continue }
		value := actual[at] or { return none }
		if i.bindings.unify(slot, value) == .mismatch { return none }
		at++
	}
	if at != actual.len { return none }
}

fn (i &CallInference) mentions(pattern &TypeHint) bool {
	names := i.bindings.names
	if pattern.qualifier == '' && pattern.name in names { return true }
	for term in pattern.arguments.terms {
		if term.qualifier == '' && term.name in names { return true }
	}
	return false
}

fn (mut i CallInference) unify(pattern &TypeHint, value ValueType) ? {
	head := hir.TypeArgument{pattern.TypeName, pattern.arguments.arity}
	mut roots := []?ValueType{cap: head.arity}
	mut actual := value
	layer := pattern.shape.head()
	if layer in [.array, .fixed_array, .map] {
		actual = i.env.world.representation(value, .receiver)?
	}
	if layer == .array && actual.shape.head() == .fixed_array {
		actual = actual.project(.slice)?
	}
	if layer == .reference && actual.shape.head() != .reference {
		actual = actual.project(.address)?
	}
	fit := i.match_term(head, actual, mut roots)
	if fit !in [.pattern, .exact] { return none }
	nested := i.match_arguments(pattern.arguments, roots)
	if nested !in [.pattern, .exact] { return none }
}

fn (mut i CallInference) match_arguments(pattern &TypeArguments,
	roots []?ValueType) TypeMatch {
	if pattern.arity != roots.len { return .mismatch }
	mut pending := []?ValueType{cap: pattern.terms.len - roots.len}
	mut rank := TypeMatch.exact
	for slot, term in pattern.terms {
		offset := slot - roots.len
		entry := if offset < 0 { roots[slot] } else { pending[offset] }
		end := pending.len + term.arity
		fit := i.match_term(term, entry, mut pending)
		if fit == .mismatch { return .mismatch }
		if fit == .unknown || rank == .exact { rank = fit }
		for pending.len < end { pending << none }
	}
	return rank
}

fn (mut i CallInference) parameter(term hir.TypeArgument) ?int {
	if term.qualifier != '' { return none }
	name := term.name
	slot := i.bindings.names.index(name)
	if slot >= 0 { return slot }
	if i.env.mode != .receiver || term.arity != 0 { return none }
	if name.len != 1 || !name[0].is_capital() { return none }
	file := i.env.world.scope(i.env.context.index.file)?
	if file.lookup(name) != missing_name { return none }
	if file.world.imported(file.module, 'builtin', name) is Definition {
		return none
	}
	if i.bindings.names.len == i.params.names.len {
		i.bindings.names = i.bindings.names.clone()
	}
	i.bindings.names << name
	i.bindings.types << none
	return i.bindings.types.len - 1
}

fn (mut i CallInference) match_term(term hir.TypeArgument, input ?ValueType,
	mut children []?ValueType) TypeMatch {
	value := input or { return .unknown }
	shape := value.shape.strip(term.shape) or { return .mismatch }
	actual := ValueType{ ...value, shape: shape.remainder }
	if slot := i.parameter(term) {
		if term.arity != 0 { return .mismatch }
		if !shape.known { return .unknown }
		return i.bindings.unify(slot, actual)
	}
	if actual.shape.head() != .nominal { return .mismatch }
	expected := i.env.resolve(term.TypeName) or { return .unknown }
	if expected.head != actual.head { return .mismatch }
	if !shape.known { return .unknown }
	if term.arity == 0 { return .exact }
	args := actual.arguments or { return .unknown }
	if term.arity != args.types.len { return .mismatch }
	children << args.types
	return .exact
}
