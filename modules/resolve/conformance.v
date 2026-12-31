module resolve

import modules.hir { ItemId }
import modules.vfs { FileId }
import modules.sequence { sort_unique }

struct ContractPair {
	provider    ItemId
	requirement ItemId
	args        ?&Substitution
}

type ContractPairs = []ContractPair

fn (mut p ContractPairs) record(req &Requirement, impl BoundDefinition) {
	if req.kind != .method { return }
	target := req.context.index.id(req.context.slot)
	p << ContractPair{impl.id.owner, target, impl.arguments}
}

fn (mut pairs ContractPairs) verify(contract &InterfaceContract,
	owner ItemId, actual ValueType) ? {
	pairs.clear()
	found := contract.verify(actual, mut pairs)?
	pairs << ContractPair{found, owner, none}
}

struct BoundProofs {
mut:
	uses []&Conformance
}

struct Conformance {
	expected ValueType
	actual   ValueType
	pairs    ContractPairs
}

fn (w &World) concrete(value ValueType) ?ValueType {
	head := value.nominal()?
	if head.kind == .interface_type { return none }
	alias := head.kind == .alias
	if alias && w.interface_type(value) != none { return none }
	if value.shape.dereferenced().head() != .nominal { return none }
	return ValueType{ ...value, shape: hir.nominal_shape }
}

fn (c &InterfaceContract) prove(expected ValueType,
	actual ValueType) ?&Conformance {
	mut pairs := ContractPairs{}
	pairs.verify(c, expected.nominal()?.owner, actual)?
	return &Conformance{expected, actual, pairs}
}

fn (c &Conformance) matches(expected ValueType, actual ValueType) bool {
	return c.expected.same(expected) && c.actual.same(actual)
}

struct ContractResolver {
	world &World
mut:
	proofs Buckets[u64, &Conformance]
}

fn (mut r ContractResolver) verify(expected ValueType,
	actual ValueType) ?&Conformance {
	key := actual.key(expected.key(0))
	rows := r.proofs[key] or { []&Conformance{} }
	for known in rows {
		if known.matches(expected, actual) { return known }
	}
	owner := expected.nominal()?.owner
	contract := r.world.contract(owner, expected.arguments)?
	result := contract.prove(expected, actual)?
	r.proofs.add(key, result)
	return result
}

fn (mut r ContractResolver) method(c Callable, value ValueType) ?Callable {
	index := r.world.scope(c.owner.file)?.index
	item := index.item(c.owner)?
	if item.kind != .interface_method { return c }
	head := Nominal{index.id(item.parent), .interface_type}
	spec := ValueType{head, hir.nominal_shape, c.arguments}
	proof := r.verify(spec, value)?
	for pair in proof.pairs {
		if pair.requirement != c.owner { continue }
		return Callable{ ...c, owner: pair.provider, arguments: pair.args }
	}
	return none
}

struct Conformances {
mut:
	interfaces Relations[hir.Generation, hir.ItemId]
	providers  Relations[hir.Generation, hir.ItemId]
}

fn (mut c Conformances) record(pair ContractPair) {
	source := pair.provider
	target := pair.requirement
	c.interfaces.record(source.Generation, source.ordinal, target)
	c.providers.record(target.Generation, target.ordinal, source)
}

pub struct Implementations {
	declared Relations[hir.Generation, hir.ItemId]
pub:
	generic bool
}

pub fn (set &Implementations) cache_cost() uint {
	return sizeof(Implementations) + set.declared.cost()
}

pub fn (set &Implementations) targets(id ItemId,
	active ?&FileDispatch) []ItemId {
	known := set.declared.related(id.Generation, id.ordinal)
	index := active or { return known }
	more := index.providers[id.ordinal] or { return known }
	mut targets := known.clone()
	targets << more
	sort_unique[ItemId](mut targets)
	return targets
}

pub struct ProviderQuery {
pub:
	owner ItemId @[required]
mut:
	indexed map[FileId]bool
	found   Relations[hir.Generation, hir.ItemId]
	generic bool
}

pub fn (mut q ProviderQuery) finish() Implementations {
	for _, mut row in q.found {
		for _, mut ids in row { sort_unique[ItemId](mut ids) }
	}
	return Implementations{q.found.move(), q.generic}
}

pub fn (mut q ProviderQuery) collect(world &World, test ?FileId) ! {
	spec := world.item(q.owner) or { return }
	params := spec.parameters or { return }
	contract := world.contract(q.owner, none) or { return }
	catalog := q.catalog(world, test)!
	candidates := catalog.candidates(contract)
	if candidates.generic || params.names.len > 0 { q.generic = true }
	mut pairs := ContractPairs{}
	for slot in candidates.slots {
		world.control.poll(0)!
		actual := catalog.concrete[slot]
		pairs.verify(contract, q.owner, actual) or { continue }
		q.include(pairs)
	}
	world.control.poll(0)!
}

fn (mut q ProviderQuery) include(pairs ContractPairs) {
	for p in pairs {
		id := p.requirement
		q.found.record(id.Generation, id.ordinal, p.provider)
	}
}

fn (mut q ProviderQuery) catalog(world &World,
	test ?FileId) !&TypeCatalog {
	id := test or {
		for file in world.ids { q.indexed[file] = true }
		return TypeCatalog.load(world)
	}
	mut catalog := &TypeCatalog{}
	module_id := world.slots[id].module
	for file in world.ids {
		same := world.slots[file].module == module_id
		if !same && file in q.indexed { continue }
		source := world.scope(file) or { continue }
		catalog.index(source)!
	}
	return catalog
}
