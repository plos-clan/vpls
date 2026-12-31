module hir

import modules.ast { Invocation, NamePath, Selector }
import modules.syntax { Element }

struct EnumSite {
	scope ScopeId
	name  Element
}

pub struct TypeGuard {
pub:
	subject ReferenceId
	branch  Span
	proof   TestedType
}

pub type TypePattern = TestedType | string

pub struct BranchTest {
pub:
	subject     ReferenceId
	pattern     ?TypePattern
	invert      bool
	alternative ?ScopeId
}

struct GuardRegion {
	branch Span
	other  ?Element
	right  Span
}

fn (r GuardRegion) through(right Element) GuardRegion {
	tail := Span{right.start, int_max(r.right.end, right.end)}
	return GuardRegion{ ...r, right: tail }
}

struct GuardWrite {
	Write
	proof ?&Refinement
}

enum PathUse {
	read
	write
	replace_parent
}

struct BranchExit {
	end  int
	call ?ReferenceId
}

struct Guard {
	GuardRegion
	path   NamePath
	scope  ScopeId
	target ?Element
}

fn (g Guard) access(body &Body, start int) ?(ReferenceId, PathUse) {
	sites := body.reference_sites.ordered
	mut id := sites[start].id
	for slot, member in g.path.members {
		if body.reference(id).kind == .write { return id, .replace_parent }
		next := sites[start + slot + 1] or { return none }
		ref := body.reference(next.id)
		if ref.parent(body)? != id { return none }
		if ref.name != member.borrowed_text() { return none }
		id = next.id
	}
	if body.reference(id).kind == .write { return id, .write }
	return id, .read
}

fn (g Guard) continuation(body &Body) ?BranchExit {
	block := g.other?
	if block.kind != .block { return none }
	end := int_max(block.end, g.branch.end)
	mut tail := block
	for node in block.children() {
		if node.kind == .return_statement { return BranchExit{end, none} }
		if node.kind != .token { tail = node }
	}
	if tail.kind != .expression_statement { return none }
	list := tail.lookup(.expression_list) or { tail }
	expr := list.children().only_node()?.ungroup()?
	call := Invocation.cast(expr)?
	callee := body.reference_sites.at(call.callee.name()?.start)?.id
	return BranchExit{end, callee}
}

const known_present = &Refinement{}

struct Condition {
	node Element
	yes  GuardRegion
	no   GuardRegion
}

fn Condition.from(test Element, then ?Element, other ?Element) ?Condition {
	match test.kind {
		.binary_expression, .group_expression, .type_test_expression {}
		else { return none }
	}
	block := then?
	end := if branch := other { branch.end } else { block.end }
	positive := Span{block.start, block.end}
	negative := Span{block.end, end}
	yes := GuardRegion{positive, other, Span{}}
	no := GuardRegion{negative, block, Span{}}
	return Condition{test, yes, no}
}

fn Condition.loop(node Element) ?Condition {
	if node.kind != .for_statement { return none }
	clause := node.lookup(.condition_clause)?
	list := clause.children().only_node()?
	test := list.children().only_node() or { list }
	return Condition.from(test, node.lookup(.block), none)
}

fn (c Condition) guard(scope ScopeId, mut work []Condition) ?Guard {
	expr := c.node.ungroup()?
	mut parts := expr.children()
	left := parts.node()?
	op := parts.token()?.token
	right := parts.node()?
	if expr.kind == .type_test_expression {
		region := if op == .bang { c.no } else { c.yes }
		return Guard{region, NamePath.access(left)?, scope, right}
	}
	if expr.kind != .binary_expression { return none }
	if op == .logical_and {
		work << Condition{ node: right, yes: c.yes }
		work << Condition{ node: left, yes: c.yes.through(right) }
		return none
	}
	if op == .logical_or {
		work << Condition{ node: right, no: c.no }
		work << Condition{ node: left, no: c.no.through(right) }
		return none
	}
	region := match op {
		.equal { c.no }
		.not_equal { c.yes }
		else { return none }
	}
	mut name, mut literal := left, right
	if left.kind == .literal { name, literal = right, left }
	if literal.kind != .literal { return none }
	literal.after(.kw_none)?
	return Guard{region, NamePath.access(name)?, scope, none}
}

struct GuardFlow {
	Guard
	after ?BranchExit
mut:
	initial &Refinement
	writes  []GuardWrite
}

fn (mut f GuardFlow) enter(range Span, scope ScopeId, body &Body) bool {
	if f.branch.contains(range) || f.right.contains(range) { return true }
	next := f.after or { return false }
	if range.start < next.end { return false }
	if !body.contains(f.scope, scope) { return false }
	if f.initial.call != none { return true }
	call := next.call or { return true }
	f.initial = &Refinement{ ...f.initial, call: call }
	return true
}

fn (mut l BodyLowering) start_choice(node Element, run ValueRun,
	subject ValueInput) {
	result := &BranchResult{
		run:         run
		conditional: node.kind in [.if_expression, .comptime_if]
		hint:        l.enum_context(run, 0)
	}
	l.frames << result
	if result.conditional {
		l.conditional(node, run.scope, result)
		return
	}
	patterns := l.patterns(subject, result)
	l.frames << BodyFrame{patterns, run.scope, node.children()}
}

fn (mut l BodyLowering) branch_body(node ?Element, scope ScopeId,
	result ?&BranchResult) {
	body := node or {
		if mut choice := result { choice.record(InputKind.unknown, l) }
		return
	}
	frame := BodyFrame.region(body, scope)
	if choice := result {
		l.frames << BodyFrame{ ...frame, action: choice }
	} else {
		l.frames << frame
	}
}

fn (mut l BodyLowering) narrow(test ?Condition, scope ScopeId,
	comptime bool) bool {
	mut current := test or { return false }
	start := l.frames.len
	mut work := []Condition{}
	for step := 0; ; step++ {
		if l.control.checkpoint(step) { return false }
		before := work.len
		if guard := current.guard(scope, mut work) { l.guards << guard }
		if step == 0 && work.len == 0 { return false }
		leaf := !comptime && work.len == before
		if leaf { l.frames << BodyFrame.region(current.node, scope) }
		if work.len == 0 { break }
		current = work.pop()
	}
	l.order_frames(start)
	return true
}

fn (mut l BodyLowering) apply(guard Guard, mut body Body) {
	test := body.reference_sites.at(guard.path.root.start) or { return }
	local := body.value_binding(test.id)
	mut initial := known_present
	if target := guard.target {
		proof := l.proof(target, body) or { return }
		at := guard.path.terminal().start
		site := body.reference_sites.at(at) or { return }
		l.required.include(site.id)
		initial = &Refinement{ subject: site.id, proof: proof }
		record := local == none || l.mode == .checked
		if record { body.record_test(site.id, guard.branch, proof) }
	}
	binding := local or { return }
	after := guard.continuation(body)
	if next := after {
		if call := next.call { l.required.include(call) }
	}
	mut flow := GuardFlow{guard, after, initial, []}
	flow.refine(binding, mut body, l)
}

fn (mut l BodyLowering) tested(node Element, body &Body) ?TestedType {
	typ := ShapedType.argument(node)?
	start := typ.head.path.terminal().start
	site := body.reference_sites.at(start)?
	l.required.include(site.id)
	return TestedType{site.id, typ.shape}
}

fn (mut l BodyLowering) proof(node Element, body &Body) ?Narrowing {
	if node.kind != .match_patterns { return l.tested(node, body) }
	if one := node.children().only_node() {
		return l.tested(one.children().only_node()?, body)
	}
	mut choices := TypeChoices{}
	for part in node.children() {
		if part.kind != .match_pattern { continue }
		choices << l.tested(part.children().only_node()?, body)?
	}
	if choices.len == 0 { return none }
	return choices
}

fn (mut b Body) record_test(id ReferenceId, range Span, proof Narrowing) {
	if proof is TestedType { b.bounds << TypeGuard{id, range, proof} }
	if proof !is TypeChoices { return }
	for typ in proof { b.bounds << TypeGuard{id, range, typ} }
}

fn (mut flow GuardFlow) refine(local LocalId, mut body Body,
	l &BodyLowering) {
	guard := flow.Guard
	after := flow.after
	name := body.local(local).name
	sites := body.reference_sites.ordered
	mut begin := guard.branch.start
	if guard.right.end > 0 { begin = guard.right.start }
	start := NameSite.first_at(sites, begin)
	end := int_max(guard.branch.end, guard.right.end)
	for slot in start .. sites.len {
		if l.control.checkpoint(slot - start) { return }
		site := sites[slot]
		range := site.selection
		if range.start >= end && after == none { break }
		ref := body.reference(site.id)
		if ref.name != name { continue }
		if !flow.enter(range, ref.scope, body) { continue }
		if body.resolve(site.id) != ?LocalId(local) { continue }
		flow.apply(slot, l, mut body) or { break }
	}
}

fn (mut f GuardFlow) apply(slot int, lower &BodyLowering,
	mut body Body) ? {
	target, access := f.access(body, slot) or { return }
	if access == .read {
		at := body.reference_sites.ordered[slot].selection.start
		proof := f.proof(body, target, at)
		use := body.references[target.index]
		body.references[target.index] = use.refined(proof)
		return
	}
	check := lower.writes[target.index] or { return none }
	write := check.expected.source as Write
	option := f.target == none && access == .write
	value := check.actual
	if !option || value !is ValueOrigin {
		f.writes << GuardWrite{write, none}
		return
	}
	proof := &Refinement{ proof: value as ValueOrigin }
	f.writes << GuardWrite{write, proof}
}

fn (f &GuardFlow) proof(b &Body, id ReferenceId, at int) ?&Refinement {
	sources := b.reaching(f.writes, id, at)
	if sources.choices.len == 0 {
		slot := sources.definite or { return f.initial }
		return f.writes[slot].proof
	}
	if sources.choices.len > 1 || sources.definite != none { return none }
	write := f.writes[sources.choices[0]]
	branch := f.after?
	if at < branch.end || write.end > branch.end { return none }
	scope := b.reference(write.target).scope
	if b.scopes[scope.index].parent != f.scope { return none }
	proof := write.proof?
	return &Refinement{ ...proof, call: branch.call }
}

fn (mut l BodyLowering) conditional(node Element, scope ScopeId,
	result ?&BranchResult) {
	mut branches := node.children()
	condition := branches.node() or {
		l.branch_body(none, scope, result)
		return
	}
	comptime := node.kind == .comptime_if
	checking := comptime && l.mode == .diagnostics
	if checking && !condition.contains(.type_test_expression) {
		l.branch_body(none, scope, result)
		return
	}
	kind := if comptime { syntax.Kind.comptime_block } else { .block }
	block := branches.seek(kind)
	other := branches.node()
	guarded := condition.kind == .guard_expression
	positive := l.scope(scope)
	negative := if other == none {
		scope
	} else if guarded {
		l.error_scope(scope)
	} else {
		l.scope(scope)
	}
	alternative := if other == none { ?ScopeId(none) } else { negative }
	l.fork(positive, alternative)
	l.branch_body(other, negative, result)
	l.branch_body(block, positive, result)
	test := Condition.from(condition, block, other)
	split := l.narrow(test, scope, comptime)
	if !comptime {
		if split { return }
		origin := if guarded { positive } else { scope }
		l.frames << BodyFrame.region(condition, origin)
		return
	}
	if l.mode != .checked || result != none {
		l.type_tests(condition, scope)
		return
	}
	l.comptime_branch(condition, scope, positive, alternative) or {
		l.type_tests(condition, scope)
	}
}

fn (mut l BodyLowering) comptime_branch(test Element, scope ScopeId,
	yes ScopeId, alternative ?ScopeId) ? {
	node := test.ungroup()?
	typed := node.kind == .type_test_expression
	negated := node.kind == .prefix_expression
	mut parts := node.children()
	if negated && parts.token()?.token != .bang { return none }
	left := if typed || negated { parts.node()? } else { node }
	path := NamePath.access(left)?
	if !typed && path.members.len == 0 { return none }
	invert := if typed { parts.token()?.token == .bang } else { negated }
	mut pattern := ?TypePattern(none)
	if typed { pattern = l.type_pattern(parts.node()?, scope)? }
	subject := l.path(path, scope, .value)
	l.required.include(subject)
	branch := BranchTest{subject, pattern, invert, alternative}
	use := ReferenceUse{ slot: l.operations.len, kind: .comptime_branch }
	l.references << Reference{use, unnamed, yes}
	l.operations << branch
}

fn (mut l BodyLowering) type_pattern(node Element,
	scope ScopeId) ?TypePattern {
	text := node.borrowed_text()
	if text.starts_with('$') { return text.trim_space_right() }
	typ := ShapedType.argument(node)?
	id := l.nominal(typ.head, scope, .type_name)
	l.required.include(id)
	return TestedType{id, typ.shape}
}

@[heap]
struct BranchResult {
	run         ValueRun
	conditional bool
mut:
	first ?ValueInput
	rest  []ValueInput
	hint  ?EnumContext
	bare  []EnumSite
}

fn (mut result BranchResult) yield_value(tail Element, scope ScopeId,
	mut lowering BodyLowering) {
	match tail.kind {
		.if_expression, .comptime_if {
			lowering.conditional(tail, scope, &result)
			return
		}
		.return_statement, .goto_statement, .break_statement,
		.continue_statement {
			result.record(ValueOrigin{ root: Never{} }, lowering)
			lowering.visit(tail, scope, .value)
			return
		}
		.expression_statement {}
		else {
			result.record(InputKind.unknown, lowering)
			lowering.visit(tail, scope, .value)
			return
		}
	}
	list := tail.lookup(.expression_list) or { tail }
	expr := list.children().only_node() or { list }
	if result.conditional && result.hint == none {
		if name := Selector.implicit(expr) {
			result.bare << EnumSite{scope, name}
			return
		}
	}
	if value := lowering.atom(expr, scope, .value) {
		result.record(value, lowering)
		return
	}
	lowering.value(expr, scope, sink: &result)
}

fn (mut r BranchResult) record(value ValueInput, lowering &BodyLowering) {
	first := r.first or {
		r.first = value
		return
	}
	if first is InputKind && first != .contextual { return }
	if value is ValueOrigin && value.root is Never { return }
	concrete := first is ValueOrigin && first.root !is Never
	if !concrete {
		r.first = value
		r.rest.clear()
		return
	}
	if value is ValueOrigin {
		last := r.rest[r.rest.len - 1] or { first }
		if !lowering.same_witness(last, value) { r.rest << value }
		return
	}
	if value as InputKind == .contextual { return }
	r.first = value
	r.rest.clear()
}

fn (mut result BranchResult) merge(mut lowering BodyLowering) ValueInput {
	first := result.first or { return InputKind.unknown }
	if first !is ValueOrigin { return first }
	if result.rest.len == 0 && first.plain() { return first }
	start := lowering.evidence.len
	lowering.evidence << first
	lowering.evidence << result.rest
	range := Span{start, lowering.evidence.len}
	formula := Formula{Operator.choice, range}
	value := lowering.formula(formula, result.run.scope)
	result.first = value
	result.rest.clear()
	return value
}

fn (mut r BranchResult) context(mut lowering BodyLowering) ?EnumContext {
	if hint := r.hint { return hint }
	seed := r.merge(mut lowering)
	if seed !is ValueOrigin { return none }
	if seed.root is Never { return none }
	r.hint = EnumContext{ source: TypeSource(seed) }
	return r.hint
}

fn (mut result BranchResult) finish(mut lowering BodyLowering) ?ValueInput {
	if result.bare.len == 0 { return result.merge(mut lowering) }
	hint := result.context(mut lowering) or {
		return ValueInput(InputKind.unknown)
	}
	mut seen := ?map[string]bool(none)
	if result.bare.len > 1 { seen = map[string]bool{} }
	for i, site in result.bare {
		if lowering.control.checkpoint(i) { return none }
		value := hint.member(site.name, site.scope, mut lowering)
		if seen != none {
			name := site.name.borrowed_text()
			if name in seen { continue }
			seen[name] = true
		}
		result.record(value, lowering)
	}
	return result.merge(mut lowering)
}
