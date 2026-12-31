module hir

import modules.ast { MatchInputs, Selector, VariantPattern }
import modules.syntax { Element }

struct Patterns {
	use    ReferenceUse
	result ?&BranchResult
	join   int
}

fn (patterns Patterns) visit(node Element, scope ScopeId,
	mut state BodyLowering) {
	if node.kind == .match_branch {
		patterns.arm(node, state.scope(scope), mut state)
		return
	}
	if node.kind == .match_patterns {
		state.frames << BodyFrame{patterns, scope, node.children()}
		return
	}
	if token := Selector.implicit(node) {
		state.path_part(token, scope, patterns.use)
		return
	}
	state.visit(node, scope, .value)
}

fn (patterns Patterns) arm(node Element, scope ScopeId,
	mut state BodyLowering) {
	mut join := &state.joins[patterns.join]
	if join.paths == 0 { join.first = scope }
	join.paths++
	join.last = scope
	state.scopes[scope.index].join = patterns.join
	state.branch_body(node.lookup(.block), scope, patterns.result)
	head := node.lookup(.match_patterns) or { return }
	arm := VariantPattern.cast(head) or {
		state.frames << BodyFrame{patterns, scope, head.children()}
		return
	}
	owner := state.nominal(arm.owner, scope, .type_name)
	variant := state.direct_member(owner, .callee, .reference)
	id := state.path_part(arm.name, scope, variant)
	use := patterns.use
	if use.source != .none { state.patterns.append(id, use) }
	binding := state.binding(arm.binding, .pattern, scope) or { return }
	origin := ValueOrigin{ root: id }
	state.local_type(binding, state.project(origin, .payload))
}

fn (mut l BodyLowering) match_inputs(node Element,
	scope ScopeId) ?MatchInputs {
	inputs := MatchInputs.cast(node)?
	if node.kind != .match_expression { return inputs }
	path := ast.NamePath.access(inputs.subject) or { return inputs }
	for arm in inputs.pattern.children() {
		if arm.kind != .match_branch { continue }
		list := arm.lookup(.match_patterns) or { continue }
		block := arm.lookup(.block) or { continue }
		branch := Span{block.start, block.end}
		region := GuardRegion{ branch: branch }
		l.guards << Guard{region, path, scope, list}
	}
	return inputs
}

fn (mut l BodyLowering) match_subject(node Element, scope ScopeId) {
	inputs := l.match_inputs(node, scope) or {
		l.children(node, scope, .value)
		return
	}
	l.value(inputs.subject, scope, sink: inputs.patterns())
}

fn (mut l BodyLowering) patterns(subject ValueInput,
	result ?&BranchResult) Patterns {
	mut use := ReferenceUse{ kind: .pattern }
	if subject is ValueOrigin { use = l.member(.pattern, source: subject) }
	l.joins << Join{}
	return Patterns{use, result, l.joins.len - 1}
}
