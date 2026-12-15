module parser

import modules.lexer { Lexed }
import modules.testkit.syntax as syntaxkit { Shape, SyntaxModel }

fn test_nested_rules_restore_outer_expression_boundaries() {
	sources := [
		'fn f() { for x in values.filter(it in allowed) {} }',
		'fn f() { for x in (a in b) {} }',
		'if predicate(Item{value: 1}) { use() }',
		'Item{value: f(1 +\n2), type: 3}',
		'match value { []Box[int] {} else {} }',
		'sql db { select from Item where id in f(1, 2) limit 3 }',
	]
	for source in sources {
		entry := if source.starts_with('fn ') {
			EntryPoint.file
		} else {
			EntryPoint.expression
		}
		model := SyntaxModel{ input: Lexed.new(source), entry: entry }
		parsed := model.check()!
		assert parsed.diagnostics.len == 0, source
	}
}

fn test_deep_postfix_chain_returns_without_host_recursion() {
	depth := 20000
	source := 'value' + '!'.repeat(depth)
	model := SyntaxModel{ input: Lexed.new(source) }
	parsed := model.check()!
	assert parsed.diagnostics.len == 0
	shape := Shape.new(parsed.tree, [])
	assert shape.kinds.filter(it == .postfix_expression).len == depth
}

fn test_mixed_continuations_survive_growth_and_incomplete_unwind() {
	depth := 3000
	opening := 'f([Box{value: ('
	closing := ')}])'
	prefix := opening.repeat(depth)
	sources := [prefix + 'value' + closing.repeat(depth), prefix + 'value']
	for index, source in sources {
		model := SyntaxModel{ input: Lexed.new(source) }
		parsed := model.check()!
		assert (parsed.diagnostics.len == 0) == (index == 0)
		shape := Shape.new(parsed.tree, [])
		assert shape.kinds.filter(it == .call_expression).len == depth
		assert shape.kinds.filter(it == .array_literal).len == depth
		assert shape.kinds.filter(it == .struct_expression).len == depth
		assert shape.kinds.filter(it == .group_expression).len == depth
	}
}

fn test_recovery_lists_preserve_following_declarations() {
	prefixes := [
		'fn broken() { f(value, ',
		'fn broken() { value := Item{value: ',
		'fn broken() { match value { 1 { ',
		'fn broken() { select { value := <-channel { ',
		'fn broken() { $if debug { ',
		'fn broken() { asm amd64 { mov rax, (',
	]
	for prefix in prefixes {
		source := prefix + '\nfn after() {}'
		model := SyntaxModel{ input: Lexed.new(source), entry: .file }
		parsed := model.check()!
		assert parsed.diagnostics.len > 0, source
		shape := Shape.new(parsed.tree, [.function_declaration])
		functions := shape.texts[.function_declaration]
		assert functions.last() == 'fn after() {}', source
	}
}

fn test_short_recovery_sequences_have_bounded_control_flow() {
	tokens := [
		'x',
		'fn',
		'struct',
		'type',
		'mut',
		'else',
		'$',
		'(',
		')',
		'[',
		']',
		'{',
		'}',
		',',
		':',
		';',
	]!
	count := tokens.len
	for value in 0 .. count * count * count {
		first := tokens[value % count]
		second := tokens[value / count % count]
		third := tokens[value / count / count]
		input := Lexed.new('${first} ${second} ${third}')
		$for variant in EntryPoint.values {
			EntryPoint(variant.value).check_recovery(input)
		}
	}
}

fn (entry EntryPoint) check_recovery(input &Lexed) {
	mut p := Parser{ entry: entry }
	p.reset(input, .record)
	_, mut next := p.begin()
	mut steps := 0
	limit := (input.kinds.len + 1) * 64
	for next !is Finished {
		assert steps < limit, '${entry}: ${input.source}'
		cursor := p.cursor
		next = next.execute(mut p)
		assert p.cursor >= cursor
		steps++
	}
	assert p.pending.len == 0
}
