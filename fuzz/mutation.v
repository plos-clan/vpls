module main

import hash
import modules.lexer { Scanner, Token }
import os
import rand
import strings

struct Mutation {
	check  fn () ! @[required]
	suites Suite
}

const mutations = [
	Mutation{Campaign.protocol_packet, .all | .protocol},
	Mutation{Campaign.text_edits, .all | .text},
	Mutation{Campaign.lex_source, .all},
	Mutation{Campaign.expression, .all},
	Mutation{Campaign.recovery_sequence, .all},
	Mutation{Campaign.diagnostic_edits, .all},
	Mutation{Campaign.document_symbols, .all},
	Mutation{Campaign.typed_views, .all},
	Mutation{Campaign.selection_ranges, .all},
	Mutation{Campaign.folding_ranges, .all},
	Mutation{Campaign.declaration_items, .all | .items},
	Mutation{Campaign.module_resolution, .all},
	Mutation{Campaign.type_references, .all | .types},
	Mutation{Campaign.type_bindings, .all | .types},
	Mutation{Campaign.type_contexts, .all | .types},
	Mutation{Campaign.signatures, .all | .types},
	Mutation{Campaign.type_hits, .all | .types},
	Mutation{TypeSourceSample.run, .all | .types},
	Mutation{DefinitionSample.run, .all},
	Mutation{Campaign.project_revisions, .all},
	Mutation{Campaign.dependency_revisions, .all},
	Mutation{Campaign.member_memberships, .all},
	Mutation{ReferenceSample.run, .all},
	Mutation{Campaign.hovers, .all},
	Mutation{Campaign.semantic_tokens, .all},
	Mutation{SignatureModel.run, .all},
	Mutation{Campaign.type_definitions, .all},
	Mutation{Campaign.interface_implementations, .all},
	Mutation{Campaign.generic_dispatch, .all | .semantic | .types},
	Mutation{Campaign.match_members, .all | .semantic | .types},
	Mutation{Campaign.implicit_calls, .all | .semantic | .types},
	Mutation{Campaign.foreign_calls, .all | .semantic | .types},
	Mutation{Campaign.contracts, .all | .semantic | .types},
	Mutation{Campaign.test_contracts, .all | .semantic | .types},
	Mutation{Campaign.field_contracts, .all | .semantic | .types},
	Mutation{Campaign.contract_lenses, .all | .semantic | .types},
	Mutation{Campaign.interface_labels, .all | .semantic | .types},
	Mutation{Campaign.module_tests, .all | .semantic | .types},
	Mutation{Campaign.shadowed_imports, .all | .semantic | .types},
	Mutation{Campaign.generic_hierarchy, .all | .semantic | .types},
	Mutation{Campaign.test_specializations, .all | .semantic | .types},
	Mutation{Campaign.test_edits, .all | .semantic | .types},
	Mutation{Campaign.detached_providers, .all | .semantic | .types},
	Mutation{Campaign.receiver_values, .all | .semantic | .types},
	Mutation{Campaign.receiver_edits, .all | .semantic | .types},
	Mutation{Campaign.external_type_definitions, .all},
	Mutation{Campaign.workspace_symbols, .all},
	Mutation{Campaign.local_rename, .all},
	Mutation{Campaign.local_completion, .all},
	Mutation{Campaign.workspaces, .all},
	Mutation{Campaign.discovery, .all},
	Mutation{Campaign.workspace_capture, .all},
	Mutation{Campaign.import_contexts, .all},
	Mutation{BodySample.run, .all},
	Mutation{BodyNameSample.run, .all},
	Mutation{RegionSample.run, .all},
]

const lifecycle_interval = 128

struct Campaign {
	iterations int
	seed       u32
}

fn (c Campaign) run(suite Suite, corpus string) ! {
	cases := mutations.filter(it.suites.has(suite))
	semantic := suite in [.all, .semantic]
	mut parses := ReparseSearch{}
	mut workspace := WorkspaceSearch{}
	mut projects := SemanticSearch{}
	if semantic { projects.coverage = ExecutionCoverage.new()! }
	persistent := suite == .semantic && corpus != ''
	path := os.join_path(corpus, 'semantic.json')
	build := if persistent {
		hash.sum64(os.read_bytes(os.executable())!, 0)
	} else {
		u64(0)
	}
	mut archive := ProjectCorpus{
		path:   path
		build:  build
		search: &projects
	}
	if persistent { archive.restore()! }
	restored := projects.seeds.len
	reparse := suite in [.all, .reparse]
	if reparse {
		rand.seed([c.seed, c.seed >> 16])
		parses.load(corpus)!
	}
	generated := if suite == .all { syntax_generators.len } else { 0 }
	per_round := cases.len + int(semantic) + int(reparse) + generated
	mut checks := i64(0)
	println('iterations=${c.iterations}; seed=${c.seed}')
	for round in 0 .. c.iterations {
		seed := c.seed + u32(round)
		if semantic { projects.exercise(seed)! }
		if reparse { parses.exercise(seed)! }
		periodic := suite == .all && round % lifecycle_interval == 0
		lifecycle := periodic || suite == .workspace_lifecycle
		if lifecycle { workspace.exercise(seed)! }
		rand.seed([seed, seed >> 16])
		if suite == .all { parses.grammar.generate()! }
		for mutation in cases { mutation.check()! }
		checks += per_round + int(lifecycle)
		done := round + 1
		if done % 10000 != 0 { continue }
		checkpoint := persistent && done < c.iterations
		if checkpoint { archive.save()! }
		println('completed=${done}')
	}
	if persistent { archive.save()! }
	println('${c.iterations} iterations passed; checks=${checks}')
	if semantic {
		counts := 'fresh projects=${projects.fresh}; restored=${restored}'
		mut covered := 0
		for seed in projects.seeds { covered += seed.features.len }
		println('semantic paths=${projects.seeds.len}; ${counts}')
		println('semantic buckets=${covered}; counters=${execution_size}')
	}
	if reparse { println('reparse transitions=${parses.seeds.len}') }
	if workspace.seeds.len > 0 {
		println('workspace transitions=${workspace.seeds.len}')
	}
}

fn Campaign.mutate(source string) !string {
	if rand.intn(2)! == 0 {
		if changed := Campaign.substitute_name(source) { return changed }
	}
	mut bytes := source.bytes()
	Campaign.mutate_bytes(mut bytes)!
	return bytes.bytestr()
}

fn Campaign.substitute_name(source string) ?string {
	mut scan := Scanner{ source: source }
	mut pair := [2]Token{}
	mut count := 0
	for token in scan {
		if token.kind != .identifier { continue }
		mut slot := count
		count++
		if count > pair.len { slot = rand.intn(count) or { return none } }
		if slot < pair.len { pair[slot] = token }
	}
	if count < pair.len { return none }
	from, to := pair[0], pair[1]
	word := source.substr_unsafe(to.start, to.end)
	if source.substr_unsafe(from.start, from.end) == word { return none }
	mut result := strings.new_builder(source.len + word.len)
	result.write_string(source.substr_unsafe(0, from.start))
	result.write_string(word)
	result.write_string(source.substr_unsafe(from.end, source.len))
	return result.str()
}

fn Campaign.mutate_bytes(mut bytes []u8) ! {
	index := rand.intn(bytes.len + 1)!
	if index == bytes.len {
		bytes << u8(rand.u32())
		return
	}
	match rand.intn(4)! {
		0 { bytes[index] = u8(rand.u32()) }
		1 { bytes.delete(index) }
		2 { bytes.insert(index, u8(rand.u32())) }
		else { bytes.trim(index) }
	}
}
