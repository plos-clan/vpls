module main

import os

struct Contract {
	source     string
	diagnostic string
}

fn check_contracts(header string, cases []Contract, flags []string) ! {
	directory := @VMODROOT + '/build/type_contracts_${os.getpid()}'
	os.mkdir_all(directory)!
	defer { os.rmdir_all(directory) or { panic(err) } }
	probe := directory + '/contract.v'
	mut command := [@VEXE, '-nocache']
	command << flags
	command << ['-o', directory + '/contract', probe]
	ending := '}\nfn main() { println(voidptr(contract)) }'
	for case in cases {
		os.write_file(probe, [header, case.source, ending].join('\n'))!
		result := os.exec(command)
		assert (result.exit_code == 0) == (case.diagnostic == ''), result.output
		if case.diagnostic == '' { continue }
		lines := result.output.split_into_lines()
		errors := lines.filter(it.contains(': error:'))
		messages := errors.map(it.all_after(': error:').to_lower())
		expected := case.diagnostic.to_lower()
		assert messages.any(it.contains(expected)), result.output
	}
}

fn test_body_handles_and_semantic_inputs_are_not_interchangeable() {
	header := [
		'module main',
		'import modules.ast {',
		'NamePath,',
		'NominalHead,',
		'Selector,',
		'StaticMethod,',
		'}',
		'import modules.hir { Body, LocalId, ReferenceId, ScopeId,',
		'ValueOrigin, TypeShape, MethodHint,',
		'NameSite, LocalSource }',
		'import modules.resolve { SourceBindings }',
		'fn contract(body &Body, local LocalId, reference ReferenceId,',
		'scope ScopeId, source Body,',
		'bound SourceBindings) {',
	].join('\n')
	valid := [
		'_ = body.local(local)',
		'_ = reference.index',
		'_ = hir.ValueRoot(reference)',
		'_ = hir.ValueRoot(hir.Literal.integer)',
		'_ = body.resolve(reference)',
		'_ = bound.names.len()',
		'_ = bound.names',
		'_ = bound.names.at(0)',
		'_ = NameSite[LocalId]{id: local, selection: hir.Span{}}',
	].join('\n')
	cases := [
		Contract{valid, ''},
		Contract{'_ = body.local(reference)', 'LocalId'},
		Contract{'_ = body.local(0)', 'LocalId'},
		Contract{'_ = body.reference(local)', 'ReferenceId'},
		Contract{'_ = body.contains(local, scope)', 'ScopeId'},
		Contract{'_ = body.definition_at(reference)', 'int'},
		Contract{'_ = LocalId{}', 'must be initialized'},
		Contract{'_ = ReferenceId{ index: 0 }', 'noinit'},
		Contract{'_ = Body{}', 'must be initialized'},
		Contract{'_ = LocalSource{}', 'must be initialized'},
		Contract{'_ = body.names', 'not public'},
		Contract{'_ = source.local_sites.selection(reference)', 'LocalId'},
		Contract{'body.locals[0].name = "other"', 'immutable'},
		Contract{'_ = body.types.get(reference)', 'LocalId'},
		Contract{'_ = body.types.entries', 'not public'},
		Contract{'_ = source.local_sites.selection(local).start', 'Option'},
		Contract{'_ = NamePath{}', 'must be initialized'},
		Contract{'_ = NominalHead{}', 'must be initialized'},
		Contract{'_ = ValueOrigin{}', 'must be initialized'},
		Contract{'_ = ValueOrigin{root: local}', 'ValueRoot'},
		Contract{'_ = NameSite[LocalId]{id: local}', 'must be initialized'},
		Contract{'_ = Selector{}', 'must be initialized'},
		Contract{'_ = body.annotation(local)', 'ReferenceId'},
		Contract{'_ = body.projections', 'not public'},
		Contract{'_ = TypeShape{}', 'must be initialized'},
		Contract{'_ = body.annotation(reference).layers', 'not public'},
		Contract{'_ = StaticMethod{}', 'must be initialized'},
		Contract{'_ = MethodHint{}', 'must be initialized'},
	]
	check_contracts(header, cases, ['-check'])!
}

fn test_project_sources_and_membership_have_distinct_types() {
	header := [
		'module main',
		'import modules.analysis { Project, Source, Symbol }',
		'import modules.project { Membership, Module }',
		'import modules.hir { Registry, Occurrence }',
		'import modules.vfs { FileId, Store, View }',
		'fn contract(source Source, view View,',
		'mut registry Registry, mut store Store) ! {',
	].join('\n')
	valid := [
		'mut input := analysis.Files.new(&store)',
		'_ = input.source(view)!',
		'm := Module[Source]{"app", [source]}',
		'p := Project.new(view.revision, [m], none)!',
		'_ = Project.new(view.revision, [m], p)!',
		'_ = p.definition(view.id, 0)',
		'_ = p.type_definition(view.id, 0)',
		'refs := p.references(view.id, 0)',
		'mut editable := refs.items.clone()',
		'editable << Occurrence{}',
		'mut cache := analysis.Files.new(&vfs.Store{})',
		'outline := cache.symbols(view, .full)!',
		'mut symbols := outline.items.clone()',
		'symbols << Symbol{}',
		'_ = source.view',
		'_ = source.index()',
		'member := project.empty_membership',
		'_ = view.id in member.owners',
	].join('\n')
	change_owner := 'mut m := project.empty_membership\n' +
		'm.owners[view.id] = m.owners[view.id]'
	references := 'p := Project.new(0, []Module[Source]{}, none)!\n' +
		'mut refs := p.references(view.id, 0)\n'
	outline := 'mut cache := analysis.Files.new(&vfs.Store{})\n' +
		'mut outline := cache.symbols(view, .full)!\n'

	raw := '_ = Project.new(0, [Module[FileId]{"app", [view.id]}], none)!'
	ref_alias := references + 'mut items := refs.items\n' +
		'items[0] = Occurrence{}'
	outline_alias := outline + 'mut items := outline.items\n' +
		'items[0] = Symbol{}'
	cache := 'p := Project.new(0, []Module[Source]{}, none)!\n' +
		'_ = p.world'
	mutate_index := 'mut index := source.index()\n' +
		'index.surface = source.index().surface'
	wrong_ids := 'm := [Module[Source]{"x", [source]}]\n' +
		'_ = Membership.load(mut store, m)!'
	cases := [
		Contract{valid, ''},
		Contract{references + 'refs.items[0] = Occurrence{}', 'immutable'},
		Contract{ref_alias, 'clone'},
		Contract{outline + 'outline.items[0] = Symbol{}', 'immutable'},
		Contract{outline_alias, 'clone'},
		Contract{'_ = vfs.View{}', 'must be initialized'},
		Contract{'registry.file = view.id', 'immutable'},
		Contract{raw, 'Source'},
		Contract{mutate_index, 'immutable'},
		Contract{'mut copy := source\ncopy.view = view', 'immutable'},
		Contract{'_ = source.queries', 'not public'},
		Contract{'_ = Source{view: view}', '@[noinit]'},
		Contract{cache, 'not public'},
		Contract{'_ = project.BuildConfig{}', 'must be initialized'},
		Contract{'_ = project.Workspace{}', 'must be initialized'},
		Contract{'_ = project.Membership{}', 'must be initialized'},
		Contract{'_ = project.ResolvedModule{}', '@[noinit]'},
		Contract{'_ = project.ModuleScope{}', '@[noinit]'},
		Contract{change_owner, 'immutable'},
		Contract{wrong_ids, 'Workspace'},
	]
	check_contracts(header, cases, ['-check'])!
}

fn test_type_binding_targets_and_reference_handles_are_not_interchangeable() {
	header := [
		'module main',
		'import modules.ast { Function, Parameter, TypeRef }',
		'import modules.hir { ',
		'Item, TypeParameters, HeaderRefs, Region, HeaderFragment',
		', DefinitionLink, DefinitionTarget }',
		'import modules.resolve { ',
		'SourceBindings, World',
		' }',
		'fn contract(mut b SourceBindings, item Item,',
		'function Function,',
		'syntax TypeRef, parameter_view Parameter, source Region,',
		'fragment HeaderFragment, world &World) ! {',
	].join('\n')
	valid := [
		'_ = HeaderRefs.lower(function)',
		'_ = HeaderRefs.lower(syntax)',
		'_ = b.definition_at(0)',
		'_ = source.fragments',
		'_ = world.bind_source(source)!',
		'if parameters := item.parameters {',
		'  _ = parameters.names.len',
		'  _ = parameters.names[0]',
		'  mut copied := parameters.names.clone()',
		'  copied.clear()',
		'}',
	].join('\n')
	storage := [
		'list := item.parameters or { return }',
		'list.names[0] = list.names[0]',
	].join('\n')
	type_names := [
		'mut refs := fragment.references',
		'refs.sites[0].id = "other"',
	].join('\n')
	parameter_alias := [
		'list := item.parameters or { return }',
		'mut names := list.names',
		'names.clear()',
	].join('\n')
	type_alias := [
		'mut names := fragment.references.sites',
		'names.clear()',
	].join('\n')
	fragment_mutation := [
		'mut view := source',
		'view.fragments[0] = view.fragments[0]',
	].join('\n')
	element_write := 'b.names.values[0] = b.names.values[0]'
	window := 'mut sites := b.names.within(hir.Span{})'
	cases := [
		Contract{valid, ''},
		Contract{storage, 'immutable'},
		Contract{'_ = item.parameters.names[0]', 'Option'},
		Contract{'_ = HeaderRefs.lower(syntax.syntax)', 'hir.HeaderSource'},
		Contract{'_ = HeaderRefs.lower(parameter_view)', 'hir.HeaderSource'},
		Contract{'b.names.clear()', 'unknown method'},
		Contract{'mut entries := b.names\nentries[0] = entries[0]', 'index'},
		Contract{element_write, 'not public'},
		Contract{window + '\nsites[0] = sites[0]', 'index'},
		Contract{'_ = hir.DefinitionTarget{}', 'must be initialized'},
		Contract{'_ = b.definition_at(fragment.owner)', 'int'},
		Contract{'_ = hir.DefinitionLink{}', 'must be initialized'},
		Contract{fragment_mutation, 'immutable'},
		Contract{'_ = hir.HeaderFragment{}', 'must be initialized'},
		Contract{'_ = hir.Region{}', 'must be initialized'},
		Contract{'_ = world.bind_source(fragment.references)!', 'Region'},
		Contract{'fragment.owner = fragment.owner', 'immutable'},
		Contract{'_ = hir.Origin{name_count: 1}', 'must be initialized'},
		Contract{type_names, 'immutable'},
		Contract{parameter_alias, 'clone()'},
		Contract{type_alias, 'clone()'},
	]
	check_contracts(header, cases, ['-gc', 'none'])!
}
