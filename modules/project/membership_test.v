module project

import modules.vfs { Store }

fn test_membership_groups_share_inputs_without_overwriting_first_ownership() {
	mut store := &Store{}
	one := Module[string]{'main', ['file:///one.v']}
	two := Module[string]{'main', ['file:///two.v']}
	lib := Module[string]{'lib', ['file:///lib.v']}
	groups := [ModuleSet([one, lib]), ModuleSet([two, lib])]
	files := {
		'file:///one.v': CapturedFile{ disk: 'fn one() {}' }
		'file:///two.v': CapturedFile{ disk: 'fn two() {}' }
		'file:///lib.v': CapturedFile{ disk: 'pub struct Item {}' }
	}
	local := [two.files[0], one.files[0], two.files[0]]
	workspace := Workspace{ groups: groups, files: files, local: local }
	graph := workspace.graph()
	assert graph.local == [one.files[0], two.files[0]]
	assert graph.membership(one.files[0]).context()? == 0
	assert graph.membership(two.files[0]).context()? == 1
	assert graph.builds(lib.files[0], none)! == groups
	assert graph.module_for(lib.files[0]) == none
	assert graph.links.by_context.len == 0
	uri := one.files[0]
	owner := graph.module_for(uri)?
	assert owner.import_uri('lib')? == lib.files[0]
	assert graph.links.by_context.len == 1
	links := graph.imports(0)!
	assert owner.select(Reachability.dependencies)! == groups[0]
	assert voidptr(graph.imports(0)!) == voidptr(links)
	assert workspace.graph().links.by_context.len == 0
	membership := Membership.load(mut store, workspace)!
	a := store.id('file:///one.v')?
	b := store.id('file:///two.v')?
	shared := store.id('file:///lib.v')?
	assert membership.groups.map(it.len) == [2, 2]
	assert membership.owners[a] == ModuleScope{a, 0, 'main'}
	assert membership.owners[b] == ModuleScope{b, 1, 'main'}
	assert membership.owners[shared] == ModuleScope{shared, 0, 'lib'}
}

fn test_membership_load_rejects_invalid_and_missing_sources_atomically() {
	mut store := &Store{}
	uri := 'file:///lib.v'
	first := captured_workspace(uri, 'pub struct Item {}')
	Membership.load(mut store, first)!
	id := store.id(uri)?
	before := store.view(id)!
	second := captured_workspace(uri, 'struct Other {}')
	bad := [u8(0xff)].bytestr()
	invalid := captured_workspace(uri, bad)
	if _ := Membership.load(mut store, invalid) {
		assert false
	}
	assert store.view(id)! == before
	missing := 'file:///missing.v'
	store.open(missing, 1, '')!
	store.close(missing)!
	committed := store.view(id)!
	group := ModuleSet([Module[string]{'lib', [uri, missing]}])
	incomplete := Workspace{ groups: [group], files: second.files }
	if _ := Membership.load(mut store, incomplete) {
		assert false
	}
	assert store.view(id)! == committed
}

fn captured_workspace(uri string, disk string) Workspace {
	group := ModuleSet([Module[string]{'lib', [uri]}])
	file := CapturedFile{ disk: disk }
	files := {
		uri: file
	}
	return Workspace{ groups: [group], files: files }
}
