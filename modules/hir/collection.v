module hir

import modules.ast { Callee, KeyValue }
import modules.syntax { Element, Walk }

struct Collection {
	kind  LayerKind
	items Walk
}

fn Collection.read(node Element) ?Collection {
	mut items := node.children()
	match node.kind {
		.array_literal { return Collection{.array, items} }
		.fixed_array_literal {
			inner := items.node()?
			return Collection{.fixed_array, inner.children()}
		}
		.map_expression {
			body := items.node()?
			if body.kind != .construction_body { return none }
			return Collection{.map, body.children()}
		}
		else { return none }
	}
}

fn (c Collection) shape() ?TypeLayer {
	if c.kind == .array { return LayerKind.array }
	if c.kind == .fixed_array { return FixedLength(c.items.count_nodes()) }
	mut entries := c.items
	mut expected := ?Literal(none)
	mut known := true
	for {
		node := entries.node() or { break }
		entry := KeyValue.read(node, .map_entry)?
		literal := Literal.from(entry.key) or {
			known = false
			continue
		}
		if expected != none && expected != literal { return none }
		expected = literal
	}
	if !known { return TypeLayer(LayerKind.map) }
	key := expected or { return TypeLayer(LayerKind.map) }
	typ := key.builtin()
	return TypeLayer(MapKey(typ.shape.label(typ.name)?))
}

pub enum KeyForm {
	direct
	dynamic
}

pub type CollectionKey = KeyForm | Span | string

fn CollectionKey.of(expr Element) CollectionKey {
	node := expr.ungroup() or { return KeyForm.dynamic }
	if node.kind == .token && node.token.is_binding_name() {
		return Span.trimmed(node)
	}
	if path := ast.NamePath.cast(node) {
		return Span.trimmed(path.terminal())
	}
	return Literal.key(node) or { return KeyForm.dynamic }
}

pub struct CallbackEntry {
pub:
	id  ReferenceId
	key CollectionKey
}

pub struct Callbacks {
	direct  bool
	entries []ReferenceId
	keys    map[string]int
pub:
	unresolved []CallbackEntry
}

fn (b &Body) callbacks(at Element) ?&Callbacks {
	if at.kind != .const_declaration { return none }
	expr := at.after(.assign)?.only_node()?
	if name := Callee(expr).name() {
		site := b.reference_sites.at(name.start)?
		return &Callbacks{ direct: true, entries: [site.id] }
	}
	mut items := if expr.kind == .map_expression {
		expr.lookup(.construction_body)?.children()
	} else {
		Collection.read(expr)?.items
	}
	mut entries := []ReferenceId{}
	mut keys := map[string]int{}
	mut unresolved := []CallbackEntry{}
	for i := 0; ; i++ {
		entry := items.node() or { break }
		kv := KeyValue.read(entry, .map_entry)
		value := if kv != none { kv.value } else { entry }
		name := Callee(value).name() or { continue }
		site := b.reference_sites.at(name.start) or { continue }
		entries << site.id
		key := if kv != none { CollectionKey.of(kv.key) } else { i.str() }
		if key is string { keys[key] = entries.len - 1 }
		if key !is string { unresolved << CallbackEntry{site.id, key} }
	}
	if entries.len == 0 { return none }
	return &Callbacks{false, entries, keys, unresolved}
}

pub fn (c &Callbacks) select(key CollectionKey) ?[]ReferenceId {
	direct := key is KeyForm && key == .direct
	if c.direct != direct { return [] }
	if key !is string { return c.entries }
	i := c.keys[key] or { return none }
	return c.entries[i..i + 1]
}
