module hir

import modules.ast { Name, StaticMethod }
import modules.syntax { Element }

@[params]
pub struct HeaderSite {
pub:
	id        string @[required]
	selection Span
	attribute bool
}

pub struct HeaderReference {
pub:
	index &Index     @[required]
	owner ItemId     @[required]
	site  HeaderSite @[required]
}

@[noinit]
pub struct DeclarationHeader {
pub:
	syntax Element
}

@[noinit]
pub struct HeaderRefs {
pub:
	sites []HeaderSite
}

pub fn HeaderRefs.lower(view HeaderSource) HeaderRefs {
	root := view.syntax
	mut refs := HeaderSites{}
	method := StaticMethod.cast(root)
	if method != none { refs.append(method.owner) }
	mut nodes := root.walk()
	if view !is ast.TypeRef { nodes.next() }
	for {
		node := nodes.next() or { break }
		if refs.visit(node) { continue }
		nodes.skip_children(node)
	}
	if method != none { NameSite.order(mut refs) }
	return HeaderRefs{refs}
}

pub type HeaderSource = DeclarationHeader | ast.Function | ast.TypeRef

type HeaderSites = []HeaderSite

fn (mut r HeaderSites) append(node Element) {
	name := Name.spelling(node) or { return }
	last := name.last
	if !last.kind.is_word() { return }
	attribute := node.kind == .attribute
	if attribute && !node.tree.source[last.start].is_capital() { return }
	span := Span{last.start, last.end}
	r << HeaderSite{name.borrowed_text(), span, attribute}
}

fn (mut r HeaderSites) visit(node Element) bool {
	if node.kind == .import_symbols {
		mut words := node.children()
		for {
			word := words.token() or { break }
			r.append(word)
		}
		return false
	}
	if node.kind in [.named_type, .qualified_type, .attribute] {
		r.append(node)
		return false
	}
	return match node.kind {
		.struct_type, .union_type, .typeof_type { false }
		.import_spec, .receiver, .parameter, .implements_clause { true }
		.attribute_list { true }
		.generic_parameter, .generic_parameters { true }
		.declaration_parameters, .parameter_list { true }
		.missing, .error { true }
		else { ast.TypeRef.cast(node) != none }
	}
}
