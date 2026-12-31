module hir

import modules.ast { Children, Function, NominalHead, Passing }
import modules.lexer { Identifier }
import modules.syntax { Element, Walk }

@[noinit]
pub struct TypeName {
pub:
	name      string @[required]
	qualifier string
	shape     TypeShape = nominal_shape
}

pub fn TypeName.named(spelling string) ?TypeName {
	name := Identifier.unescape(spelling)
	if name.starts_with('$') { return none }
	dot := name.index_u8(`.`)
	if dot == 0 { return none }
	qualifier := name.substr_unsafe(0, int_max(0, dot))
	member := Identifier.unescape(name.substr_unsafe(dot + 1, name.len))
	if member.len == 0 || member.contains('.') { return none }
	return TypeName{ name: member, qualifier: qualifier }
}

fn TypeName.from(typ ShapedType) ?TypeName {
	head := typ.head
	root := Identifier.unescape(head.path.root.text())
	parts := head.path.members
	if parts.len == 0 { return TypeName{ name: root, shape: typ.shape } }
	if parts.len != 1 { return none }
	name := Identifier.unescape(parts[0].text())
	return TypeName{name, root, typ.shape}
}

fn TypeName.nominal(node Element) ?TypeName {
	head := NominalHead.cast(node)?
	if head.arguments != none { return none }
	return TypeName.from(ShapedType{head, nominal_shape})
}

pub struct TypeHint {
	TypeName
pub:
	arguments &TypeArguments = no_arguments
}

pub fn TypeHint.parse(typ ast.TypeRef) ?TypeHint {
	return TypeHint.from(ShapedType.lower(typ, LayerKind.nominal)?)
}

fn TypeHint.from(typ ShapedType) ?TypeHint {
	name := TypeName.from(typ)?
	walk := typ.head.arguments or { return TypeHint{ TypeName: name } }
	args := TypeArguments.read(walk)?
	return TypeHint{name, &args}
}

pub fn TypeHint.reference(body &Body, id ReferenceId) ?TypeHint {
	ref := body.reference(id)
	if ref.kind != .type_name { return none }
	alias := if ref.unqualified() {
		''
	} else {
		body.reference(ref.qualifier(body)?).name
	}
	name := TypeName{ name: ref.identifier(), qualifier: alias }
	args := body.applications.get(id) or {
		return TypeHint{ TypeName: name }
	}
	if args.arity == 0 { return none }
	return TypeHint{name, &args}
}

pub fn (a TypeHint) == (other TypeHint) bool {
	if a.TypeName != other.TypeName { return false }
	if voidptr(a.arguments) == voidptr(other.arguments) { return true }
	return *a.arguments == *other.arguments
}

fn (expected TypeHint) matches_constructor(node Element) bool {
	shaped := ShapedType.constructed(node) or { return false }
	hint := TypeHint.from(shaped) or { return false }
	if hint != expected || hint.shape.depth() == none { return false }
	return hint.arguments.terms.all(it.shape.depth() != none)
}

pub struct TypeArgument {
	TypeName
pub:
	arity int
}

pub struct TypeArguments {
pub:
	terms []TypeArgument
	arity int
}

fn TypeArguments.alternatives(node Element) ?&TypeArguments {
	if node.kind != .type_declaration { return none }
	sum := node.lookup(.sum_type)?
	choices := TypeArguments.read(sum.children())?
	return &choices
}

fn TypeArguments.read(arguments Walk) ?TypeArguments {
	mut builder := TypeBuilder{}
	arity := builder.group(arguments)?
	for i := 0; i < builder.lists.len; i++ {
		list := builder.lists[i]
		count := builder.group(list.walk)?
		head := builder.terms[list.parent].TypeName
		builder.terms[list.parent] = TypeArgument{head, count}
	}
	return TypeArguments{builder.terms, arity}
}

const no_arguments = &TypeArguments{}

struct ArgumentList {
	parent int
	walk   Walk
}

struct TypeBuilder {
mut:
	terms []TypeArgument
	lists []ArgumentList
}

fn (mut b TypeBuilder) group(arguments Walk) ?int {
	start := b.terms.len
	mut walk := arguments
	for {
		node := walk.node() or { break }
		typ := ShapedType.argument(node)?
		name := TypeName.from(typ)?
		slot := b.terms.len
		b.terms << TypeArgument{name, 0}
		children := typ.head.arguments or { continue }
		b.lists << ArgumentList{slot, children}
	}
	if start == b.terms.len { return none }
	return b.terms.len - start
}

struct TypeTemplates {
mut:
	hints map[string]&TypeHint
}

fn (mut t TypeTemplates) declaration(node Element) ?DeclarationType {
	if node.kind == .const_declaration {
		return DeclarationType(ConstantType.read(node)?)
	}
	match node.kind {
		.global_binding, .foreign_function {}
		.field_declaration, .function_declaration, .sum_variant {}
		.interface_method, .type_declaration, .embedded_type {}
		else { return none }
	}
	inner := Children.new[ast.TypeRef](node).only() or {
		if node.kind != .global_binding { return none }
		return DeclarationType(ConstantType.read(node)?)
	}
	if ast.Function.cast(node) != none { return t.returns(inner) }
	hint := t.template(inner)?
	restricted := node.kind in [.type_declaration, .embedded_type]
	if !restricted { return DeclarationType(hint) }
	for layer in hint.shape {
		if layer.kind() == .fallible { return none }
	}
	return DeclarationType(hint)
}

fn (mut t TypeTemplates) template(typ ast.TypeRef) ?&TypeHint {
	key := typ.syntax.borrowed_text()
	if known := t.hints[key] { return known }
	hint := TypeHint.parse(typ)?
	t.hints[key] = &hint
	return &hint
}

fn (mut t TypeTemplates) returns(typ ast.TypeRef) ?DeclarationType {
	tuple := ResultList.read(typ) or {
		hint := t.template(typ)?
		return DeclarationType(hint)
	}
	mut hints := []?&TypeHint{}
	for part in tuple.items { hints << t.template(part) }
	return DeclarationType(&ResultTypes{tuple.layer, hints})
}

pub enum ReturnForm as u8 {
	unverified
	procedure
	typed
	fallible_void
	optional_void
}

fn ReturnForm.from(node Element) ReturnForm {
	view := Children.new[ast.TypeRef](node).only() or { return .procedure }
	mut result := view.syntax
	form := match result.kind {
		.result_type { ReturnForm.fallible_void }
		.option_type { ReturnForm.optional_void }
		else { ReturnForm.procedure }
	}
	if form != .procedure {
		inner := Children.new[ast.TypeRef](result).first() or { return form }
		if form == .optional_void { return .typed }
		result = inner.syntax
	}
	if result.kind != .named_type { return .typed }
	name := result.children().first_token() or { return .unverified }
	return if name.matches('void') { form } else { .typed }
}

pub struct Formal {
pub:
	typ     ?&TypeHint
	passing Passing
}

pub enum TypeClass as u8 {
	opaque
	boolean
	text
	integer
	floating
	character
	array
	fixed_array
	map
	optional
	aggregate
	enumeration
}

pub fn TypeClass.builtin(name string) ?TypeClass {
	return match name {
		'bool' { TypeClass.boolean }
		'string' { .text }
		'byte', 'char', 'rune' { .character }
		'int', 'i8', 'i16', 'i32', 'i64', 'isize' { .integer }
		'uint', 'u8', 'u16', 'u32', 'u64', 'usize' { .integer }
		'f32', 'f64' { .floating }
		'void', 'nil', 'none', 'voidptr', 'charptr', 'byteptr' { .opaque }
		else { none }
	}
}

pub struct Shaped[T] {
pub:
	head  T
	shape TypeShape
}

type ShapedType = Shaped[NominalHead]

fn ShapedType.lower(typ ast.TypeRef, outer TypeLayer) ?ShapedType {
	mut node := typ
	mut layers := []TypeLayer{}
	if outer.kind() != .nominal { layers << outer }
	for {
		node = LayerKind.peel(node, mut layers) or { break }
	}
	head := NominalHead.cast(node.syntax)?
	return ShapedType{head, TypeShape.from(layers)}
}

fn ShapedType.constructed(node Element) ?ShapedType {
	mut outer := TypeLayer(LayerKind.nominal)
	match node.kind {
		.struct_expression {
			mut parts := node.children()
			head := NominalHead.cast(parts.node()?)?
			return ShapedType{head, nominal_shape}
		}
		.array_initializer { outer = TypeLayer.array(node)? }
		.map_expression, .cast_expression {}
		else { return none }
	}
	inner := Children.new[ast.TypeRef](node).first()?
	return ShapedType.lower(inner, outer)
}

fn ShapedType.argument(argument Element) ?ShapedType {
	mut node := argument
	mut shape := nominal_shape
	for node.kind == .prefix_expression {
		mut parts := node.children()
		if parts.token()?.token != .ampersand { return none }
		shape = shape.project(.address)?
		node = parts.only_node()?
	}
	if node.kind == .type_expression {
		node = node.children().only_node()?
	}
	if typ := ast.TypeRef.cast(node) {
		inner := ShapedType.lower(typ, LayerKind.nominal)?
		return ShapedType{inner.head, shape.wrapping(inner.shape)}
	}
	head := NominalHead.cast(node)?
	return ShapedType{head, shape}
}

pub enum MethodKind as u8 {
	instance
	static_function
	parameterized
}

@[noinit]
pub struct MethodHint {
pub:
	receiver TypeHint   @[required]
	kind     MethodKind @[required]
	passing  Passing
}

fn MethodHint.lower(node Element, direct ?ast.StaticMethod) ?&MethodHint {
	if method := direct {
		name := Identifier.unescape(method.owner.text())
		receiver := TypeHint{ TypeName: TypeName{ name: name } }
		return &MethodHint{receiver, .static_function, .value}
	}
	function := Function.cast(node)?
	receiver := function.receiver()?
	group := receiver.group()
	typ := ShapedType.lower(group.typ?, LayerKind.nominal)?
	kind := if typ.head.arguments == none {
		MethodKind.instance
	} else {
		MethodKind.parameterized
	}
	return &MethodHint{TypeHint.from(typ)?, kind, group.passing}
}
