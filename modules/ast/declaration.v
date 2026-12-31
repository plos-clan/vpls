module ast

import modules.lexer { Identifier }
import modules.syntax { Element, Kind, Walk }

pub enum DeclarationKind as u8 {
	function
	method
	structure
	union_type
	enumeration
	interface_type
	type_alias
	field
	enum_member
	constant
	global
	sum_type
	variant
}

pub fn (kind DeclarationKind) member_name(spelling string) string {
	if kind == .field { return spelling }
	return Identifier.unescape(spelling)
}

pub fn DeclarationKind.of(node Element) ?DeclarationKind {
	kind := DeclarationKind.from(node.kind)?
	if kind == .type_alias && node.lookup(.sum_type) != none {
		return .sum_type
	}
	if kind != .function { return kind }
	if node.lookup(.receiver) != none { return .method }
	return if StaticMethod.cast(node) != none { .method } else { kind }
}

pub fn DeclarationKind.from(kind Kind) ?DeclarationKind {
	return match kind {
		.interface_method { DeclarationKind.method }
		.function_declaration, .foreign_function { DeclarationKind.function }
		.struct_declaration, .foreign_struct { DeclarationKind.structure }
		.union_declaration, .foreign_union { DeclarationKind.union_type }
		.enum_declaration { DeclarationKind.enumeration }
		.interface_declaration { DeclarationKind.interface_type }
		.type_declaration { DeclarationKind.type_alias }
		.field_declaration { DeclarationKind.field }
		.sum_declaration { DeclarationKind.sum_type }
		.sum_variant { DeclarationKind.variant }
		.enum_variant { DeclarationKind.enum_member }
		.const_declaration { DeclarationKind.constant }
		.global_binding { DeclarationKind.global }
		else { none }
	}
}

pub fn (kind DeclarationKind) needs_initialization(node Element) bool {
	if kind == .constant {
		mut values := node.after(.assign) or { return true }
		value := values.node() or { return true }
		return value.kind != .literal
	}
	if kind != .function { return false }
	name := Children.new[Name](node).first() or { return true }
	return name.borrowed_text() in ['init', 'cleanup']
}

@[noinit]
pub struct Function {
pub:
	syntax Element
}

pub fn Function.cast(node Element) ?Function {
	match node.kind {
		.function_declaration, .foreign_function, .interface_method {}
		.function_expression, .function_type {}
		else { return none }
	}
	return Function{node}
}

pub fn (f Function) receiver() ?Parameter {
	node := f.syntax.lookup(.receiver)?
	return Children.new[Parameter](node).first()
}

pub fn (f Function) parameters() Children[Parameter] {
	named := f.syntax.kind in [.function_declaration, .function_expression]
	kind := if named { Kind.declaration_parameters } else { .parameter_list }
	mut children := f.syntax.children()
	list := children.seek(kind) or { return Children[Parameter]{children} }
	return Children.new[Parameter](list)
}

pub enum RunMode as u8 {
	program
	test
}

pub enum Passing as u8 {
	value
	writable
	shared_value
	atomic_value
	variadic
}

fn Passing.modifier(token lexer.Kind) Passing {
	return match token {
		.kw_mut { Passing.writable }
		.kw_shared { Passing.shared_value }
		.kw_atomic { Passing.atomic_value }
		else { Passing.value }
	}
}

pub struct ParameterGroup {
pub:
	arity   int
	passing Passing
	typ     ?TypeRef
}

@[noinit]
pub struct Parameter {
pub:
	syntax Element
}

pub fn Parameter.cast(node Element) ?Parameter {
	if node.kind != .parameter {
		return none
	}
	return Parameter{node}
}

pub fn (p Parameter) group() ParameterGroup {
	mut names := 0
	mut passing := Passing.value
	mut typ := ?TypeRef(none)
	for child in p.syntax.children() {
		names += int(child.kind == .parameter_name)
		if passing == .value { passing = Passing.modifier(child.token) }
		view := TypeRef.cast(child) or { continue }
		typ = view
		if child.kind != .variadic_type { continue }
		passing = .variadic
		typ = Children.new[TypeRef](child).only()
	}
	return ParameterGroup{int_max(1, names), passing, typ}
}

pub fn (p Parameter) typ() ?TypeRef {
	return Children.new[TypeRef](p.syntax).first()
}

@[noinit]
pub struct GenericParameter {
pub:
	name  Element
	bound ?TypeRef
}

pub fn GenericParameter.cast(node Element) ?GenericParameter {
	if node.kind != .generic_parameter { return none }
	name := node.children().first_token()?
	if name.token != .identifier { return none }
	return GenericParameter{name, Children.new[TypeRef](node).only()}
}

@[noinit]
pub struct StaticMethod {
pub:
	owner Element @[required]
	name  Element @[required]
}

pub fn StaticMethod.cast(node Element) ?StaticMethod {
	if node.kind != .function_declaration || node.lookup(.receiver) != none {
		return none
	}
	name := node.lookup(.declaration_name)?
	mut parts := name.children()
	owner := parts.token()?
	dot := parts.token()?
	if owner.token != .identifier || dot.token != .dot {
		return none
	}
	member := parts.token()?
	valid := member.token.is_word()
	if !valid || parts.token() != none {
		return none
	}
	return StaticMethod{owner, member}
}

@[noinit]
pub struct TypeRef {
pub:
	syntax Element
}

pub fn TypeRef.cast(node Element) ?TypeRef {
	kind := u8(node.kind)
	if kind < u8(Kind.union_type) || kind > u8(Kind.sum_type) {
		return none
	}
	return TypeRef{node}
}

@[noinit]
pub struct Children[T] {
mut:
	walk Walk
}

pub fn Children.new[T](parent Element) Children[T] {
	return ast.Children[T]{ walk: parent.children() }
}

pub fn (children Children[T]) first() ?T {
	for view in children { return view }
	return none
}

pub fn (children Children[T]) only() ?T {
	mut cursor := children
	child := cursor.next()?
	return if cursor.next() == none { child } else { none }
}

pub fn (mut c Children[T]) next() ?T {
	for {
		node := c.walk.next() or { return none }
		view := T.cast(node) or { continue }
		return view
	}
}
