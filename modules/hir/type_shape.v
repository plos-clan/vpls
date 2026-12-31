module hir

import modules.ast { Children }
import modules.syntax { Element }
import strings

const basic_shapes = LayerKind.shapes()
pub const nominal_shape = basic_shapes[int(LayerKind.nominal)]
pub const reference_shape = basic_shapes[int(LayerKind.reference)]

pub enum LayerKind as u8 {
	nominal
	reference
	array
	fixed_array
	map
	optional
	fallible
}

fn LayerKind.peel(node ast.TypeRef, mut layers []TypeLayer) ?ast.TypeRef {
	layer := match node.syntax.kind {
		.reference_type { LayerKind.reference }
		.array_type { LayerKind.array }
		.fixed_array_type { LayerKind.fixed_array }
		.map_type { LayerKind.map }
		.option_type { LayerKind.optional }
		.result_type { LayerKind.fallible }
		.parenthesized_type { LayerKind.nominal }
		else { return none }
	}
	mut children := Children.new[ast.TypeRef](node.syntax)
	mut dimension := TypeLayer(layer)
	if layer == .map { dimension = TypeLayer.key(children.next()?) }
	if layer == .fixed_array { dimension = TypeLayer.array(node.syntax)? }
	inner := children.only()?
	if layer == .nominal { return inner }
	layers << dimension
	if layer != .reference { return inner }
	token := node.syntax.children().first_token()?
	if token.token == .logical_and { layers << layer }
	return inner
}

fn LayerKind.shapes() []TypeShape {
	mut shapes := []TypeShape{}
	$for value in LayerKind.values {
		kind := LayerKind(value.value)
		run := &LayerRun{ layer: kind }
		shapes << TypeShape{run, int(kind != .nominal)}
	}
	return shapes
}

pub fn (layer LayerKind) unwraps(use ValueUse) bool {
	return match use {
		.dereference { layer == .reference }
		.option { layer == .optional }
		.result { layer == .fallible }
		.unwrap { layer in [.optional, .fallible] }
		else { false }
	}
}

type FixedLength = i64

type MapKey = string

pub enum Compatibility as u8 {
	unknown
	compatible
	mismatch
}

pub type TypeLayer = FixedLength | MapKey | LayerKind

fn (d TypeLayer) kind() LayerKind {
	return match d {
		FixedLength { LayerKind.fixed_array }
		MapKey { LayerKind.map }
		LayerKind { d }
	}
}

fn (d TypeLayer) prefix() ?string {
	if d is FixedLength { return '[${i64(d)}]' }
	if d is MapKey { return 'map[${string(d)}]' }
	return match d as LayerKind {
		.reference { '&' }
		.array { '[]' }
		.optional { '?' }
		.fallible { '!' }
		else { none }
	}
}

fn (d TypeLayer) known() bool {
	return d !is LayerKind || d.kind() !in [.map, .fixed_array]
}

fn (left TypeLayer) compare(right TypeLayer) Compatibility {
	return match true {
		left.kind() != right.kind() { Compatibility.mismatch }
		!left.known() || !right.known() { .unknown }
		left == right { .compatible }
		else { .mismatch }
	}
}

fn TypeLayer.array(node Element) ?TypeLayer {
	mut parts := node.children()
	parts.token()?
	size := parts.part()?
	if size.token == .right_bracket { return LayerKind.array }
	if size.token == .range {
		values := node.lookup(.array_literal) or {
			return LayerKind.fixed_array
		}
		return FixedLength(values.children().count_nodes())
	}
	if size.kind != .literal { return LayerKind.fixed_array }
	word := size.children().first_token()?
	if word.token != .number { return LayerKind.fixed_array }
	length := Literal.integer_value(word.borrowed_text()) or {
		return LayerKind.fixed_array
	}
	if length > max_i64 { return LayerKind.fixed_array }
	return FixedLength(length)
}

fn TypeLayer.key(typ ast.TypeRef) TypeLayer {
	if typ.syntax.kind != .named_type { return LayerKind.map }
	name := typ.syntax.children().first_token() or { return LayerKind.map }
	word := name.borrowed_text()
	if TypeClass.builtin(word) == none { return LayerKind.map }
	return MapKey(word.clone())
}

struct LayerRun {
	layer TypeLayer
	tail  ?TypeShape
}

pub struct ShapeMatch {
pub:
	remainder TypeShape
	known     bool
}

@[noinit]
pub struct TypeShape {
	layers &LayerRun @[required]
	count  int
}

fn (s TypeShape) drop(count int) TypeShape {
	if count < s.count { return TypeShape{s.layers, s.count - count} }
	return s.layers.tail or { nominal_shape }
}

fn (mut s TypeShape) next() ?TypeLayer {
	if s.count == 0 { return none }
	layer := s.layers.layer
	s = s.drop(1)
	return layer
}

pub fn (s TypeShape) head() LayerKind {
	return s.layers.layer.kind()
}

pub fn (s TypeShape) depth() ?int {
	mut depth := 0
	mut shape := s
	for shape.count > 0 {
		if !shape.layers.layer.known() { return none }
		depth += shape.count
		shape = shape.drop(shape.count)
	}
	return depth
}

pub fn (s TypeShape) compares_values() bool {
	mut shape := s
	for shape.count > 0 {
		if shape.head() in [.reference, .fallible] { return false }
		shape = shape.drop(shape.count)
	}
	return true
}

pub fn (s TypeShape) dereferenced() TypeShape {
	return if s.head() == .reference { s.drop(s.count) } else { s }
}

fn (s TypeShape) collection_element() ?TypeShape {
	if s.head() !in [.array, .fixed_array, .map] { return none }
	return s.drop(1)
}

pub fn (s TypeShape) project(use ValueUse) ?TypeShape {
	if use == .slice {
		base := s.dereferenced()
		if base.head() == .array { return base }
		if base.head() != .fixed_array { return none }
		return base.drop(1).prepend(LayerKind.array, 1)
	}
	if use == .iteration { return s.dereferenced().collection_element() }
	if use == .address { return s.prepend(LayerKind.reference, 1) }
	if use == .optional_fallback {
		return if s.head() == .optional { s } else { none }
	}
	if use == .checked_index {
		element := s.project(.index)?
		return element.project(.option) or { element }
	}
	if use in [.index, .application] {
		if s.head() != .reference { return s.collection_element() }
		pointee := s.drop(1)
		return pointee.collection_element() or { pointee }
	}
	valid := s.head().unwraps(use)
	return if valid { s.drop(1) } else { none }
}

pub fn (s TypeShape) map_elements(element TypeShape) TypeShape {
	return element.prepend(s.layers.layer, 1)
}

pub fn (s TypeShape) label(name string) ?string {
	if s.count == 0 { return name }
	mut text := strings.new_builder(name.len)
	mut shape := s
	for shape.count > 0 {
		prefix := shape.layers.layer.prefix()?
		for _ in 0 .. shape.count { text.write_string(prefix) }
		shape = shape.drop(shape.count)
	}
	text.write_string(name)
	return text.str()
}

pub fn (mut s TypeShape) align(mut other TypeShape) Compatibility {
	fit := s.layers.layer.compare(other.layers.layer)
	if fit == .mismatch { return fit }
	width := int_min(s.count, other.count)
	s = s.drop(width)
	other = other.drop(width)
	return fit
}

pub fn (s TypeShape) strip(prefix TypeShape) ?ShapeMatch {
	mut pattern := prefix
	mut actual := s
	mut known := true
	for pattern.count > 0 {
		fit := pattern.align(mut actual)
		if fit == .mismatch { return none }
		known = known && fit == .compatible
	}
	return ShapeMatch{actual, known}
}

pub fn (s TypeShape) map_key() ?string {
	key := s.layers.layer
	return if key is MapKey { string(key) } else { none }
}

pub fn (s TypeShape) prepend(layer TypeLayer, count int) TypeShape {
	assert count >= 0
	if count == 0 { return s }
	if layer is LayerKind && layer == .nominal { return s }
	if s.layers.layer == layer {
		return TypeShape{s.layers, s.count + count}
	}
	if s.count > 0 { return TypeShape{&LayerRun{layer, s}, count} }
	if layer is LayerKind {
		root := basic_shapes[int(layer)]
		return TypeShape{root.layers, count}
	}
	return TypeShape{&LayerRun{ layer: layer }, count}
}

pub fn (outer TypeShape) wrapping(inner TypeShape) TypeShape {
	if outer.count == 0 { return inner }
	if inner.count == 0 { return outer }
	mut prefix := []TypeShape{}
	mut run := outer
	for {
		tail := run.layers.tail or { break }
		prefix << run
		run = tail
	}
	mut shape := inner.prepend(run.layers.layer, run.count)
	for prefix.len > 0 {
		run = prefix.pop()
		shape = shape.prepend(run.layers.layer, run.count)
	}
	return shape
}

fn TypeShape.from(layers []TypeLayer) TypeShape {
	mut shape := nominal_shape
	for i := layers.len - 1; i >= 0; i-- {
		shape = shape.prepend(layers[i], 1)
	}
	return shape
}

pub fn (a TypeShape) == (other TypeShape) bool {
	mut left := a
	mut right := other
	for left.count == right.count {
		if voidptr(left.layers) == voidptr(right.layers) { return true }
		if left.layers.layer != right.layers.layer { return false }
		left = left.drop(left.count)
		right = right.drop(right.count)
	}
	return false
}
