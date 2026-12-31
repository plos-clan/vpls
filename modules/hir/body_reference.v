module hir

import math.bits { ones_count_64 }
import modules.lexer { Identifier }

@[noinit]
pub struct ReferenceId {
pub:
	index int @[required]
}

pub fn (a ReferenceId) < (other ReferenceId) bool {
	return a.index < other.index
}

fn (id ReferenceId) bit() u64 {
	return u64(1) << (id.index % input_word_bits)
}

enum OperandKind as u8 {
	none
	reference
	path
	stored
}

pub type TestedType = Shaped[ReferenceId]

pub type TypeChoices = []TestedType

pub type Narrowing = TestedType | TypeChoices | ValueOrigin

pub struct Refinement {
pub:
	subject ?ReferenceId
	call    ?ReferenceId
	proof   ?Narrowing
}

pub struct ReferenceUse {
	slot   int
	source OperandKind
pub:
	kind ReferenceKind
}

pub fn (r ReferenceUse) parent(body &Body) ?ReferenceId {
	if r.source == .none { return none }
	if r.source != .stored { return ReferenceId{r.slot} }
	input := body.operands[r.slot].source
	if input !is ValueOrigin { return none }
	for step in body.projections(input) {
		if step in [.index, .slice, .checked_index] { return none }
	}
	return input.reference()
}

pub fn (r ReferenceUse) operand(body &Body) ?ExpectedType {
	if r.source == .none { return none }
	if r.source == .stored { return body.operands[r.slot] }
	origin := ValueOrigin{ root: ReferenceId{r.slot} }
	return ExpectedType{ source: origin }
}

struct ReferenceFacts {
pub:
	name       string
	refinement ?&Refinement
}

type SharedReference = &ReferenceFacts

type NamePool = map[string]SharedReference

fn (mut names NamePool) intern(word string) SharedReference {
	if known := names[word] { return known }
	facts := &ReferenceFacts{ name: word.clone() }
	names[word] = facts
	return facts
}

const unnamed = &ReferenceFacts{}

pub enum ReferenceKind as u8 {
	value
	discarded
	computed
	implicit_call
	element_call
	field_iteration
	comptime_branch
	write
	callee
	type_name
	signature_type
	capture
	field
	layout_field
	implicit_member
	pattern
}

fn ReferenceKind.sql(word string) ?ReferenceKind {
	return match word {
		'insert', 'upsert', 'update', 'create', 'drop' { .value }
		'limit', 'offset' { .value }
		'from', 'into', 'join' { .type_name }
		'left', 'right', 'inner', 'full', 'cross' { .type_name }
		else { none }
	}
}

pub fn (kind ReferenceKind) implicit_call() bool {
	return kind in [.computed, .implicit_call, .element_call]
}

pub fn (kind ReferenceKind) enum_shorthand() bool {
	return kind in [.implicit_member, .pattern]
}

@[noinit]
pub struct Reference {
	ReferenceUse
	SharedReference = unnamed
pub:
	scope ScopeId
}

pub fn (a Reference) == (other Reference) bool {
	if a.scope != other.scope { return false }
	if a.ReferenceUse != other.ReferenceUse { return false }
	return a.name == other.name && a.refinement == other.refinement
}

fn (r Reference) refined(proof ?&Refinement) Reference {
	if proof == none && r.refinement == none { return r }
	facts := &ReferenceFacts{r.name, proof}
	return Reference{r.ReferenceUse, facts, r.scope}
}

pub fn (r Reference) identifier() string {
	return Identifier.unescape(r.name)
}

pub fn (r Reference) unqualified() bool {
	if r.source != .none { return false }
	return r.kind !in [.implicit_member, .pattern, .field, .computed]
}

pub fn (r Reference) qualifier(body &Body) ?ReferenceId {
	if r.source != .path { return none }
	id := ReferenceId{r.slot}
	return if body.reference(id).unqualified() { id } else { none }
}

pub fn (r Reference) occurrence(body &Body) OccurrenceKind {
	if r.kind == .write { return .modification }
	if r.kind != .callee && !r.kind.implicit_call() { return .reference }
	function := body.scopes[r.scope.index].function
	return if function == 0 { OccurrenceKind.call } else { .reference }
}

const input_word_bits = 64

struct InputWord {
	first int
	bits  u64
}

type InputSet = []u64

fn (mut s InputSet) include(root ValueRoot) {
	if root !is ReferenceId { return }
	index := root.index / input_word_bits
	for s.len <= index { s << u64(0) }
	s[index] |= root.bit()
}

fn (mut s InputSet) resolve(body &BodyDetails) BodyInputs {
	for i := body.actuals.entries.len - 1; i >= 0; i-- {
		entry := body.actuals.entries[i]
		id := entry.id
		word := s[id.index / input_word_bits] or { continue }
		if word & id.bit() == 0 { continue }
		args := entry.value.range
		for slot in args.start .. args.end {
			arg := body.evidence[slot]
			if arg is ValueOrigin { s.include(arg.root) }
		}
	}
	mut words := []InputWord{cap: s.len}
	mut count := 0
	for bits in s {
		words << InputWord{count, bits}
		count += ones_count_64(bits)
	}
	return BodyInputs{words, count}
}

@[noinit]
pub struct BodyInputs {
	words []InputWord
pub:
	len int
}

pub fn (b BodyInputs) slot(id ReferenceId) ?int {
	if id.index < 0 { return none }
	word := b.words[id.index / input_word_bits] or { return none }
	bit := id.bit()
	if word.bits & bit == 0 { return none }
	return word.first + ones_count_64(word.bits & (bit - 1))
}
