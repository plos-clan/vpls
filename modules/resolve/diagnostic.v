module resolve

import modules.ast { ImportPath }
import modules.hir {
	BodyLowering,
	DeclarationHeader,
	ItemId,
	Span,
	ArgumentSlot,
}
import modules.vfs { FileId }
import modules.project { ResolvedModule }
import modules.syntax { Element, Tree }
import modules.lexer { Identifier }

type InvalidImport = string

struct MissingExport {
	alias string
}

struct MissingMember {
	owner string
}

pub enum DiagnosticCode {
	type_mismatch
	unknown_member
	unknown_export
	invalid_import
	unknown_function
	unknown_name
	unknown_type
	unknown_module
	argument_count
	not_callable
	shadowed_global
}

pub struct SemanticDiagnostic {
	Span
pub:
	code    DiagnosticCode
	message string
}

fn SemanticDiagnostic.reference(b &BodyBinder,
	id hir.ReferenceId) ?SemanticDiagnostic {
	target := b.target(id)
	ref := b.body.reference(id)
	if target != none && target !is hir.SymbolId {
		site := b.body.reference_range(id)?
		return target.diagnostic(ref.name, site)
	}
	if ref.kind != .callee { return none }
	callee := b.output(id)?.value?
	range := b.body.reference_range(id)?
	if callee is ValueType {
		typ := b.world.representation(callee, .value)?
		if typ.value_class() == .opaque { return none }
		message := '`${ref.name}` is not callable'
		return SemanticDiagnostic{range, .not_callable, message}
	}
	args := b.body.call_inputs(id)?
	count := args.len
	expected := callee.arity_violation(b.world, count)?
	if args.any(it is hir.InputKind && it == .spread) { return none }
	bound := if count < expected { 'at least' } else { 'at most' }
	message := 'expected ${bound} ${expected} arguments, got ${count}'
	return SemanticDiagnostic{range, .argument_count, message}
}

@[heap; noinit]
pub struct Diagnostics {
	declarations &DeclarationKey
	file         FileId
	tree         &Tree
pub:
	issues []SemanticDiagnostic
}

fn (d &Diagnostics) revise(tree &Tree) (Span, []SemanticDiagnostic) {
	change := tree.revision(d.tree)
	offset := change.after - change.before
	mut issues := []SemanticDiagnostic{cap: d.issues.len}
	for issue in d.issues {
		if issue.start < change.start { issues << issue }
		if issue.start < change.before { continue }
		range := issue.Span.shift(offset)
		issues << SemanticDiagnostic{range, issue.code, issue.message}
	}
	return Span{change.start, change.after}, issues
}

pub fn (world &World) diagnostics[T](file FileId, parsed &T,
	previous ?&Diagnostics) !&Diagnostics {
	world.control.poll(0)!
	key := world.facts.declarations
	tree := parsed.tree
	mut span := Span{0, tree.source.len}
	mut issues := []SemanticDiagnostic{}
	if prior := previous {
		same := voidptr(key) == voidptr(prior.declarations)
		ready := same && file == prior.file && parsed.clean()
		if ready && voidptr(tree) == voidptr(prior.tree) { return prior }
		if ready { span, issues = prior.revise(tree) }
	}
	labels := world.type_labels(file) or {
		return error('diagnostic source missing')
	}
	bodies := BodyLowering{ mode: .diagnostics, control: world.control }
	mut query := DiagnosticQuery{
		TypeLabels: labels
		bodies:     bodies
		issues:     issues
	}
	for issue in parsed.lexical {
		query.damaged << Span{issue.start, issue.end}
	}
	for issue in parsed.diagnostics {
		query.damaged << Span{issue.start, issue.end}
	}
	query.damaged.sort(a.start > b.start)
	labels.index.walk(tree.root(), world.control, mut query, span)!
	query.issues.sort(a.start < b.start)
	return &Diagnostics{key, file, tree, query.issues}
}

struct DiagnosticQuery {
	TypeLabels
mut:
	bodies   BodyLowering
	covered  hir.BodyRanges
	damaged  []Span
	bindings BindingBuffer
	issues   []SemanticDiagnostic
}

fn (mut d DiagnosticQuery) visit(decl DeclarationHeader, owner ItemId) ! {
	node := decl.syntax
	if d.covered.covers(node.start) { return }
	for d.damaged.len > 0 {
		next := d.damaged.last()
		if next.start > node.end { break }
		if next.end >= node.start { return }
		d.damaged.delete_last()
	}
	item := d.index.item(owner) or { return }
	if item.modifiers.has(.conditional) { return }
	if issue := d.missing_module(node, item) {
		d.issues << issue
		return
	}
	context := TypeContext.from(d.index, owner)
	if context != none { d.header(decl, context) }
	input := d.body_query(owner)
	control := node.contains(.comptime_if) || node.contains(.comptime_for)
	light := control || input.source == none
	d.bodies.mode = if light { .diagnostics } else { .checked }
	body := if !light && input.base != none {
		input.base.body
	} else {
		d.bodies.body(node, owner) or { return }
	}
	d.check_global_shadows(body)!
	binder := if light {
		d.bindings.binder(d.FileScope, body, context)
	} else {
		facts := input.analyze(body, context, body.specializes(item))
		facts.binder(d.FileScope, context)
	}
	d.check(&binder)!
	d.covered << body.range
}

fn (mut d DiagnosticQuery) check_global_shadows(body &hir.Body) ! {
	if body.local_sites.ordered.len == 0 { return }
	control := d.world.control
	globals := d.world.globals(d.module) or { return control.poll(0) }
	if globals.entries.len == 0 { return }
	for slot, site in body.local_sites.ordered {
		control.poll(slot)!
		local := body.local(site.id)
		if local.kind in [.capture, .contextual, .implicit] { continue }
		if local.kind in [.type_name, .type_parameter] { continue }
		if globals.resolve(local.name, .local) !is Definition { continue }
		message := 'variable `${local.name}` shadows a global variable'
		range := site.selection
		d.issues << SemanticDiagnostic{range, .shadowed_global, message}
	}
}

fn (mut d DiagnosticQuery) header(header DeclarationHeader,
	context TypeContext) {
	source := header.syntax.tree.source
	for site in hir.HeaderRefs.lower(header).sites {
		target := context.binding(d.world, site) or { continue }
		if target is hir.SymbolId { continue }
		name := Identifier.unescape(site.selection.text(source))
		issue := target.diagnostic(name, site.selection) or { continue }
		d.issues << issue
	}
}

fn (d &DiagnosticQuery) missing_module(node Element,
	item &hir.Item) ?SemanticDiagnostic {
	edge := item.imported?
	if edge.guard != '' || !edge.complete { return none }
	module_id := d.module
	if edge.path in d.world.imports.bindings[module_id] { return none }
	if d.world.modules[module_id].path !is &ResolvedModule { return none }
	spec := node.lookup(.import_spec)?
	path := ImportPath.read(spec)?
	range := Span{path.start, path.last.end}
	message := 'module `${edge.path}` not found'
	return SemanticDiagnostic{range, .unknown_module, message}
}

fn (mut d DiagnosticQuery) check(binder &BodyBinder) ! {
	body := binder.body
	for id in body.uses() {
		d.world.control.poll(id.index)!
		issue := SemanticDiagnostic.reference(binder, id) or { continue }
		d.issues << issue
	}
	for slot, check in body.effects or { return }.checks {
		d.world.control.poll(slot)!
		if check.range.end == 0 { continue }
		if check.expected.source is hir.FieldUpdate { continue }
		issue := d.assignment(binder, check) or { continue }
		d.issues << issue
	}
}

fn (mut d DiagnosticQuery) assignment(binder &BodyBinder,
	check hir.TypeCheck) ?SemanticDiagnostic {
	expected := binder.expected_type(check.expected)?
	actual := binder.instance(check.actual)?
	hint := check.expected
	direct := hint.source is ArgumentSlot && hint.elements == 0
	mode := if direct { AssignmentMode.argument } else { .value }
	pair := TypePair{binder.world, expected, actual}
	if pair.assign(mode) != .mismatch { return none }
	want := d.format(expected)?
	got := d.format(actual)?
	message := 'expected `${want}`, got `${got}`'
	return SemanticDiagnostic{check.range, .type_mismatch, message}
}

enum MissingName {
	value
	type_name
	function
}

fn (missing MissingName) diagnostic(name string, range Span) SemanticDiagnostic {
	code, noun := match missing {
		.value { DiagnosticCode.unknown_name, 'name' }
		.type_name { DiagnosticCode.unknown_type, 'type' }
		.function { DiagnosticCode.unknown_function, 'function' }
	}
	return SemanticDiagnostic{range, code, 'unknown ${noun} `${name}`'}
}

type ReferenceTarget = hir.SymbolId
	| MemberSet
	| InvalidImport
	| MissingExport
	| MissingMember
	| MissingName

fn (target ReferenceTarget) diagnostic(name string,
	range Span) ?SemanticDiagnostic {
	match target {
		MissingName { return target.diagnostic(name, range) }
		InvalidImport {
			message := 'use `${target}.${name}` to access this declaration'
			return SemanticDiagnostic{range, .invalid_import, message}
		}
		MissingExport {
			message := 'module `${target.alias}` has no visible name `${name}`'
			return SemanticDiagnostic{range, .unknown_export, message}
		}
		MissingMember {
			message := 'type `${target.owner}` has no member `${name}`'
			return SemanticDiagnostic{range, .unknown_member, message}
		}
		hir.SymbolId, MemberSet { return none }
	}
}
