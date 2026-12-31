module lsp

import modules.ast { DeclarationKind }
import modules.project { CompilerInvocation }
import modules.text { Position, Range }

pub const resolve_runnable = 'vpls.resolveRunnable'

pub struct LensParams[R] {
	DocumentParams
pub:
	ranges ?[]R @[json: 'resolveRanges']
}

pub struct LensSettings {
pub:
	implementations      bool = true
	references           bool = true
	show_zero_references bool               @[json: 'showZeroReferences']
	reference_kinds      ?[]DeclarationKind @[json: 'referenceKinds']
}

pub struct LensOptions {
pub:
	run       string       @[json: 'runnableCommand']
	debug     string       @[json: 'debugCommand']
	locations string       @[json: 'showReferencesCommand']
	display   LensSettings @[json: 'codeLens']
}

pub fn (o LensOptions) references_to(kind DeclarationKind) bool {
	if o.locations == '' || !o.display.references { return false }
	kinds := o.display.reference_kinds or { return kind != .field }
	return kind in kinds
}

pub fn (o LensOptions) runnables() bool {
	return o.run != '' || o.debug != ''
}

pub fn (o LensOptions) provider() ?ResolveProvider {
	if o.locations != '' { return ResolveProvider{true} }
	if o.runnables() { return ResolveProvider{} }
	return none
}

pub enum LensKind {
	implementation
	contract
	reference
}

pub struct LensData {
pub:
	source FileAnchor @[required]
	kind   LensKind   @[required]
}

pub struct DeferredLens[R] {
pub:
	range R @[required]
	data  ?LensData
}

pub struct Command[T] {
pub:
	title     string
	command   string
	arguments [1]T
}

pub struct CodeLens[T] {
pub:
	range   Range
	command Command[T]
}

pub fn CodeLens.new[T](at Range, title string, id string, arg T) CodeLens[T] {
	action := Command[T]{title, id, [arg]!}
	return CodeLens[T]{at, action}
}

pub struct ExecuteCommandOptions {
pub:
	commands []string = [resolve_runnable]
}

pub struct RunnableAnchor {
pub:
	uri      string @[required]
	revision u64    @[required]
	offset   int    @[required]
}

pub struct ExecuteRunnableParams {
pub:
	command   string            @[required]
	arguments [1]RunnableAnchor @[required]
}

pub struct RunPlan {
	CompilerInvocation
pub:
	document DocumentVersion @[json: 'textDocument']
}

pub struct LensLocations {
pub:
	uri        string
	position   Position
	locations  []Location
	interfaces ?[]string
}

pub fn (targets LensLocations) lens(at Range, kind LensKind,
	options LensOptions) ?CodeLens[LensLocations] {
	title := targets.title(kind, options.display)?
	return CodeLens.new(at, title, options.locations, targets)
}

fn (targets LensLocations) title(kind LensKind,
	settings LensSettings) ?string {
	count := targets.locations.len
	show_zero := kind == .reference && settings.show_zero_references
	if count == 0 && !show_zero { return none }
	if names := targets.interfaces {
		pair := count == 2 && names[0] != names[1]
		if count == 1 || pair { return 'implements ' + names.join(', ') }
		return 'implements ${count} interfaces'
	}
	suffix := if count == 1 { '' } else { 's' }
	return '${count} ${kind}${suffix}'
}
