module hir

import modules.ast { BuildImport, DeclarationKind, Passing, ReferenceName }
import modules.lexer { Identifier }
import modules.syntax { Element, Kind, Tree, Walk }
import modules.sequence { SortedStrings, partition_point }

@[flag]
pub enum Modifiers as u16 {
	exported
	mutable
	payload
	conditional
	method
	scoped
	parameterized
	flag_enum
	attribute
	options
	no_return
	incomplete
}

pub fn Modifiers.read(node Element) Modifiers {
	mut flags := Modifiers.zero()
	variant := node.kind == .sum_variant
	access := node.kind in [.member_section, .field_declaration]
	for child in node.children() {
		token := child.token
		if variant && token == .left_paren { flags.set(.payload) }
		local := access && token == .identifier && child.matches('module_mut')
		if token == .kw_mut || local { flags.set(.mutable) }
		if token == .kw_pub { flags.set(.exported) }
		if child.kind == .receiver { flags.set(.method) }
		if child.kind != .attribute_list { continue }
		flags |= Modifiers.attributes(node.kind, child)
	}
	proof := flags.has(.method) || node.kind == .interface_method
	checked := proof || node.kind == .interface_declaration
	if checked && !node.has_complete_header() { flags.set(.incomplete) }
	return flags
}

fn Modifiers.attributes(kind Kind, list Element) Modifiers {
	mut flags := Modifiers.zero()
	if list.contains(.attribute_condition) { flags.set(.conditional) }
	for attr in list.children() {
		if attr.kind != .attribute { continue }
		name := ast.Name.spelling(attr) or { continue }
		key := name.borrowed_text()
		if key == 'noreturn' { flags.set(.no_return) }
		flag := kind == .enum_declaration && key == 'flag'
		if flag { flags.set(.flag_enum) }
		if kind != .struct_declaration { continue }
		if key == 'params' { flags.set(.options) }
		if key == 'attribute' { flags.set(.attribute) }
	}
	return flags
}

pub enum DeclarationRole as u8 {
	ordinary
	provider
	contract
	program
	test
}

pub fn DeclarationRole.entry(mode ast.RunMode) DeclarationRole {
	return match mode {
		.program { DeclarationRole.program }
		.test { .test }
	}
}

pub fn DeclarationRole.of(node Element, name string,
	direct bool) DeclarationRole {
	match node.kind {
		.interface_declaration, .interface_method { return .contract }
		.struct_declaration, .union_declaration { return .provider }
		.enum_declaration, .sum_declaration { return .provider }
		.type_declaration { return .provider }
		.function_declaration {}
		else { return .ordinary }
	}
	if node.lookup(.receiver) != none {
		if !Identifier.unescape(name).is_identifier() { return .ordinary }
		return .provider
	}
	if !direct { return .ordinary }
	role := match true {
		name == 'main' { DeclarationRole.program }
		name.starts_with('test_') { DeclarationRole.test }
		else { return .ordinary }
	}
	if !node.has_complete_header() { return .ordinary }
	if node.lookup(.generic_parameters) != none { return .ordinary }
	flags := Modifiers.read(node)
	if flags.has(.conditional) { return .ordinary }
	params := node.lookup(.declaration_parameters) or { return .ordinary }
	if params.lookup(.parameter) != none || node.lookup(.block) == none {
		return .ordinary
	}
	form := ReturnForm.from(node)
	if form in [.fallible_void, .optional_void] {
		return if role == .test { role } else { .ordinary }
	}
	if form != .procedure { return .ordinary }
	if role == .test { return role }
	module_name := node.tree.root().module_name()
	if module_name in ['', 'main'] { return role }
	return .ordinary
}

pub struct Import {
	BuildImport
pub:
	alias    string
	symbols  SortedStrings
	complete bool = true
}

@[heap; noinit]
pub struct TypeParameters {
pub:
	names  []string
	bounds []?&TypeHint
}

const empty_parameters = &TypeParameters{}

type SharedItemFacts = &ItemFacts

type DeclarationType = &ConstantType | &TypeHint | &ResultTypes

@[heap]
struct ItemFacts {
pub:
	imported   ?&Import
	method     ?&MethodHint
	formals    []Formal
	returns    ReturnForm
	choices    ?&TypeArguments
	parameters ?&TypeParameters = ?&TypeParameters(empty_parameters)
}

const empty_facts = &ItemFacts{}

pub struct Item {
	SharedItemFacts = empty_facts
	type_data       ?DeclarationType
pub:
	kind      Kind
	names     []string
	parent    int = -1
	modifiers Modifiers
}

pub fn (i &Item) typ[T]() ?&T {
	typ := i.type_data?
	if typ is &T { return typ }
	return none
}

pub fn (i &Item) formal_at(slot int) ?Formal {
	if slot < i.formals.len { return i.formals[slot] or { none } }
	if i.formals.len == 0 { return none }
	last := i.formals.last()
	return if last.passing == .variadic { last } else { none }
}

pub fn (a Item) == (other Item) bool {
	if a.kind != other.kind || a.parent != other.parent { return false }
	if a.modifiers != other.modifiers { return false }
	if a.names != other.names { return false }
	if a.type_data != other.type_data {
		if a.typ[TypeHint]() != other.typ[TypeHint]() { return false }
		if a.typ[ResultTypes]() != other.typ[ResultTypes]() { return false }
		constant := a.typ[ConstantType]()
		if constant != other.typ[ConstantType]() { return false }
	}
	left, right := a.SharedItemFacts, other.SharedItemFacts
	return voidptr(left) == voidptr(right) || *left == *right
}

pub fn (i &Item) is_template() bool {
	if i.kind != .function_declaration { return false }
	params := i.parameters or { return false }
	if params.names.len > 0 { return true }
	method := i.method or { return false }
	return method.kind == .parameterized
}

pub fn (i &Item) is_function() bool {
	kind := DeclarationKind.from(i.kind) or { return false }
	return kind in [.function, .method]
}

pub fn (i &Item) declaration_kind() ?DeclarationKind {
	if i.choices != none { return .sum_type }
	kind := DeclarationKind.from(i.kind)?
	if kind == .function && i.modifiers.has(.method) { return .method }
	return kind
}

pub fn (i &Item) shares_namespace(other &Item) bool {
	if i.parent != other.parent { return false }
	left := i.method or { return other.method == none }
	right := other.method or { return false }
	return left.receiver.name == right.receiver.name
}

pub fn (i &Item) is_foreign() bool {
	return i.names.len == 1 && i.names[0].starts_with('C.')
}

pub fn (i &Item) identifier(slot int) string {
	name := i.names[slot]
	if name.starts_with('C.') { return name.all_after('.') }
	return Identifier.unescape(name)
}

pub fn (i &Item) nominal_receiver() ?string {
	method := i.method?
	if method.receiver.shape.dereferenced().head() != .nominal { return none }
	receiver := method.receiver
	if receiver.qualifier == 'C' { return 'C.' + receiver.name }
	return receiver.name
}

pub fn (i &Item) accepts_method_shape(method &Item) bool {
	if method.modifiers.has(.incomplete) { return false }
	if i.returns == .unverified || i.returns != method.returns { return false }
	if i.formals.len != method.formals.len { return false }
	passing := method.receiver_passing()
	return passing == .value || passing == i.receiver_passing()
}

fn (i &Item) receiver_passing() Passing {
	if receiver := i.method { return receiver.passing }
	return if i.modifiers.has(.mutable) { Passing.writable } else { .value }
}

pub fn (i &Item) is_member() bool {
	return i.modifiers.has(.method) || i.parent >= 0
}

pub fn (i &Item) module_local() bool {
	if i.kind in [.global_binding, .foreign_function] { return false }
	return !i.is_member() && !i.modifiers.has(.exported)
}

pub struct Span {
pub:
	start int
	end   int
}

pub fn (s Span) < (other Span) bool {
	if s.start != other.start { return s.start < other.start }
	return s.end < other.end
}

fn Span.trimmed(node Element) Span {
	return Span{node.start, node.trimmed_end()}
}

pub fn (s Span) text(content string) string {
	return content.substr_unsafe(s.start, s.end)
}

pub fn (s Span) shift(offset int) Span {
	return Span{s.start + offset, s.end + offset}
}

pub fn (s Span) contains(other Span) bool {
	return s.start <= other.start && other.start < s.end && other.end <= s.end
}

pub fn (s Span) exact(tree &Tree, kind Kind) ?Element {
	mut walk := tree.root().children()
	for {
		node := walk.enclosing(s.start, s.end)?
		if node.kind == kind && node.start == s.start && node.end == s.end {
			return node
		}
	}
	return none
}

pub fn (s Span) same_content(prior Span, text string, old string) bool {
	if s.start != prior.start { return false }
	if s.end == prior.end { return s.text(text) == prior.text(old) }
	end := int_min(s.end, prior.end)
	common := Span{s.start, end}
	if common.text(text) != common.text(old) { return false }
	if s.end > end { return Span{end, s.end}.text(text).is_blank() }
	return Span{end, prior.end}.text(old).is_blank()
}

pub struct ParameterSite {
	Span
pub:
	name Span
}

pub struct SignatureSpan {
	Span
pub:
	with_members int
}

fn SignatureSpan.read(node Element) SignatureSpan {
	mut start := node.end
	mut last := node
	mut members := 0
	for child in node.children() {
		if child.kind == .member_list { members = child.trimmed_end() }
		if child.kind in [.block, .member_list] { break }
		if child.kind == .attribute_list { continue }
		if child.kind == .token && child.token.is_trivia() { continue }
		start = int_min(start, child.start)
		last = child
	}
	end := if start == node.end { node.start } else { last.trimmed_end() }
	header := Span{int_min(start, end), end}
	return SignatureSpan{header, int_max(end, members)}
}

@[noinit]
pub struct Origin {
	sites []Span @[required]
pub:
	name_count    int
	range         Span
	signature     SignatureSpan
	documentation Span
	formals       []ParameterSite
}

fn (o Origin) shifted(sites []Span, offset int) Origin {
	header := o.signature
	full := header.with_members + offset
	signature := SignatureSpan{header.Span.shift(offset), full}
	mut docs := o.documentation
	if docs.end > 0 { docs = docs.shift(offset) }
	return Origin{
		...o
		sites:         sites
		range:         o.range.shift(offset)
		signature:     signature
		documentation: docs
	}
}

pub fn (o &Origin) next_use(text string,
	name ReferenceName, hit int) ?int {
	if hit >= o.range.end { return hit }
	start := o.range.start
	at := if hit < start { name.find(text, start)? } else { hit }
	if o.name_count != 1 { return at }
	site := Span{at, at + name.len}
	if site != o.sites[0] { return at }
	return name.find(text, site.end)
}

fn (o &Origin) selections(kind SymbolKind) []Span {
	return match kind {
		.declaration { o.sites[..o.name_count] }
		.parameter { o.sites[o.name_count..] }
		.local { []Span{} }
	}
}

pub fn (o &Origin) selection(kind SymbolKind, slot int) ?Span {
	return o.selections(kind)[slot] or { none }
}

@[heap; noinit]
pub struct Declarations {
pub:
	module_name       string
	items             []Item
	top_names         int
	imports_complete  bool = true
	imports           []&Import
	aliases           map[string][]int
	selected          map[string][]int
	has_templates     bool
	globals           []int
	foreign           []int
	container_methods []int
}

fn Declarations.from(name string, items []Item) SharedDeclarations {
	mut imports := []&Import{}
	mut selected := map[string][]int{}
	mut aliases := map[string][]int{}
	mut templates := false
	mut globals := []int{}
	mut foreign := []int{}
	mut methods := []int{}
	mut complete := true
	mut names := 0
	for slot, item in items {
		flags := item.modifiers
		external := item.is_foreign()
		if external { foreign << slot }
		if external || flags.has(.scoped) { continue }
		if item.kind == .global_binding { globals << slot }
		if item.is_template() { templates = true }
		if flags.has(.method) {
			if item.nominal_receiver() == none { methods << slot }
			continue
		}
		names += item.names.len
		if item.kind != .import_declaration { continue }
		if item.imported == none { complete = false }
		imported := item.imported or { continue }
		slot_id := imports.len
		imports << imported
		aliases[imported.alias] << slot_id
		for symbol in imported.symbols { selected[symbol] << slot_id }
		complete = complete && imported.complete
	}
	return &Declarations{
		module_name:       name.clone()
		items:             items
		top_names:         names
		imports_complete:  complete
		imports:           imports
		selected:          selected
		aliases:           aliases
		has_templates:     templates
		globals:           globals
		foreign:           foreign
		container_methods: methods
	}
}

pub type SharedDeclarations = &Declarations

@[noinit]
pub struct Surface {
pub:
	SharedDeclarations = &Declarations{}
	origins            []Origin
}

pub fn (s &Surface) region_origin(slot int) ?&Origin {
	if slot < 0 || slot >= s.items.len { return none }
	if SurfaceNode.of(s.items[slot].kind) != .region { return none }
	return &s.origins[slot]
}

pub fn (s &Surface) region_node(id BodyId, mut walk Walk) ?Element {
	slot := int(id) - 1
	origin := s.region_origin(slot)?
	span := origin.range
	node := walk.at_offset(span.start, s.items[slot].kind)?
	return if node.end == span.end { node } else { none }
}

fn (s &Surface) first_at(offset int) int {
	before := fn (row Origin, at int) bool { return row.range.start < at }
	return partition_point(s.origins, offset, before)
}

pub fn Surface.lower(tree &Tree) Surface {
	element := tree.root()
	children := element.children()
	mut count, mut parameters := 0, 0
	for decl in children {
		if decl.kind == .token { continue }
		count++
		if args := decl.lookup(.declaration_parameters) {
			parameters += args.children().count_nodes()
			continue
		}
		members := decl.lookup(.member_list) or { continue }
		count += members.children().count_nodes()
	}
	mut lowering := Lowering{
		items:      []Item{cap: count}
		origins:    []Origin{cap: count}
		spans:      []Span{cap: count}
		labels:     []string{cap: count}
		formals:    []Formal{cap: parameters}
		parameters: []ParameterSite{cap: parameters}
	}
	root := Scope{ parent: -1, walk: children }
	lowering.walk(root)
	name := element.module_name()
	return Surface{Declarations.from(name, lowering.items), lowering.origins}
}

pub fn (s &Surface) revise(before &Tree, after &Tree) Surface {
	if before.source == after.source { return *s }
	change := after.revision(before)
	start := s.first_at(change.start)
	mut lowering := Lowering{ start: start }
	lowering.walk(Scope{ parent: -1, walk: change.nodes })
	boundary := change.before
	mut stop := s.first_at(boundary + int(change.tail == none))
	aligned := start + lowering.items.len == stop
	past := s.origins.len
	missing := stop < past && s.origins[stop].range.end == boundary
	if change.tail != none && (!aligned || missing) {
		lowering.walk(Scope{ parent: -1, walk: change.tail })
		stop = past
	}
	items := lowering.revised(s.items, lowering.items, stop)
	shift := change.after - boundary
	if shift != 0 && stop < past {
		lowering.relocate(s.origins[stop..], shift)
		stop = past
	}
	origins := lowering.revised(s.origins, lowering.origins, stop)
	name := after.root().module_name()
	same_items := items.data == s.items.data && items.len == s.items.len
	if same_items && name == s.module_name {
		return Surface{s.SharedDeclarations, origins}
	}
	return Surface{Declarations.from(name, items), origins}
}
