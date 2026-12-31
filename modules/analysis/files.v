module analysis

import modules.task { Cancellation, Control }
import modules.storage { Cache, Retention }
import modules.hir { Registry, Span }
import modules.vfs { FileId, Store, View }
import modules.parser { EntryPoint, Parse, ParseBuffer }
import modules.ast { ImportSummary }
import modules.syntax { Tree }
import modules.project { SourceCache, SourceInputs, Module }
import modules.text
import modules.resolve { Diagnostics, SemanticDiagnostic }

pub enum FileRead {
	file
	declarations
	transient
}

type FileEntry = storage.CacheEntry[FileMemo]

struct FileMemo {
mut:
	registry    Registry
	stamp       text.ContentStamp
	view        View
	header_tree ?&Tree
	parsed      ?&Parse
	checked     ?&Diagnostics
	queries     ?&Regions
	imports     ?&ImportSummary
	outline     ?Outline
	colors      ?ColorIndex
	repairs     [2]&DelimiterPlan = [no_delimiters, no_delimiters]!
}

fn (m &FileMemo) cache_cost() uint {
	mut bytes := uint(m.view.text.content.len) + 1
	if index := m.colors {
		bytes += uint(index.items.cap) * sizeof(ColorLiteral)
		bytes += uint(index.constructors) * sizeof(ColorConstructor)
	}
	if header := m.header_tree { bytes += header.packed_bytes() }
	for plan in m.repairs {
		bytes += uint(plan.edits.cap) * sizeof(text.Replacement)
	}
	outline := m.outline or { return bytes }
	rows := uint(outline.items.cap) * sizeof(Symbol)
	return bytes + rows + uint(outline.entries.cap) * sizeof(int)
}

fn (m &FileMemo) matches(view View) bool {
	return voidptr(m.view.text) == voidptr(view.text)
}

fn (m &FileMemo) symbols(mode OutlineMode) ?Outline {
	outline := m.outline?
	if outline.mode == .entries && mode == .full { return none }
	return outline
}

fn (mut m FileMemo) parse(mode FileRead, mut s OutlineScanner) !File {
	s.poll(0)!
	input := m.view.text
	outline := mode == .declarations
	entry := if outline { EntryPoint.declarations } else { .file }
	previous := m.previous(entry)
	parsed := if old := previous {
		if old.tree.source == input.content { return File{input, old} }
		s.parsing.revise(old, input.content, s.Control)!
	} else {
		s.parsing.source(input.content, entry, s.Control)!
	}
	s.poll(0)!
	if mode != .transient || previous != none { m.publish(parsed) }
	return File{input, parsed}
}

fn (m &FileMemo) previous(entry EntryPoint) ?&Parse {
	if parsed := m.parsed {
		if parsed.entry == .file || parsed.entry == entry { return parsed }
	}
	if entry == .file { return m.queries?.parsed() }
	return none
}

fn (mut m FileMemo) publish(file &Parse) {
	if mut owner := m.queries {
		owner.input(file)
		owner.published = file
	}
	if old := m.parsed {
		if old.tree.source != file.tree.source { m.outline = none }
	}
	m.header_tree = none
	m.parsed = file
}

pub struct CheckedFile {
	File
pub:
	issues []SemanticDiagnostic
}

@[heap; noinit]
pub struct Files {
	OutlineScanner
	store &Store
mut:
	recency &Cache[FileMemo]   = &Cache[FileMemo]{}
	bodies  &Cache[RegionMemo] = &Cache[RegionMemo]{}
	files   map[FileId]&FileEntry
	pinned  map[FileId]bool
}

pub fn Files.new(store &Store) &Files {
	return &Files{ store: store }
}

fn (mut d Files) input(view View) &FileEntry {
	pinned := view.id in d.pinned || d.store.is_open(view.id)
	policy := if pinned { Retention.pinned } else { .evictable }
	mut memo := d.files[view.id] or {
		registry := Registry{ file: view.id }
		input := FileMemo{ registry: registry, view: view }
		created := d.recency.insert(input, policy)
		d.files[view.id] = created
		return created
	}
	memo.retain(policy)
	memo.touch()
	if view.version == none { memo.value.checked = none }
	if memo.value.matches(view) { return memo }
	if mut owner := memo.value.queries { owner.detach(memo.value.imports) }
	memo.value = FileMemo{
		view:     view
		registry: memo.value.registry
		parsed:   memo.value.parsed
		outline:  memo.value.outline
		checked:  memo.value.checked
	}
	memo.changed()
	return memo
}

pub fn (mut d Files) seed(sources project.CapturedSources) {
	for uri, file in sources {
		parsed := file.syntax
		if file.disk == none && parsed == none { continue }
		id := d.store.id(uri) or { continue }
		view := d.store.view(id) or { continue }
		content := view.text.content
		if file.disk != none && file.disk != content { continue }
		if parsed != none && parsed.tree.source != content { continue }
		mut memo := d.input(view)
		memo.value.imports = file.imports
		snapshot := parsed or { continue }
		old := memo.value.parsed
		if old != none && old.tree.source == content { continue }
		memo.value.publish(snapshot)
	}
}

pub fn (mut d Files) parse(view View, mode FileRead) !File {
	mut memo := d.input(view)
	return memo.value.parse(mode, mut d.OutlineScanner)
}

pub fn (d &Files) changed_at(view View) u64 {
	entry := d.files[view.id] or { return view.revision }
	if !entry.value.matches(view) { return view.revision }
	return entry.value.view.revision
}

pub fn (mut d Files) check(view View, base ?&Project) !CheckedFile {
	mut entry := d.input(view)
	open := view.version != none
	mode := if open { FileRead.file } else { .transient }
	file := entry.value.parse(mode, mut d.OutlineScanner)!
	snapshot := base or { return CheckedFile{file, []} }
	result := snapshot.diagnostics(view.id, file, entry.value.checked)!
	keep := open && file.syntax.clean() && d.parsing.limit > 0
	entry.value.checked = if keep { result } else { none }
	return CheckedFile{file, result.issues}
}

pub fn (mut d Files) delimiter_fix(view View, range Span) !text.Replacements {
	mut memo := d.input(view)
	parsed := memo.value.parse(.file, mut d.OutlineScanner)!.syntax
	slots := DiagnosticSlots.within(parsed.diagnostics, range)
	if slots.first == slots.end { return no_delimiters.edits }
	whole := DiagnosticSlots{0, parsed.diagnostics.len}
	key := int(slots == whole)
	cached := memo.value.repairs[key]
	if cached.slots == slots { return cached.edits }
	plan := slots.plan(parsed, mut d)!
	d.poll(0)!
	memo.value.repairs[key] = plan
	memo.changed()
	return plan.edits
}

pub fn (mut d Files) source(view View) !Source {
	mut memo := d.input(view)
	d.poll(0)!
	if owner := memo.value.queries { return Source{owner, view} }
	file := memo.value.parse(.declarations, mut d.OutlineScanner)!
	mut registry := memo.value.registry
	revision := registry.capture(file.syntax.tree)
	d.poll(0)!
	mut queries := &Regions{
		variant:  project.SourceFile.parse(view.uri)
		syntax:   file.syntax
		parsing:  d.parsing
		cache:    d.bodies
		revision: revision
	}
	queries.input(file.syntax)
	memo.value.registry = registry
	memo.value.queries = queries
	return Source{queries, view}
}

pub fn (mut d Files) imports(view View) !&ImportSummary {
	mut memo := d.input(view)
	if known := memo.value.imports { return known }
	tree := d.header(mut memo)!
	summary := ImportSummary.read(tree.root())
	memo.value.imports = summary
	return summary
}

pub fn (mut d Files) import_tree(view View) !&Tree {
	mut memo := d.input(view)
	return d.header(mut memo)
}

fn (mut d Files) header(mut memo FileEntry) !&Tree {
	value := &memo.value
	if header := value.header_tree { return header }
	content := value.view.text.content
	if file := value.parsed {
		if file.tree.source == content { return file.tree }
	}
	parsed := d.parsing.imports(content, d.Control)!
	if value.parsed == none && parsed.tree.source.len == content.len {
		memo.value.publish(parsed)
	} else {
		memo.value.header_tree = parsed.tree
	}
	memo.changed()
	return parsed.tree
}

pub fn (mut d Files) imports_unchanged(previous Source, view View) !bool {
	if voidptr(view.text) == voidptr(previous.view.text) { return true }
	current := d.imports(view)!
	observed := previous.queries.imports or {
		ImportSummary.read(previous.queries.syntax.tree.root())
	}
	return *current == *observed
}

pub fn (d &Files) inputs(headers ?project.ImportHeaders) SourceInputs {
	return SourceInputs{
		control:  d.Control
		store:    d.store
		overlays: d.store.overlays()
		cache:    SourceCache(d)
		headers:  headers
		parsing:  d.parsing
	}
}

pub fn (d &Files) summary(id ?FileId, content string) ?&ImportSummary {
	memo := d.files[id?] or { return none }
	value := &memo.value
	if value.view.text.content == content {
		if summary := value.imports { return summary }
	}
	file := value.parsed?
	if file.tree.source != content { return none }
	return ImportSummary.read(file.tree.root())
}

pub fn (mut d Files) stamp(view View) text.ContentStamp {
	mut memo := d.input(view)
	if memo.value.stamp != '' { return memo.value.stamp }
	memo.value.stamp = text.ContentStamp.new(view.text.content)
	return memo.value.stamp
}

pub fn (mut d Files) colors(view View, target ?ColorSelection) !ColorIndex {
	mut memo := d.input(view)
	if ready := memo.value.colors {
		range := target or { return ready }
		return ready.within(range)
	}
	mut index := ColorIndex{}
	if view.text.content.contains_any('#({') {
		file := memo.value.parse(.file, mut d.OutlineScanner)!
		if range := target { return range.locate(file, d.Control) }
		index = ColorIndex.read(&file, d.Control)!
	}
	memo.value.colors = index
	memo.changed()
	return index
}

pub fn (mut d Files) symbols(view View, mode OutlineMode) !Outline {
	mut memo := d.input(view)
	prior := memo.value.symbols(mode)
	old := memo.value.parsed
	if prior != none && old != none {
		d.poll(0)!
		if old.tree.source == view.text.content { return prior }
	}
	file := memo.value.parse(.declarations, mut d.OutlineScanner)!
	tree := file.syntax.tree
	scan := SymbolScan{d.Control, mode, view.revision}
	outline := if prior != none && old != none {
		scan.revise(prior, old.tree, tree)!
	} else {
		scan.collect(tree)!
	}
	memo.value.outline = outline
	memo.changed()
	return outline
}

pub fn (mut d Files) release(id FileId) {
	mut memo := d.files[id] or { return }
	memo.remove()
	if mut owner := memo.value.queries { owner.detach(memo.value.imports) }
	d.files.delete(id)
	if d.files.len == 0 { d.parsing.clear() }
}

fn (mut d Files) retain(ids map[FileId]bool) {
	for id in d.files.keys() {
		if id !in ids { d.release(id) }
	}
	d.pin(ids)
}

pub fn (d &Files) cached(id FileId) ?&Parse {
	memo := d.files[id] or { return none }
	return memo.value.parsed
}

pub fn (d &Files) len() int {
	return d.files.len
}

pub fn (d &Files) cache_limit() uint {
	return d.parsing.limit
}

pub fn (mut d Files) budget(bytes uint) {
	d.parsing.budget(bytes)
}

fn (mut d Files) pin(ids map[FileId]bool) {
	for id, _ in d.pinned {
		if id in ids { continue }
		mut entry := d.files[id] or { continue }
		open := d.store.is_open(id)
		if !open && d.store.disk(id) == none {
			d.release(id)
			continue
		}
		entry.retain(if open { Retention.pinned } else { .evictable })
	}
	for id, _ in ids {
		if mut entry := d.files[id] { entry.retain(.pinned) }
	}
	d.pinned = ids
}

fn (mut d Files) trim_bodies() {
	limit := d.parsing.limit
	for {
		mut entry := d.bodies.excess(limit) or { break }
		if reduced := entry.value.retained(limit) {
			entry.value = reduced
			entry.changed()
			continue
		}
		mut owner := entry.value.owner
		owner.remove(entry.value.id)
	}
}

pub fn (mut d Files) trim() []string {
	d.trim_bodies()
	mut removed := []string{}
	for {
		entry := d.recency.excess(d.parsing.limit) or { break }
		removed << entry.value.view.uri
		d.release(entry.value.view.id)
	}
	return removed
}

pub fn (mut d Files) cancel_with(token ?&Cancellation) {
	d.Control = Control{ token: token }
}

fn (mut d Files) clear() {
	d.parsing.clear()
	for id in d.files.keys() { d.release(id) }
	d = Files{ store: d.store, OutlineScanner: d.OutlineScanner }
}

pub fn (d &Files) outline(uri string, snapshot &text.Snapshot,
	parsed ?&Parse) OutlineSource {
	input := OutlineSource{parsed, none, uri, snapshot}
	id := d.store.id(uri) or { return input }
	memo := d.files[id] or { return input }
	file := memo.value.parsed or { return input }
	if file.tree.source != snapshot.content { return input }
	return OutlineSource{file, memo.value.symbols(.full), uri, snapshot}
}

pub fn (mut f Files) snapshot(inputs project.ModuleInputs,
	previous ?&Project) !&Project {
	f.trim_bodies()
	mut modules := []Module[Source]{cap: inputs.len}
	for group in inputs {
		sources := group.files.map(f.source(f.store.view(it)!)!)
		modules << Module[Source]{group.path, sources}
	}
	revision := f.store.changes(0).revision
	mut snapshot := Project.new(revision, modules, previous)!
	f.poll(0)!
	snapshot.world = snapshot.world.with_control(f.Control)
	return snapshot
}

pub struct OutlineSource {
	syntax ?&Parse
	rows   ?Outline
pub:
	uri  string         @[required]
	text &text.Snapshot @[required]
}

pub struct OutlineScanner {
	Control
mut:
	parsing &ParseBuffer = &ParseBuffer{ limit: 4 * 1024 * 1024 }
}

pub fn (mut s OutlineScanner) scan[T](src OutlineSource, mut out T) !&Tree {
	s.poll(0)!
	content := src.text.content
	parsed := src.syntax or {
		s.parsing.source(content, .declarations, s.Control)!
	}
	tree := parsed.tree
	if tree.source != content { return error('outline source changed') }
	if ready := src.rows {
		ready.write(mut out)!
		return tree
	}
	scan := SymbolScan{ Control: s.Control }
	scan.visit(tree.root().children(), 0, mut out)!
	return tree
}
