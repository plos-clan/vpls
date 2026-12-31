module server

import strings
import modules.vfs { FileId, SourceFiles, UriFilter }
import modules.lexer { Pattern }
import modules.ast { ImportSummary }
import modules.project { CapturedFile, FileBatch }
import modules.analysis { OutlineScanner, OutlineSource, Symbol }
import modules.task { Control }
import modules.lsp {
	InputRange,
	Location,
	SymbolAnchor,
	SymbolDocument,
	SymbolInformation,
	SymbolLabel,
	SymbolLocation,
	WorkspaceSymbol,
}
import modules.rpc { ArrayOutput, Fault, Payload }
import modules.text { ContentStamp, Position, PositionCursor, Range }

struct WorkspaceSymbolSearch {
	Pattern
	Control
mut:
	items ArrayOutput
}

interface IndexedSymbols {
	search(mut query WorkspaceSymbolSearch) !
	resolve(label SymbolLabel, anchor SymbolAnchor) !Range
}

struct CachedSymbols {
	uri     string
	data    IndexedSymbols
	cost    uint
	imports &ImportSummary = ast.no_imports
}

struct SymbolCatalog {
mut:
	options  lsp.SymbolOptions
	deferred bool
	budget   uint = 12 * 1024 * 1024
	entries  SourceFiles[CachedSymbols]
	bytes    uint
}

fn (mut c SymbolCatalog) header(uri string) ?&ImportSummary {
	entry := c.entries[uri] or { return none }
	return entry.imports
}

fn (mut c SymbolCatalog) include(entry CachedSymbols) {
	if c.bytes >= c.budget || entry.cost > c.budget - c.bytes { return }
	if entry.uri in c.entries { return }
	c.entries[entry.uri] = entry
	c.bytes += entry.cost
}

fn (mut c SymbolCatalog) remove(uri string) {
	memo := c.entries.take(uri) or { return }
	c.bytes -= memo.cost
}

fn (mut c SymbolCatalog) retain(sources UriFilter) {
	for entry in c.entries.prune(sources) { c.bytes -= entry.cost }
}

const invalid_symbol = Fault{.invalid_params, 'invalid workspace symbol'}
const stale_symbol = Fault{.content_modified, 'workspace symbol changed'}

struct SymbolRow[T] {
	name_end T
	parent   T
	kind     T
	line     T
	column   T
	end_line T
	end_col  T
}

struct SymbolTable[T] {
	names string
	rows  []SymbolRow[T]
}

@[inline]
fn (t &SymbolTable[T]) name(slot int) string {
	start := if slot == 0 { 0 } else { int(t.rows[slot - 1].name_end) }
	return t.names.substr_unsafe(start, int(t.rows[slot].name_end))
}

fn (t &SymbolTable[T]) label(slot int) SymbolLabel {
	row := t.rows[slot]
	parent := int(row.parent) - 1
	owner := if parent >= 0 { t.name(parent) } else { none }
	return SymbolLabel{t.name(slot), int(row.kind), owner}
}

fn (t &SymbolTable[T]) range_at(slot int) !Range {
	row := t.rows[slot]
	start := Position{int(row.line), int(row.column)}
	end := Position{int(row.end_line), int(row.end_col)}
	return Range{start, end}
}

struct FileSymbols[T] {
	uri   string
	stamp ContentStamp
mut:
	data T
}

fn (f &FileSymbols[T]) search(mut query WorkspaceSymbolSearch) ! {
	mut file := *f
	for slot in 0 .. file.data.rows.len {
		if query.checkpoint(slot) { return request_cancelled }
		if !query.contains(file.data.name(slot)) { continue }
		file.write(slot, mut query.items)!
	}
}

fn (mut f FileSymbols[T]) write(slot int, mut items ArrayOutput) ! {
	label := f.data.label(slot)
	if f.stamp == '' {
		location := Location{f.uri, f.data.range_at(slot)!}
		items.write(SymbolInformation{label, location})
		return
	}
	location := SymbolLocation[Range]{ uri: f.uri }
	anchor := SymbolAnchor{slot, f.stamp}
	items.write(WorkspaceSymbol[Range]{label, location, anchor, none})
}

fn (f &FileSymbols[T]) resolve(label SymbolLabel,
	anchor SymbolAnchor) !Range {
	if f.stamp != anchor.stamp { return stale_symbol }
	slot := anchor.slot
	if slot >= f.data.rows.len { return invalid_symbol }
	if f.data.label(slot) != label { return invalid_symbol }
	mut data := f.data
	return data.range_at(slot)
}

struct SymbolBuilder[T] {
	options lsp.SymbolOptions
mut:
	cursor PositionCursor
	names  strings.Builder
	rows   []SymbolRow[T]
}

fn (mut b SymbolBuilder[T]) write(row Symbol) ! {
	b.names.write_string(row.name)
	range := b.cursor.range_at(row.start, row.end)!
	kind := b.options.kind(row.kind)
	b.rows << SymbolRow[T]{
		name_end: T(b.names.len)
		parent:   T(row.parent + 1)
		kind:     T(kind)
		line:     T(range.start.line)
		column:   T(range.start.character)
		end_line: T(range.end.line)
		end_col:  T(range.end.character)
	}
}

struct SymbolIndexer {
	OutlineScanner
	read &WorkspaceRead
}

fn (mut d SymbolIndexer) index(file OutlineSource) !CachedSymbols {
	size := file.text.content.len
	if size <= max_u8 { return d.table[u8](file) }
	if size <= max_u16 { return d.table[u16](file) }
	if u64(size) <= max_u32 { return d.table[u32](file) }
	return d.table[int](file)
}

fn (mut d SymbolIndexer) table[T](input OutlineSource) !CachedSymbols {
	documents := d.read.documents
	settings := &documents.symbols
	cursor := input.text.cursor(documents.encoding)
	mut builder := SymbolBuilder[T]{
		options: settings.options
		cursor:  cursor
	}
	tree := d.scan(input, mut builder)!
	imports := if entry := d.read.graph.files[input.uri] {
		entry.imports
	} else {
		ImportSummary.read(tree.root())
	}
	mut stamp := ContentStamp('')
	if settings.deferred { stamp = ContentStamp.new(input.text.content) }
	table := SymbolTable[T]{builder.names.str(), builder.rows}
	file := &FileSymbols[SymbolTable[T]]{input.uri, stamp, table}
	storage := uint(builder.rows.cap) * sizeof(SymbolRow[T])
	paths := uint(imports.paths.cap) * sizeof(ast.BuildImport)
	header := sizeof(*imports) + uint(imports.module_name.len) + paths
	bytes := uint(table.names.len + stamp.len) + sizeof(*file)
	cost := bytes + storage + header
	return CachedSymbols{input.uri, file, cost, imports}
}

fn (i &SymbolIndexer) open(id FileId) !IndexedSymbols {
	mut d := i.read.documents
	view := d.project_view(id)!
	rows := d.files.symbols(view, .full)!.items
	cursor := view.text.cursor(d.encoding)
	doc := SymbolDocument{d.symbols.options, rows, cursor}
	stamp := if d.symbols.deferred { d.files.stamp(view) } else { '' }
	return &FileSymbols[SymbolDocument]{view.uri, stamp, doc}
}

fn (i &SymbolIndexer) prepare() ! {
	mut cache := i.read.graph
	if cache.warmed { return }
	mut d := i.read.documents
	mut catalog := &d.symbols
	if catalog.options.is_empty() { return }
	if catalog.bytes >= catalog.budget { return }
	mut files := []string{}
	for slot, uri in cache.local {
		d.files.poll(slot)!
		if uri in catalog.entries { continue }
		if d.store.find(uri, .loaded) != none { continue }
		if files.len == 0 { d.indexing.stage('Indexing symbols')! }
		files << uri
	}
	pending := FileBatch{files, d.workspace_source.workers}
	batches := pending.collect[CachedSymbols, &SymbolIndexer](i)!
	for batch in batches {
		for entry in batch { catalog.include(entry) }
	}
	d.files.poll(0)!
	cache.warmed = true
}

fn (i &SymbolIndexer) read_batch(batch FileBatch) ![]CachedSymbols {
	read := i.read
	d := read.documents
	available := d.symbols.budget - d.symbols.bytes
	budget := available / uint(batch.workers)
	scanner := OutlineScanner{ Control: d.files.Control }
	mut reader := SymbolIndexer{scanner, read}
	mut files := []CachedSymbols{cap: batch.uris.len}
	mut bytes := uint(0)
	for uri in batch.uris {
		reader.poll(0)!
		file := reader.input(uri, none) or { continue }
		entry := reader.index(file) or { break }
		bytes += entry.cost
		if bytes > budget { break }
		files << entry
	}
	return files
}

fn (mut i SymbolIndexer) symbols(uri string) !IndexedSymbols {
	mut d := i.read.documents
	d.files.poll(0)!
	id := d.store.id(uri)
	if id != none && d.store.is_open(id) { return i.open(id)! }
	if cached := d.symbols.entries[uri] { return cached.data }
	input := i.input(uri, id) or { return stale_symbol }
	file := i.index(input)!
	d.symbols.include(file)
	return file.data
}

fn (i &SymbolIndexer) input(uri string, id ?FileId) !OutlineSource {
	read := i.read
	file := read.files[uri] or { CapturedFile{} }
	documents := read.documents
	snapshot := documents.store.disk(id) or {
		content := file.disk or { documents.workspace_source.read(uri)! }
		text.Snapshot.new(content)!
	}
	return documents.files.outline(uri, snapshot, file.syntax)
}

fn (mut i SymbolIndexer) visit(uri string, mut q WorkspaceSymbolSearch) ! {
	file := i.symbols(uri) or {
		if err !is Fault { return err }
		fault := err as Fault
		if fault == stale_symbol { return }
		return err
	}
	file.search(mut q)!
}

fn SymbolIndexer.search(mut session Session, request Call) !Payload {
	params := request.arguments[lsp.WorkspaceSymbolParams]()!
	mut d := &session.documents
	if d.symbols.options.is_empty() {
		return Payload.from([]SymbolInformation{})
	}
	read := WorkspaceRead.open(mut d, .symbols)!
	mut indexer := SymbolIndexer{d.files.OutlineScanner, &read}
	indexer.prepare()!
	mut query := WorkspaceSymbolSearch{
		Pattern: Pattern.folded(params.query)
		Control: request.Control
	}
	for uri in read.graph.local { indexer.visit(uri, mut query)! }
	return query.items.finish()
}

fn SymbolIndexer.resolve(mut session Session, request Call) !Payload {
	symbol := request.arguments[WorkspaceSymbol[InputRange]]()!
	if range := symbol.location.range {
		range.range() or { return invalid_symbol }
		return request.params or { return invalid_symbol }
	}
	if !session.documents.symbols.deferred { return invalid_symbol }
	anchor := symbol.data or { return invalid_symbol }
	if anchor.slot < 0 { return invalid_symbol }
	uri := symbol.location.uri
	read := WorkspaceRead.open(mut session.documents, .symbols)!
	if !read.graph.local.includes(uri) { return stale_symbol }
	scanner := session.documents.files.OutlineScanner
	mut indexer := SymbolIndexer{scanner, &read}
	file := indexer.symbols(uri)!
	label := symbol.SymbolLabel
	range := file.resolve(label, anchor)!
	location := SymbolLocation[Range]{uri, range}
	item := WorkspaceSymbol[Range]{label, location, anchor, symbol.tags}
	return Payload.from(item)
}
