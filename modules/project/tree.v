module project

import modules.vfs { Path }
import modules.ast { ImportSummary }
import modules.parser { ParseBuffer }
import modules.lexer { Scanner }
import os
import strings
import v.vmod

enum Completeness {
	partial
	complete
}

fn (policy Completeness) recover(failure IError) ! {
	if policy == .complete { return failure }
}

@[heap]
struct SourceTree {
	SourceEnvironment
	inputs   SourceInputs
	overlays OverlayEntries
	policy   Completeness
	index    ?&DirectoryCache
mut:
	sources     CapturedSources
	listings    SourceDirectories
	packages    map[Path]Package
	inventories map[string]&SourceInventory
}

fn (mut c SourceTree) listing(path Path) !DirectoryListing {
	if listing := c.listings[path] { return listing }
	canonical := c.fs.canonical(path)!
	listing := c.known(canonical)!
	if canonical != path { c.listings[path] = listing }
	return listing
}

fn (mut c SourceTree) known(path Path) !DirectoryListing {
	if listing := c.listings[path] { return listing }
	listing := DirectoryListing.at(c.fs, path, c.policy)!
	c.listings[path] = listing
	return listing
}

fn (mut c SourceTree) enclosing(dir DirectoryListing) !DirectoryListing {
	mut listing := dir
	for !listing.entries.includes('v.mod') {
		if listing.entries.includes('.v.mod.stop') { return dir }
		parent := listing.path.dir()
		if parent == '' { return dir }
		listing = c.known(parent)!
	}
	return listing
}

fn (mut c SourceTree) package(dir DirectoryListing) !Package {
	if known := c.packages[dir.path] { return known }
	if !dir.entries.includes('v.mod') {
		layout := ModuleLayout{ base: dir.path }
		return Package{ sources: layout }
	}
	path := dir.path.join('v.mod')
	content := c.disk(path.uri()!) or { c.fs.read(path)! }
	manifest := Package.parse_manifest(content)!
	root := dir.path.relative(manifest.base_url)
	base := c.listing(root)!.path
	mut subdirs := Roots{}
	for name in manifest.unknown['subdirs'] {
		subdir := base.relative(name)
		if !c.is_directory(subdir)! { continue }
		subdirs << c.fs.canonical(subdir)!
	}
	layout := ModuleLayout{base, subdirs}
	package := Package{layout, manifest.workspaces}
	c.packages[dir.path] = package
	return package
}

fn (mut c SourceTree) module_directory(base Path) !Path {
	owner := c.enclosing(c.known(base)!)!
	if c.package(owner)!.sources.base == base { return owner.path }
	return base
}

fn (mut c SourceTree) import_layout(path Path) !ModuleLayout {
	layout := c.package(c.known(path)!)!.sources
	if layout.base == path { return layout }
	owner := c.enclosing(c.known(layout.base)!)!
	return c.package(owner)!.sources.owner(layout.base)
}

fn (mut c SourceTree) member_paths(root Path, pattern string) ![]Path {
	if pattern == '' { return [] }
	raw := Path.from_manifest(pattern)
	wild := raw.index_any('*?[')
	mut start := raw.len
	if wild >= 0 { start = raw[..wild].last_index_u8(`/`) + 1 }
	base := root.anchor(raw[..start])!
	if !c.is_directory(base)! { return [] }
	mut paths := [c.listing(base)!.path]
	if wild < 0 { return paths }
	for part in raw[start..].split('/') {
		if part in ['', '.'] { continue }
		paths = c.expand_part(part, mut paths)!
	}
	return paths
}

fn (mut c SourceTree) expand_part(part string, mut paths []Path) ![]Path {
	mut matches := []Path{}
	mut seen := map[Path]bool{}
	glob := part.contains_any('*?[')
	for i := 0; i < paths.len; i++ {
		c.inputs.control.poll(0)!
		path := paths[i]
		if path in seen { continue }
		seen[path] = true
		if glob {
			c.known(path)!.expand(part, mut matches, mut paths)!
			continue
		}
		child := path.anchor(part)!
		if c.is_directory(child)! { matches << c.listing(child)!.path }
	}
	return matches
}

fn (c &SourceTree) is_directory(path Path) !bool {
	kind := c.fs.kind(path) or {
		if os.is_not_exist(err) { return false }
		return err
	}
	return kind.has(.directory)
}

fn (mut c SourceTree) directories_in(root Path,
	filter DirectoryFilter) ![]Path {
	mut dirs := c.source_dirs(root, filter)!
	if c.overlays.len == 0 { return dirs }
	dirs = dirs.clone()
	for directory, _ in c.overlays {
		if !root.encloses(directory) { continue }
		dirs << Path(directory[root.len..].trim_left('/'))
	}
	return dirs
}

fn (mut c SourceTree) source_dirs(root Path,
	filter DirectoryFilter) ![]Path {
	if cache := c.index {
		if prior := cache.paths[root] { return prior }
	}
	mut walk := DirectoryWalk{ root: root, filter: filter }
	walk.scan('', mut c)!
	if walk.pending.len == 0 { return walk.dirs }
	if paths := c.indexed(root) { return paths }
	for walk.pending.len > 0 {
		c.inputs.control.poll(0)!
		relative := walk.pending.pop()
		walk.scan(relative, mut c) or { c.policy.recover(err)! }
	}
	return walk.dirs
}

fn (c &SourceTree) indexed(root Path) ?[]Path {
	fs := c.fs
	if fs !is DirectoryIndex { return none }
	control := c.inputs.control
	paths := fs.source_dirs(root, control)?
	if mut cache := c.index {
		if cache.watched.includes(root) { cache.paths[root] = paths }
	}
	return paths
}

fn (mut c SourceTree) collect(layout ModuleLayout) !&SourceInventory {
	if ready := c.inventories[layout.base] { return ready }
	mut scan := SourceScan{
		control:  c.inputs.control
		overlays: c.overlays
	}
	scan.collect(layout, mut c)!
	c.inventories[layout.base] = scan.result
	return scan.result
}

fn (mut c SourceTree) file(uri string) !&ImportSummary {
	c.inputs.control.poll(0)!
	if prior := c.cached(uri) { return prior }
	mut disk := c.disk(uri)
	if disk == none && c.needs_disk(uri)! { disk = c.read(uri)! }
	content := c.inputs.overlay(uri) or { disk or { '' } }
	file := c.inputs.capture(uri, content, disk)!
	c.sources[uri] = file
	return file.imports
}

fn (mut c SourceTree) cached(uri string) ?&ImportSummary {
	if known := c.sources[uri] { return known.imports }
	mut cache := c.inputs.headers?
	header := cache.header(uri)?
	if uri in c.inputs.overlays { return none }
	c.sources[uri] = CapturedFile{ imports: header }
	return header
}

fn (mut c SourceTree) needs_disk(uri string) !bool {
	if !uri.starts_with('file:') { return false }
	if uri !in c.inputs.overlays { return true }
	if c.policy == .complete || c.inputs.headers != none { return false }
	path := Path.from_uri(uri)!
	dir := c.known(path.dir())!
	return dir.entries.includes(path.name())
}

fn (c &SourceTree) disk(uri string) ?string {
	if c.policy == .complete { return none }
	store := c.inputs.store
	return store.disk(store.id(uri)?)?.content
}

fn (mut c SourceTree) prefetch(uris []string) ! {
	if c.inputs.cache == none || uris.len <= 1 { return }
	mut files := []string{cap: uris.len}
	for slot, uri in uris {
		c.inputs.control.poll(slot)!
		if uri in c.inputs.overlays || c.cached(uri) != none { continue }
		if c.inputs.store.id(uri) == none { files << uri }
	}
	pending := FileBatch{files, c.workers}
	batches := pending.collect[CapturedFile, &SourceTree](&c)!
	mut start := 0
	for batch in batches {
		for slot, file in batch { c.sources[files[start + slot]] = file }
		start += batch.len
	}
}

fn (c &SourceTree) read_batch(files FileBatch) ![]CapturedFile {
	control := c.inputs.control
	mut buffer := ParseBuffer{ limit: c.inputs.parsing.limit }
	mut batch := []CapturedFile{cap: files.uris.len}
	for uri in files.uris {
		control.poll(0)!
		content := c.read(uri)!
		batch << c.parse(content, mut buffer)!
	}
	return batch
}

fn (c &SourceTree) parse(code string,
	mut buffer ParseBuffer) !CapturedFile {
	control := c.inputs.control
	if c.inputs.headers != none {
		header := buffer.imports(code, control)!
		imports := ImportSummary.read(header.tree.root())
		return CapturedFile{ imports: imports }
	}
	syntax := buffer.source(code, .declarations, control)!
	imports := ImportSummary.read(syntax.tree.root())
	return CapturedFile{code, syntax, imports}
}

struct Package {
	sources ModuleLayout
	members []string
}

fn Package.parse_manifest(content string) !vmod.Manifest {
	mut scan := Scanner{ source: content }
	mut source := strings.new_builder(content.len)
	mut previous_word := false
	for {
		token := scan.next() or { break }
		kind := token.kind
		if kind.is_trivia() { continue }
		word := kind.is_word() || kind == .number
		if word && previous_word { source.write_u8(` `) }
		previous_word = word
		source.write_string(content.substr_unsafe(token.start, token.end))
	}
	if scan.finish().len != 0 { return error('invalid manifest token') }
	if source.len == 0 { return vmod.Manifest{} }
	return vmod.decode(source.str())
}
