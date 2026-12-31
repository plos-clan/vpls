module project

import os
import modules.ast { ImportSummary, RunMode }
import modules.vfs { Path, FileId, Store }
import modules.text { EditBuffer }
import modules.parser { Parse, ParseBuffer }
import modules.task { Control }

pub enum WorkspaceScope {
	dependencies
	tests
	symbols
	consumers
	inventory
}

@[params]
pub struct WorkspaceInputs {
pub:
	index       ?&DirectoryCache
	directories Roots
	files       []string
	sources     SourceInputs
	scope       WorkspaceScope
	config      ?BuildConfig
}

pub struct SourceEnvironment {
	roots Roots
pub:
	fs       FileSystem @[required]
	implicit []Directory
	workers  int = 1
}

fn (env &SourceEnvironment) is_library(path Path) bool {
	for dir in env.implicit {
		root := Path(dir.path).dir()
		if root in env.roots && root.encloses(path) { return true }
	}
	return false
}

pub fn (env SourceEnvironment) read(uri string) !string {
	return env.fs.read(Path.from_uri(uri)!)
}

pub struct Discovery {
	SourceEnvironment
pub:
	config BuildConfig @[required]
}

pub fn Discovery.new(fs FileSystem, cfg BuildConfig,
	dirs []Path) !Discovery {
	mut paths := []Path{cap: dirs.len}
	for path in dirs {
		root := fs.canonical(Path.clean(path))!
		if root in paths { continue }
		kind := fs.kind(root)!
		if !kind.has(.directory) {
			return error('expected directory: ${path}')
		}
		paths << root
	}
	return Discovery{ fs: fs, config: cfg, roots: paths }
}

pub fn (env Discovery) entry_path(input Path) !Path {
	fs := env.fs
	if fs is EntryNames { return fs.entry_path(input) }
	return input
}

pub fn (env Discovery) resolve_path(path Path) !Path {
	mut parent := path
	for parent != '' {
		root := env.fs.canonical(parent) or {
			if !os.is_not_exist(err) { return err }
			parent = parent.dir()
			continue
		}
		return path.rebase(parent, root)
	}
	return error_with_code('missing filesystem root', os.error_code_noent)
}

pub fn (source &Discovery) run_file(uri string) !RunFile {
	c := source.config
	path := Path.from_uri(uri)!
	file := path.name()
	regular := c.accepts(file)
	if regular && !file.contains('_default.') {
		return RunFile.new(source.fs, path, .program)
	}
	test := c.test_file(file)
	if !test && !regular {
		return error('file is excluded from the current build')
	}
	dir := DirectoryListing.read(source.fs, path.dir())!
	selected := path.uri()! in dir.sources(c)!
	if selected == test {
		return error('entry point is excluded from this module')
	}
	mode := if test { RunMode.test } else { .program }
	return RunFile.new(source.fs, path, mode)
}

pub fn (env Discovery) import_context(uri string) !ImportContext {
	if !Path.has_scheme(uri) {
		return ImportContext{ key: ImportKey(uri) }
	}
	path := Path.from_uri(uri)!
	dir := path.dir()
	config := env.config.for_file(path.name())
	t := config.target
	key := ImportKey('${t.os}/${t.arch}${dir}')
	return ImportContext{dir, config, key}
}

pub fn (env Discovery) imports(context ImportContext,
	inputs SourceInputs) !ImportLookup {
	config := context.config or { return ImportModules{} }
	input := WorkspaceInputs{ sources: inputs, config: config }
	mut capture := Capture.open(env, input, .partial)!
	site := capture.site(context.dir)!
	return &DirectoryImports{ ModuleSite: site }
}

pub struct WorkspaceCatalog {
	source   Discovery
	listings SourceDirectories
	packages map[Path]Package
}

pub fn (catalog &WorkspaceCatalog) expand(input WorkspaceInputs,
	graph &WorkspaceGraph) !Workspace {
	mut capture := Capture.open(catalog.source, input, .partial)!
	mut tree := capture.tree
	tree.listings = catalog.listings.clone()
	tree.packages = catalog.packages.clone()
	for uri, file in graph.files {
		tree.sources[uri] = CapturedFile{ imports: file.imports }
	}
	folders := capture.folders(input.directories)!
	return capture.workspace(folders, .consumers, '')
}

pub fn (env Discovery) discover(input WorkspaceInputs) !Workspace {
	mut capture := Capture.open(env, input, .partial)!
	if input.scope == .tests { return capture.tests(input.files) }
	mut focus := ''
	local := input.scope == .dependencies && input.directories.len == 0
	if local && input.files.len == 1 && Path.has_scheme(input.files[0]) {
		focus = input.files[0]
		name := Path.from_uri(focus)!.name()
		capture.active = input.config or { env.config.for_file(name) }
	}
	folders := capture.folders(input.directories)!
	for uri in input.files {
		use := if uri == focus { FileUse.focused } else { .opened }
		capture.include_file(uri, use)!
	}
	if capture.active == env.config { focus = '' }
	return capture.workspace(folders, input.scope, focus)
}

pub fn (env Discovery) rename_contexts(query RenameQuery,
	input WorkspaceInputs) !RenameContexts {
	mut base := Capture.open(env, input, .complete)!
	folders := base.folders(input.directories)!
	for uri in input.files { base.include_file(uri, .module_root)! }
	for root in folders { base.expand(root, .inventory)! }
	builder := RenameInputs{ RenameQuery: query }
	mut search := RenameSearch{
		RenameInputs: builder
		scope:        input.scope
		base:         base
		folders:      folders
		targets:      [env.config]
	}
	return search.resolve()
}

pub fn (env Discovery) rename_files(moves PathRenames,
	input WorkspaceInputs) !RenamePlan {
	paths := moves.resolved(env)!
	preview := paths.preview(env.fs)
	mut before := Capture.open(env, input, .complete)!
	future := SourceEnvironment{ ...env.SourceEnvironment, fs: preview }
	tree := &SourceTree{
		SourceEnvironment: future
		inputs:            SourceInputs{ control: input.sources.control }
		overlays:          input.sources.entries(preview.paths.forward)!
		policy:            .complete
	}
	after := &Capture{ tree: tree, active: env.config }
	mut rename := ModuleRelocation{
		paths:  paths
		before: before
		after:  after
	}
	rename.index(input)!
	for _, mut loader in before.loaders { rename.resolve(mut loader)! }
	return rename.plan
}

type OverlayEntries = map[vfs.Path][]vfs.Path

pub interface SourceCache {
	summary(id ?FileId, content string) ?&ImportSummary
}

pub struct CapturedFile {
pub:
	disk    ?string
	syntax  ?&Parse
	imports &ImportSummary = ast.no_imports
}

pub type CapturedSources = map[string]CapturedFile

pub struct SourceInputs {
pub:
	control  Control
	store    &Store = &Store{}
	overlays map[string]EditBuffer
	cache    ?SourceCache
	headers  ?ImportHeaders
	parsing  &ParseBuffer = &ParseBuffer{}
}

fn (s &SourceInputs) overlay(uri string) ?string {
	mut buffer := s.overlays[uri] or { return none }
	return buffer.snapshot().content
}

pub fn (s &SourceInputs) capture(uri string, content string,
	disk ?string) !CapturedFile {
	saved := if s.headers == none { disk } else { none }
	if cache := s.cache {
		header := cache.summary(s.store.id(uri), content)
		if header != none { return CapturedFile{saved, none, header} }
	}
	parsed := s.parsing.imports(content, s.control)!
	imports := ImportSummary.read(parsed.tree.root())
	complete := s.headers == none && parsed.tree.source.len == content.len
	syntax := if complete { parsed } else { none }
	return CapturedFile{saved, syntax, imports}
}

fn (s &SourceInputs) entries(paths PathMapping) !OverlayEntries {
	mut overlays := OverlayEntries{}
	for uri, _ in s.overlays {
		s.control.poll(0)!
		if !uri.starts_with('file:') { continue }
		path := paths.project(Path.from_uri(uri)!)
		if path.ends_with('.v') { overlays[path.dir()] << path }
	}
	return overlays
}

pub struct FileBatch {
pub:
	uris    []string @[required]
	workers int = 1
}

pub fn (b FileBatch) collect[T, R](reader R) ![][]T {
	if b.uris.len == 0 { return [] }
	if b.workers <= 1 || b.uris.len <= b.workers {
		single := FileBatch{ uris: b.uris }
		return [reader.read_batch(single)!]
	}
	mut jobs := []thread ![]T{cap: b.workers}
	mut start := 0
	for slot in 1 .. b.workers + 1 {
		end := b.uris.len * slot / b.workers
		part := FileBatch{b.uris[start..end], b.workers}
		jobs << spawn reader.read_batch(part)
		start = end
	}
	return jobs.wait()
}
