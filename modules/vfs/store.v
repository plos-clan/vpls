module vfs

import modules.sequence { partition_point }
import modules.text { Edit, EditBuffer, Encoding, Snapshot }

pub type FileId = int

pub struct UriAlias {
pub:
	canonical string @[required]
	editor    string @[required]
}

pub type OpenUri = UriAlias | string

@[heap]
struct Document {
mut:
	version i32
	buffer  EditBuffer
	uri     string
}

struct Entry {
	uri string
mut:
	disk     ?&Snapshot
	overlay  ?&Document
	changed  u64
	openness u64
	previous ?int
	next     ?int
}

@[noinit]
pub struct View {
pub:
	id       FileId @[required]
	uri      string @[required]
	revision u64    @[required]
	version  ?i32
	text     &Snapshot @[required]
}

pub fn (v View) with_content(content string) !View {
	return View{ ...v, text: v.text.replaced(content)! }
}

pub fn (v View) at_revision(revision u64) View {
	return View{ ...v, revision: revision }
}

pub enum FileState {
	loaded
	open
}

pub type DiskChanges = map[string]?string

struct DiskUpdate {
	uri   string
	prior ?FileId
	text  ?&Snapshot
}

pub struct Changes {
pub:
	revision u64
	complete bool
	store    &Store
	since    u64
mut:
	index ?int
}

pub fn (mut c Changes) next() ?FileId {
	index := c.index?
	entry := &c.store.files[index]
	if entry.changed <= c.since { return none }
	id := FileId(c.store.base + index)
	c.index = entry.next
	return id
}

@[heap]
pub struct Store {
mut:
	ids        map[string]int
	files      []Entry
	disk_count int
	base       int
	opened     []FileId
	revision   u64
	latest     ?int
	cleared_at u64
}

fn (s &Store) snapshot(prior ?FileId, content string) !&Snapshot {
	id := prior or { return Snapshot.new(content) }
	entry := &s.files[int(id) - s.base]
	if disk := entry.disk {
		if disk.content == content { return disk }
	}
	if doc := entry.overlay {
		view := doc.buffer
		if view is &Snapshot && view.content == content { return view }
	}
	if disk := entry.disk { return disk.replaced(content) }
	return Snapshot.new(content)
}

fn (s &Store) entry(id FileId) ?&Entry {
	index := int(id) - s.base
	if index < 0 || index >= s.files.len { return none }
	return &s.files[index]
}

pub fn (s &Store) id(uri string) ?FileId {
	slot := s.ids[uri] or { return none }
	return FileId(s.base + slot)
}

pub fn (s &Store) find(uri string, state FileState) ?FileId {
	id := s.id(uri)?
	entry := &s.files[int(id) - s.base]
	if entry.overlay != none { return id }
	return if state == .loaded && entry.disk != none { id } else { none }
}

pub fn (s &Store) loaded(uris []string) ![]FileId {
	mut files := []FileId{cap: uris.len}
	for uri in uris {
		id := s.find(uri, .loaded)
		if id == none { return error('missing workspace source: ${uri}') }
		files << id
	}
	return files
}

pub fn (s &Store) view(id FileId) !View {
	entry := s.entry(id) or { return error('unknown file id') }
	if mut document := entry.overlay {
		snapshot := document.buffer.snapshot()
		return View{id, entry.uri, s.revision, document.version, snapshot}
	}
	snapshot := entry.disk or { return error('file has no content') }
	return View{id, entry.uri, s.revision, none, snapshot}
}

pub fn (s &Store) overlays() map[string]EditBuffer {
	mut texts := map[string]EditBuffer{}
	for id in s.opened {
		entry := &s.files[int(id) - s.base]
		document := entry.overlay or { continue }
		texts[entry.uri] = document.buffer
	}
	return texts
}

pub fn (s &Store) disk(id ?FileId) ?&Snapshot {
	return s.entry(id?)?.disk
}

pub fn (s &Store) version(id FileId) !i32 {
	entry := s.entry(id) or { return error('unknown file id') }
	document := entry.overlay or {
		return error('document is not open')
	}
	return document.version
}

pub fn (s &Store) uri(id FileId) !string {
	entry := s.entry(id) or { return error('unknown file id') }
	return entry.uri
}

pub fn (s &Store) document_uri(id FileId) !string {
	entry := s.entry(id) or { return error('unknown file id') }
	return if doc := entry.overlay { doc.uri } else { entry.uri }
}

fn (s &Store) open_slot(id FileId) int {
	files := s.opened
	if files.len == 0 || files.last() < id { return files.len }
	before := fn (file FileId, key FileId) bool { return file < key }
	return partition_point(files, id, before)
}

pub fn (s &Store) open_count() int {
	return s.opened.len
}

pub fn (s &Store) last_open_file() ?FileId {
	if s.opened.len == 0 { return none }
	return s.opened.last()
}

pub fn (s &Store) open_files() []FileId {
	return s.opened.clone()
}

pub fn (s &Store) open_uris() []string {
	return s.opened.map(s.files[int(it) - s.base].uri)
}

pub fn (s &Store) is_open(id FileId) bool {
	entry := s.entry(id) or { return false }
	return entry.overlay != none
}

pub fn (s &Store) visible_revision() u64 {
	latest := s.latest or { return s.cleared_at }
	return s.files[latest].changed
}

pub fn (s &Store) changes(since u64) Changes {
	return Changes{s.revision, since >= s.cleared_at, s, since, s.latest}
}

pub fn (s &Store) current_at(id FileId, revision u64) bool {
	entry := s.entry(id) or { return false }
	return entry.changed <= revision && revision <= s.revision
}

pub fn (s &Store) open_state_changed_since(id FileId, revision u64) bool {
	entry := s.entry(id) or { return false }
	return entry.openness > revision
}

fn (mut s Store) record(index int, revision u64) {
	s.revision = revision
	mut entry := &s.files[index]
	entry.changed = revision
	if s.latest == ?int(index) { return }
	if before := entry.previous { s.files[before].next = entry.next }
	if after := entry.next { s.files[after].previous = entry.previous }
	entry.previous = none
	entry.next = s.latest
	if latest := s.latest { s.files[latest].previous = index }
	s.latest = index
}

pub fn (mut s Store) open(path OpenUri, version i32, content string) !FileId {
	origin := match path {
		string { UriAlias{path, path} }
		UriAlias { path }
	}
	uri := origin.canonical
	if uri == '' || origin.editor == '' { return error('empty document URI') }
	prior := s.id(uri)
	if prior != none && s.is_open(prior) {
		return error('document is already open')
	}
	aliased := origin.editor != uri
	if aliased && origin.editor in s.ids {
		return error('document alias belongs to another input')
	}
	snapshot := s.snapshot(prior, content)!
	id := prior or { s.insert(uri) }
	slot := int(id) - s.base
	mut entry := &s.files[slot]
	entry.overlay = &Document{version, EditBuffer(snapshot), origin.editor}
	if aliased { s.ids[origin.editor] = slot }
	s.opened.insert(s.open_slot(id), id)
	s.record(slot, s.revision + 1)
	entry.openness = s.revision
	return id
}

pub fn (mut s Store) change(uri string, version i32, edits []Edit,
	encoding Encoding) ! {
	slot := s.ids[uri] or { return error('unknown document') }
	mut document := s.files[slot].overlay or {
		return error('document is not open')
	}
	if version <= document.version {
		return error('document version must increase')
	}
	updated := document.buffer.apply(edits, encoding)!
	document.buffer = updated
	document.version = version
	s.record(slot, s.revision + 1)
}

pub fn (mut s Store) close(uri string) !FileId {
	slot := s.ids[uri] or { return error('unknown document') }
	id := FileId(s.base + slot)
	mut entry := &s.files[slot]
	document := entry.overlay or { return error('document is not open') }
	if document.uri != entry.uri { s.ids.delete(document.uri) }
	entry.overlay = none
	s.opened.delete(s.open_slot(id))
	s.record(slot, s.revision + 1)
	entry.openness = s.revision
	return id
}

fn (mut s Store) replace_disk(slot int, snapshot ?&Snapshot, revision u64) {
	mut entry := &s.files[slot]
	if snapshot == none {
		if entry.disk == none { return }
		s.disk_count--
	} else if disk := entry.disk {
		if voidptr(disk) == voidptr(snapshot) { return }
	} else {
		s.disk_count++
	}
	entry.disk = snapshot
	s.revision = revision
	if entry.overlay == none { s.record(slot, revision) }
}

pub fn (mut s Store) set_disk(uri string, content string) !FileId {
	if uri == '' { return error('empty document URI') }
	prior := s.id(uri)
	snapshot := s.snapshot(prior, content)!
	id := prior or { s.insert(uri) }
	s.replace_disk(int(id) - s.base, snapshot, s.revision + 1)
	return id
}

pub fn (mut s Store) retain_disk(scope UriFilter) {
	if s.files.len == 0 { return }
	revision := s.revision + 1
	for slot, file in s.files {
		if file.disk == none || scope.includes(file.uri) { continue }
		s.replace_disk(slot, none, revision)
	}
	if s.disk_count == 0 && s.opened.len == 0 { s = s.empty_at(revision) }
}

pub fn (mut s Store) remove_disk(uri string) {
	slot := s.ids[uri] or { return }
	s.replace_disk(slot, none, s.revision + 1)
}

fn (mut s Store) insert(uri string) FileId {
	slot := s.files.len
	s.ids[uri] = slot
	s.files << Entry{ uri: uri }
	return FileId(s.base + slot)
}

pub fn (mut s Store) reset() {
	assert s.opened.len == 0
	s = s.empty_at(s.revision + 1)
}

fn (s &Store) empty_at(revision u64) Store {
	return Store{
		base:       s.base + s.files.len
		revision:   revision
		cleared_at: revision
	}
}

pub fn (mut s Store) update_disk(changes DiskChanges) ! {
	if '' in changes { return error('empty document URI') }
	mut updates := []DiskUpdate{cap: changes.len}
	for uri, change in changes {
		prior := s.id(uri)
		if change == none && prior == none { continue }
		mut next := ?&Snapshot(none)
		if content := change { next = s.snapshot(prior, content)! }
		updates << DiskUpdate{uri, prior, next}
	}
	revision := s.revision + 1
	for update in updates {
		id := update.prior or { s.insert(update.uri) }
		s.replace_disk(int(id) - s.base, update.text, revision)
	}
}
