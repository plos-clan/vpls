module host

import modules.vfs { Path }
import modules.project { EntryKind }
import modules.stdio { ReadHandle }
import os

#include <windows.h>

@[typedef]
struct C.LARGE_INTEGER {
	QuadPart i64
}

fn C.GetFileSizeEx(handle voidptr, size &C.LARGE_INTEGER) bool
fn C.GetFileType(handle voidptr) u32

@[typedef]
struct C.WIN32_FIND_DATAW {
	cFileName [C.MAX_PATH]u16
}

fn Disk.open(name &u16, access u32) !voidptr {
	share := C.FILE_SHARE_READ | C.FILE_SHARE_WRITE | C.FILE_SHARE_DELETE
	flags := if access == 0 { C.FILE_FLAG_BACKUP_SEMANTICS } else { 0 }
	mode := C.OPEN_EXISTING
	handle := C.CreateFileW(name, access, share, 0, mode, flags, 0)
	if handle == C.INVALID_HANDLE_VALUE { return os.last_error() }
	return handle
}

pub fn (d Disk) canonical(input Path) !Path {
	path := d.native(input)!
	wide := path.to_wide()
	defer { unsafe { free(wide) } }
	handle := Disk.open(wide, 0) or {
		return error_with_code('${path}: ${err.msg()}', err.code())
	}
	defer { C.CloseHandle(handle) }
	prefix := r'\\?\'
	mut size := u32(path.len + prefix.len + 1)
	mut buf := []u16{}
	for {
		buf = []u16{len: int(size)}
		size = C.GetFinalPathNameByHandleW(handle, buf.data, size, 0)
		if size == 0 { return os.last_error() }
		if size < buf.len { break }
	}
	if size < 7 || buf[5] != `:` || buf[6] != `\\` {
		return error('expected a local drive path')
	}
	name := unsafe { string_from_wide2(&buf[4], int(size) - 4) }
	return Disk.virtual(name)
}

pub fn (d Disk) entry_path(input Path) !Path {
	name := d.native(input)!.to_wide()
	defer { unsafe { free(name) } }
	mut data := C.WIN32_FIND_DATAW{}
	handle := C.FindFirstFileW(name, &data)
	if handle == C.INVALID_HANDLE_VALUE { return input }
	C.FindClose(handle)
	file := unsafe { string_from_wide(&data.cFileName[0]) }
	if file == input.name() { return input }
	return input.dir().join(file)
}

pub fn (d Disk) kind(input Path) !EntryKind {
	name := d.native(input)!.to_wide()
	defer { unsafe { free(name) } }
	flags := C.GetFileAttributesW(name)
	if flags == u32(C.INVALID_FILE_ATTRIBUTES) { return os.last_error() }
	folder := flags & C.FILE_ATTRIBUTE_DIRECTORY != 0
	kind := if folder { EntryKind.directory } else { EntryKind.file }
	if flags & C.FILE_ATTRIBUTE_REPARSE_POINT == 0 { return kind }
	handle := Disk.open(name, 0) or { return EntryKind.link }
	C.CloseHandle(handle)
	return kind | .link
}

pub fn (d Disk) read(input Path) !string {
	name := d.native(input)!.to_wide()
	defer { unsafe { free(name) } }
	handle := Disk.open(name, C.GENERIC_READ)!
	defer { C.CloseHandle(handle) }
	if C.GetFileType(handle) != C.FILE_TYPE_DISK {
		return error('expected a regular source file: ${input}')
	}
	mut length := C.LARGE_INTEGER{}
	if !C.GetFileSizeEx(handle, &length) { return os.last_error() }
	size := u64(length.QuadPart)
	if size >= u64(max_int) { return error('file too large') }
	return ReadHandle(handle).read_exact(int(size))
}
