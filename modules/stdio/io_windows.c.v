module stdio

import os
import sync.stdatomic { AtomicVal }

#flag windows -lntdll
#include <windows.h>
#include <winternl.h>

@[typedef]
struct C.IO_STATUS_BLOCK {}

fn C.NtQueryInformationFile(h voidptr, status &C.IO_STATUS_BLOCK,
	mode &u32, size u32, kind int) i32
fn C.NtSetInformationFile(h voidptr, status &C.IO_STATUS_BLOCK,
	mode &u32, size u32, kind int) i32
fn C.RtlNtStatusToDosError(status i32) u32
fn C.OpenThread(access u32, inherit bool, id u32) voidptr

@[c_extern; callconv: stdcall]
fn C.NtAlertThread(handle voidptr) i32

const thread_alert = u32(0x0004)

type NtStatus = i32

fn (code NtStatus) check() ! {
	if code >= 0 { return }
	err := int(C.RtlNtStatusToDosError(code))
	return error_with_code(os.get_error_msg(err), err)
}

pub type ReadHandle = voidptr

fn ReadHandle.from_fd(fd int) !ReadHandle {
	handle := ReadHandle(C._get_osfhandle(fd))
	if isnil(handle) || handle == C.INVALID_HANDLE_VALUE {
		return error('missing input handle')
	}
	return handle
}

fn (h ReadHandle) read(mut buffer []u8) !int {
	mut count := C.DWORD(0)
	size := u32(int_min(buffer.len, max_i32))
	if C.ReadFile(h, buffer.data, size, &count, 0) { return int(count) }
	return ReadHandle.failure(int(C.GetLastError()))
}

fn ReadHandle.failure(code int) !int {
	if code in [C.ERROR_BROKEN_PIPE, C.ERROR_HANDLE_EOF] { return 0 }
	return error_with_code(os.get_error_msg(code), code)
}

fn (h ReadHandle) mode(value ?u32) !u32 {
	mut status := C.IO_STATUS_BLOCK{}
	kind := C.FileModeInformation
	mut flags := value or { u32(0) }
	size := sizeof(flags)
	code := if value == none {
		C.NtQueryInformationFile(h, &status, &flags, size, kind)
	} else {
		C.NtSetInformationFile(h, &status, &flags, size, kind)
	}
	NtStatus(code).check()!
	return flags
}

struct Source {
	handle ReadHandle
mut:
	restore ?u32
	reader  AtomicVal[voidptr]
}

fn Source.open(handle ReadHandle) !Source {
	flags := handle.mode(none)!
	alert := u32(C.FILE_SYNCHRONOUS_IO_ALERT)
	if flags & alert != 0 { return Source{ handle: handle } }
	sync := u32(C.FILE_SYNCHRONOUS_IO_NONALERT)
	handle.mode((flags & ~sync) | alert)!
	return Source{ handle: handle, restore: flags }
}

fn (mut source Source) interrupt() ! {
	handle := source.reader.load()
	if isnil(handle) { return }
	NtStatus(C.NtAlertThread(handle)).check()!
}

fn (mut input Input) receive(mut buffer []u8) !int {
	reader := input.reader.load()
	if isnil(reader) {
		id := C.GetCurrentThreadId()
		handle := C.OpenThread(thread_alert, false, id)
		if isnil(handle) { return os.last_error() }
		input.reader.store(handle)
	}
	stopped := input.stopped.load()
	if stopped { return 0 }
	return input.handle.read(mut buffer) or {
		if err.code() != C.ERROR_OPERATION_ABORTED { return err }
		cancelled := input.stopped.load()
		if !cancelled { return err }
		0
	}
}

pub fn (mut input Input) close() ! {
	handle := input.reader.swap(voidptr(0))
	if !isnil(handle) { C.CloseHandle(handle) }
	if mode := input.restore { input.handle.mode(mode)! }
	input.restore = none
}

pub struct Output {
	handle voidptr = C.GetStdHandle(C.STD_OUTPUT_HANDLE)
}

pub fn (mut output Output) write(data []u8) !int {
	mut count := C.DWORD(0)
	size := u32(int_min(data.len, max_i32))
	if !C.WriteFile(output.handle, data.data, size, &count, 0) {
		return os.last_error()
	}
	return int(count)
}
