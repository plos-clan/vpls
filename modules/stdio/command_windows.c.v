module stdio

import os
import rand
import strings

#flag windows -D_WIN32_WINNT=0x0A00
#include <windows.h>

@[typedef]
struct C.OVERLAPPED {}

@[typedef]
struct C.STARTUPINFOW {
	cb         u32
	dwFlags    u32
	hStdInput  voidptr
	hStdOutput voidptr
	hStdError  voidptr
}

@[typedef]
struct C.STARTUPINFOEXW {
	StartupInfo     C.STARTUPINFOW
	lpAttributeList voidptr
}

@[typedef]
struct C.PROCESS_INFORMATION {
	hProcess voidptr
	hThread  voidptr
}

fn C.WaitForMultipleObjects(count u32, handles &voidptr,
	all bool, timeout u32) u32
fn C.HasOverlappedIoCompleted(op &C.OVERLAPPED) bool
fn C.GetOverlappedResult(h voidptr, op &C.OVERLAPPED,
	size &C.DWORD, wait bool) bool
fn C.CreateJobObjectW(security voidptr, name &u16) voidptr
fn C.TerminateJobObject(job voidptr, code u32) bool
fn C.InitializeProcThreadAttributeList(list voidptr, count u32,
	flags u32, size &uint) bool
fn C.UpdateProcThreadAttribute(list voidptr, flags u32, kind uint,
	value voidptr, size uint, previous voidptr, length voidptr) bool
fn C.DeleteProcThreadAttributeList(list voidptr)

pub fn (cmd Command) start() !&Child {
	job := C.CreateJobObjectW(0, 0)
	if isnil(job) { return os.last_error() }
	mut child := &Child{ job: job }
	child.launch(cmd) or {
		child.close()
		return err
	}
	return child
}

fn (cmd Command) create(info C.STARTUPINFOW, job voidptr) !voidptr {
	handles := [info.hStdInput, info.hStdOutput, info.hStdError]!
	flag := C.HANDLE_FLAG_INHERIT
	for h in handles {
		inherited := C.SetHandleInformation(h, flag, flag)
		if !inherited { return os.last_error() }
	}
	mut size := uint(0)
	C.InitializeProcThreadAttributeList(0, 2, 0, &size)
	list := []u8{len: int(size)}.data
	if !C.InitializeProcThreadAttributeList(list, 2, 0, &size) {
		return os.last_error()
	}
	defer { C.DeleteProcThreadAttributeList(list) }
	pipes := C.PROC_THREAD_ATTRIBUTE_HANDLE_LIST
	jobs := C.PROC_THREAD_ATTRIBUTE_JOB_LIST
	if !C.UpdateProcThreadAttribute(list, 0, pipes, &handles[0],
		sizeof(handles), 0, 0) {
		return os.last_error()
	}
	if !C.UpdateProcThreadAttribute(list, 0, jobs, &job,
		sizeof(job), 0, 0) {
		return os.last_error()
	}
	start := C.STARTUPINFOEXW{ StartupInfo: info, lpAttributeList: list }
	args := cmd.command_line().to_wide()
	defer { unsafe { free(args) } }
	env := cmd.environment_block()
	defer { unsafe { free(env) } }
	flags := C.EXTENDED_STARTUPINFO_PRESENT | C.CREATE_UNICODE_ENVIRONMENT
	mut process := C.PROCESS_INFORMATION{}
	created := C.CreateProcessW(0, args, 0, 0, true, flags, env, 0,
		&start.StartupInfo, &process)
	if !created { return os.last_error() }
	C.CloseHandle(process.hThread)
	return process.hProcess
}

fn (cmd Command) command_line() string {
	mut line := strings.new_builder(cmd.program.len + 32)
	Command.argument(mut line, cmd.program)
	for arg in cmd.args {
		line.write_u8(` `)
		Command.argument(mut line, arg)
	}
	return line.str()
}

fn Command.argument(mut line strings.Builder, arg string) {
	if arg != '' && !arg.contains_any(' \t"') {
		line.write_string(arg)
		return
	}
	line.write_u8(`"`)
	mut slashes := 0
	for byte in arg {
		if byte == `"` { line.write_repeated_rune(`\\`, slashes + 1) }
		line.write_u8(byte)
		slashes = if byte == `\\` { slashes + 1 } else { 0 }
	}
	line.write_repeated_rune(`\\`, slashes)
	line.write_u8(`"`)
}

fn (cmd Command) environment_block() voidptr {
	if cmd.environment == none { return voidptr(0) }
	mut keys := cmd.environment.keys()
	keys.sort_ignore_case()
	mut block := strings.new_builder(0)
	for key in keys {
		block.write_string(key)
		block.write_u8(`=`)
		block.write_string(cmd.environment[key])
		block.write_u8(0)
	}
	if block.len == 0 { block.write_u8(0) }
	return block.str().to_wide()
}

@[heap; noinit]
pub struct Child {
mut:
	process voidptr
	job     voidptr
	input   voidptr
	out     Pipe
	errout  Pipe
}

fn (mut child Child) launch(cmd Command) ! {
	input := child.stdin(cmd.stdin_path)!
	defer { C.CloseHandle(input) }
	out := child.out.connect()!
	defer { C.CloseHandle(out) }
	errout := child.errout.connect()!
	defer { C.CloseHandle(errout) }
	info := C.STARTUPINFOW{
		cb:         sizeof(C.STARTUPINFOEXW)
		dwFlags:    C.STARTF_USESTDHANDLES
		hStdInput:  input
		hStdOutput: out
		hStdError:  errout
	}
	child.process = cmd.create(info, child.job)!
	child.out.watch()!
	child.errout.watch()!
}

fn (mut child Child) stdin(path ?string) !voidptr {
	if path == none {
		mut reader := voidptr(0)
		if C.CreatePipe(&reader, &child.input, 0, 0) { return reader }
		return os.last_error()
	}
	name := path.to_wide()
	defer { unsafe { free(name) } }
	share := C.FILE_SHARE_READ | C.FILE_SHARE_WRITE
	read := C.GENERIC_READ
	h := C.CreateFileW(name, read, share, 0, C.OPEN_EXISTING, 0, 0)
	if h == C.INVALID_HANDLE_VALUE { return os.last_error() }
	return h
}

fn (child &Child) writer() ?Output {
	if isnil(child.input) || isnil(child.job) { return none }
	return Output{ handle: child.input }
}

fn (mut child Child) poll() !Batch {
	if isnil(child.process) { return error('child is closed') }
	if isnil(child.job) { return Batch{} }
	mut handles := [child.process, child.out.handle, child.errout.handle]!
	mut n := 0
	for h in handles {
		if isnil(h) { continue }
		handles[n] = h
		n++
	}
	ms := cancellation_interval_ms
	state := C.WaitForMultipleObjects(n, &handles[0], false, ms)
	if state == C.WAIT_FAILED { return os.last_error() }
	if state == C.WAIT_TIMEOUT { return Batch{} }
	active := state != C.WAIT_OBJECT_0
	if !active {
		C.CloseHandle(child.job)
		child.job = 0
	}
	out := child.out.take(active)!
	errout := child.errout.take(active)!
	return Batch{out, errout}
}

fn (child &Child) status() !Event {
	if !isnil(child.job) { return Pending{} }
	mut code := C.DWORD(0)
	ok := C.GetExitCodeProcess(child.process, &code)
	if !ok { return os.last_error() }
	return ExitCode(i32(code))
}

pub fn (mut child Child) close() {
	if !isnil(child.job) && !isnil(child.process) {
		state := C.WaitForSingleObject(child.process, 0)
		if state == C.WAIT_TIMEOUT { C.TerminateJobObject(child.job, 1) }
	}
	if !isnil(child.job) { C.CloseHandle(child.job) }
	if !isnil(child.process) { C.CloseHandle(child.process) }
	if !isnil(child.input) { C.CloseHandle(child.input) }
	child.out.close()
	child.errout.close()
	child = Child{}
}

struct Pipe {
mut:
	handle voidptr
	op     C.OVERLAPPED
}

fn (mut p Pipe) connect() !voidptr {
	path := r'\\.\pipe\' + rand.uuid_v4()
	name := path.to_wide()
	defer { unsafe { free(name) } }
	mode := C.PIPE_ACCESS_INBOUND | C.FILE_FLAG_OVERLAPPED
	flags := C.FILE_FLAG_FIRST_PIPE_INSTANCE | mode
	local := C.PIPE_REJECT_REMOTE_CLIENTS
	quota := os.page_size()
	h := C.CreateNamedPipeW(name, flags, local, 1, 0, quota, 0, 0)
	if h == C.INVALID_HANDLE_VALUE { return os.last_error() }
	p.handle = h
	write := C.GENERIC_WRITE
	writer := C.CreateFileW(name, write, 0, 0, C.OPEN_EXISTING, 0, 0)
	if writer == C.INVALID_HANDLE_VALUE { return os.last_error() }
	return writer
}

fn (mut p Pipe) watch() ! {
	p.op = C.OVERLAPPED{}
	if C.ReadFile(p.handle, 0, 0, 0, &p.op) { return }
	code := int(C.GetLastError())
	if code == C.ERROR_IO_PENDING { return }
	p.op = C.OVERLAPPED{}
	p.close()
	ReadHandle.failure(code)!
}

fn (mut p Pipe) take(active bool) !string {
	if isnil(p.handle) { return '' }
	if active && !C.HasOverlappedIoCompleted(&p.op) { return '' }
	mut size := C.DWORD(0)
	if !C.PeekNamedPipe(p.handle, 0, 0, 0, &size, 0) {
		code := int(C.GetLastError())
		p.close()
		ReadHandle.failure(code)!
		return ''
	}
	if !active && size == 0 { return '' }
	p.wait(&p.op)!
	data := ReadHandle.read_from(&p, int(size))!
	if active { p.watch()! }
	return data
}

fn (p &Pipe) read(mut buffer []u8) !int {
	mut op := C.OVERLAPPED{}
	mut n := C.DWORD(0)
	ok := C.ReadFile(p.handle, buffer.data, buffer.len, &n, &op)
	if ok { return int(n) }
	code := int(C.GetLastError())
	if code == C.ERROR_IO_PENDING { return p.wait(&op) }
	return ReadHandle.failure(code)
}

fn (p &Pipe) wait(op &C.OVERLAPPED) !int {
	mut count := C.DWORD(0)
	if C.GetOverlappedResult(p.handle, op, &count, true) {
		return int(count)
	}
	return ReadHandle.failure(int(C.GetLastError()))
}

fn (mut p Pipe) close() {
	if isnil(p.handle) { return }
	if !C.HasOverlappedIoCompleted(&p.op) {
		C.DisconnectNamedPipe(p.handle)
		p.wait(&p.op) or {}
	}
	C.CloseHandle(p.handle)
	p.handle = 0
}
