module stdio

import io as streams
import os
import strings
import time
import modules.task { Control }
import modules.testkit.io { TempDir }

$if windows {
	#include <windows.h>
} $else {
	#include <fcntl.h>
}

fn C.GetHandleInformation(handle voidptr, flags voidptr) bool

fn test_output_drains_both_streams_and_preserves_binary_stdout() {
	dir := TempDir.create('pipes')!
	defer { dir.remove() }
	path := os.join_path_single(dir, 'output')
	payload := 'lib/中.v\0ab/other.v\0'.repeat(8192)
	os.write_file(path, payload)!
	cmd := $if windows {
		shell := os.getenv('ComSpec')
		script := os.join_path_single(dir, 'emit.cmd')
		emit := r'@type "%~dp0output"'
		os.write_file(script, emit + ' 1>&2\r\n' + emit + '\r\n')!
		Command{ program: shell, args: ['/d', '/c', script] }
	} $else {
		sh := os.find_abs_path_of_executable('sh')!
		script := r'cat "$1" >&2; cat "$1"'
		Command{ program: sh, args: ['-c', script, 'sh', path] }
	}
	mut bytes := strings.new_builder(0)
	cmd.run(Control{}, bytes.write_string)!
	assert bytes.str() == payload
}

@[if !windows]
fn test_child_reports_a_broken_input_pipe() {
	os.signal_ignore(.pipe)
	sh := os.find_abs_path_of_executable('sh')!
	args := ['-c', 'exec 0<&-; printf x']
	cmd := Command{ program: sh, args: args, stdin_path: none }
	mut child := cmd.start()!
	defer { child.close() }
	out := ReadHandle.from_fd(child.process.stdio_fd[.stdout])!
	assert out.read_exact(1)! == 'x'
	child.write('data') or {
		assert err.code() == C.EPIPE
		return
	}
	assert false
}

@[if !windows]
fn test_child_releases_pipes_after_losing_wait_status() {
	cmd := Command{ program: os.find_abs_path_of_executable('true')! }
	mut child := cmd.start()!
	defer { child.close() }
	pid := child.process.pid
	assert C.waitpid(pid, 0, 0) == pid
	if _ := child.read() {
		assert false
	}
	assert child.process.status == .closed
	assert child.process.stdio_fd.all(it == -1)
}

fn test_pipe_reads_distinguish_errors_from_truncated_output() {
	mut pipe := os.pipe()!
	defer { pipe.close() }
	reader := ReadHandle.from_fd(pipe.read_fd)!
	writer := ReadHandle.from_fd(pipe.write_fd)!
	if _ := writer.read_exact(1) {
		assert false
	} else {
		assert err !is streams.Eof
	}
	pipe.write_string('end')!
	os.fd_close(pipe.write_fd)
	pipe.write_fd = -1
	if _ := reader.read_exact(4) {
		assert false
	} else {
		assert err is streams.Eof
	}
}

fn (mut child Child) capture(limit time.Duration) !(Batch, ExitCode) {
	watch := time.new_stopwatch()
	mut out := strings.new_builder(0)
	mut err := strings.new_builder(0)
	for watch.elapsed() < limit {
		event := child.read()!
		if event is Pending { continue }
		if event is ExitCode { return Batch{out.str(), err.str()}, event }
		data := event as Batch
		out.write_string(data.stdout)
		err.write_string(data.stderr)
	}
	return error('child did not finish')
}

fn test_exit_drains_buffered_data_without_waiting_for_inherited_writers() {
	os.signal_ignore(.pipe)
	cmd := $if windows {
		hold := 'set /p ready= & start /b cmd /d /c set /p x='
		script := hold + ' & echo done& echo err>&2& exit 7'
		args := ['/d', '/c', script]
		shell := os.getenv('ComSpec')
		Command{ program: shell, args: args, stdin_path: none }
	} $else {
		hold := 'read ready; exec 3<&0; read x <&3 &'
		script := hold + ' echo done; echo err >&2; exit 7'
		sh := os.find_abs_path_of_executable('sh')!
		Command{ program: sh, args: ['-c', script], stdin_path: none }
	}
	mut child := cmd.start()!
	defer { child.close() }
	assert child.read()! is Pending
	child.write('ready\r\n')!
	handles := $if windows {
		state := C.WaitForSingleObject(child.process, 2000)
		assert state == C.WAIT_OBJECT_0
		out, errout := child.out.handle, child.errout.handle
		[child.process, child.job, child.input, out, errout]
	} $else {
		child.process.stdio_fd
	}
	data, code := child.capture(2 * time.second)!
	assert code == 7
	assert data.stdout.trim_space() == 'done'
	assert data.stderr.trim_space() == 'err'
	child.close()
	$if windows {
		mut flags := C.DWORD(0)
		assert handles.all(!C.GetHandleInformation(it, &flags))
	} $else {
		assert handles.all(C.fcntl(it, C.F_GETFD) < 0)
	}
}
