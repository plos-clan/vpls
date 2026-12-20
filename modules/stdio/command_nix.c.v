module stdio

import os { ChildProcessPipeKind }

#include <sys/ioctl.h>

pub fn (cmd Command) start() !&Child {
	mut proc := os.new_process(cmd.program)
	proc.set_args(cmd.args)
	if env := cmd.environment { proc.set_environment(env) }
	if input := cmd.stdin_path { proc.set_stdin_path(input) }
	proc.set_redirect_stdio()
	proc.use_pgroup = true
	proc.run()
	if proc.pid <= 0 {
		proc.close()
		return error('could not start ${proc.filename}')
	}
	return &Child{ process: proc }
}

@[heap; noinit]
pub struct Child {
mut:
	process &os.Process
}

fn (child &Child) writer() ?Output {
	proc := child.process
	if proc.status != .running || proc.has_stdin_path { return none }
	return Output{ fd: i32(proc.stdio_fd[.stdin]) }
}

fn (mut child Child) poll() !Batch {
	proc := child.process
	if proc.status == .closed { return error('child is closed') }
	if proc.status in [.exited, .aborted] { return Batch{} }
	mut fds := [
		C.pollfd{ fd: proc.stdio_fd[.stdout], events: C.POLLIN },
		C.pollfd{ fd: proc.stdio_fd[.stderr], events: C.POLLIN },
	]!
	n := C.poll(&fds[0], fds.len, cancellation_interval_ms)
	if n < 0 && C.errno != C.EINTR { return os.last_error() }
	active := child.check_alive()!
	if active && n <= 0 { return Batch{} }
	out := child.take(.stdout, fds[0].revents, active)!
	errout := child.take(.stderr, fds[1].revents, active)!
	return Batch{out, errout}
}

fn (mut child Child) check_alive() !bool {
	mut proc := child.process
	if proc.is_alive() { return true }
	if proc.code >= 0 { return false }
	proc.close()
	proc.status = .closed
	return error(proc.err)
}

fn (mut child Child) take(pipe ChildProcessPipeKind, events i16,
	active bool) !string {
	if active && events == 0 { return '' }
	fd := ReadHandle(child.process.stdio_fd[pipe])
	if fd < 0 { return '' }
	if events == C.POLLHUP {
		child.process.stdio_fd[pipe] = -1
		os.fd_close(fd)
		return ''
	}
	mut size := i32(0)
	if C.ioctl(fd, C.FIONREAD, &size) < 0 { return os.last_error() }
	return fd.read_exact(size)
}

fn (child &Child) status() !Event {
	if child.process.status in [.running, .stopped] { return Pending{} }
	return ExitCode(child.process.code)
}

pub fn (mut child Child) close() {
	mut proc := child.process
	if proc.status == .closed { return }
	active := child.check_alive() or { return }
	if active {
		proc.signal_pgkill()
		proc.signal_kill()
		proc.wait()
	}
	proc.close()
}
