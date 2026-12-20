module stdio

import os

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <unistd.h>

struct C.pollfd {
	fd      i32
	events  i16
	revents i16
}

fn C.poll(fds &C.pollfd, count uint, timeout i32) i32

pub type ReadHandle = i32

fn ReadHandle.from_fd(fd int) !ReadHandle {
	if C.fcntl(fd, C.F_GETFD) < 0 { return os.last_error() }
	return ReadHandle(fd)
}

fn (fd ReadHandle) read(mut buffer []u8) !int {
	for {
		n := C.read(fd, buffer.data, buffer.len)
		if n >= 0 { return n }
		if C.errno != C.EINTR { return os.last_error() }
	}
}

struct Source {
	fd ReadHandle
mut:
	wake os.Pipe
}

fn Source.open(handle ReadHandle) !Source {
	mut wake := os.pipe()!
	for fd in [wake.read_fd, wake.write_fd]! {
		if C.fcntl(fd, C.F_SETFD, C.FD_CLOEXEC) == 0 { continue }
		failure := os.last_error()
		wake.close()
		return failure
	}
	return Source{handle, wake}
}

fn (mut source Source) interrupt() ! {
	fd := source.wake.write_fd
	source.wake.write_fd = -1
	if C.close(fd) < 0 { return os.last_error() }
}

fn (mut input Input) receive(mut buffer []u8) !int {
	mut fds := [
		C.pollfd{ fd: input.fd, events: C.POLLIN },
		C.pollfd{ fd: i32(input.wake.read_fd), events: C.POLLIN },
	]!
	for {
		ready := C.poll(&fds[0], fds.len, -1)
		if ready < 0 && C.errno == C.EINTR { continue }
		if ready < 0 { return os.last_error() }
		if fds[1].revents != 0 { return 0 }
		n := C.read(input.fd, buffer.data, buffer.len)
		if n >= 0 { return int(n) }
		if C.errno !in [C.EINTR, C.EAGAIN] { return os.last_error() }
	}
}

pub fn (mut input Input) close() ! {
	input.wake.close()
}

pub struct Output {
	fd i32 = C.STDOUT_FILENO
}

pub fn (mut output Output) write(data []u8) !int {
	for {
		n := C.write(output.fd, data.data, data.len)
		if n >= 0 { return int(n) }
		if C.errno != C.EINTR { return os.last_error() }
	}
}
