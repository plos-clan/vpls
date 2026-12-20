module stdio

import modules.task { Control }
import os

const cancellation_interval_ms = 10

pub struct Command {
pub:
	program     string @[required]
	args        []string
	environment ?map[string]string
	stdin_path  ?string = os.path_devnull
}

pub fn (cmd Command) run(control Control, write fn (string)) ! {
	control.poll(0)!
	mut child := cmd.start()!
	defer { child.close() }
	for {
		control.poll(0)!
		event := child.read()!
		if event is Batch && event.stdout != '' { write(event.stdout) }
		if event !is ExitCode { continue }
		code := int(event as ExitCode)
		if code == 0 { return }
		return error('${cmd.program} exited with code ${code}')
	}
}

pub type ExitCode = int

pub struct Pending {}

pub struct Batch {
pub:
	stdout string
	stderr string
}

pub type Event = Batch | ExitCode | Pending

pub fn (child &Child) write(parts ...string) ! {
	mut output := child.writer() or {
		return error('child input is not writable')
	}
	for part in parts { output.write_all(part)! }
}

pub fn (mut child Child) read() !Event {
	data := child.poll()!
	if data.stdout != '' || data.stderr != '' { return data }
	return child.status()
}
