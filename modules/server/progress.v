module server

import modules.lsp { ProgressToken }
import modules.rpc { RemoteError, Response }

enum ProgressState {
	disabled
	idle
	pending
	active
}

struct ProgressPending {
	Error
}

struct IndexProgress {
mut:
	state    ProgressState
	sequence u64
	token    ProgressToken
	message  string
}

struct IndexReporter {
	task   ?&IndexProgress
	output ?&Outbox
}

fn (mut p IndexProgress) reporter(output &Outbox) ?IndexReporter {
	if p.state == .pending { return none }
	if p.state == .disabled { return IndexReporter{} }
	return IndexReporter{&p, output}
}

fn (r IndexReporter) stage(message string) ! {
	mut task := r.task or { return }
	if task.message == message { return }
	mut out := r.output or { return }
	task.message = message
	if task.state == .active {
		note := task.token.notify(kind: .report, message: message)
		return out.send(note.encode())
	}
	task.sequence++
	task.token = ProgressToken{'vpls/index/${task.sequence}'}
	task.state = .pending
	out.send(task.token.create().encode())!
	return ProgressPending{}
}

fn (mut p IndexProgress) finish(mut out Outbox) ! {
	if p.state != .active { return }
	p.state = .idle
	p.message = ''
	out.send(p.token.notify(kind: .end).encode())!
}

fn (mut p IndexProgress) acknowledge(id string, reply Response) ?Action {
	if p.state != .pending || id != p.token.id { return none }
	if reply.outcome is RemoteError {
		p.state = .disabled
		return Silent{}
	}
	p.state = .active
	return p.token.notify(kind: .begin, title: 'vpls', message: p.message)
}
