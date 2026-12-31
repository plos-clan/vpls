module server

import datatypes { Queue }
import io
import modules.lsp { LogMessage }
import modules.rpc { Codec, Notification, Request, Response }

pub interface Connection {
mut:
	receive() !string
	send(parts ...string) !
	stop() !
}

struct Outbox {
mut:
	wire    Connection
	failure ?IError
}

fn (mut out Outbox) send(parts ...string) ! {
	if failed := out.failure { return failed }
	out.wire.send(...parts) or {
		out.failure = err
		return err
	}
}

type DispatchResult = Exit | Silent

@[heap; noinit]
pub struct Server {
	Outbox
	codec Codec
pub mut:
	max_pending_bytes int = 64 * 1024 * 1024
mut:
	session &Session
	indexed ?WorkspaceVersion
	pending Queue[DocumentJob]
	active  ?&ActiveJob
}

pub fn Server.new(connection Connection, codec Codec, session &Session) &Server {
	return &Server{
		Outbox:  Outbox{ wire: connection }
		codec:   codec
		session: session
	}
}

pub fn (mut s Server) run() !int {
	if s.max_pending_bytes <= 0 {
		return error('invalid pending byte budget')
	}
	mut messages := &Mailbox{ limit: s.max_pending_bytes }
	receiver := spawn messages.read(s.codec, s.wire)
	defer {
		receiver.wait()
		if active := s.active { active.worker.wait() }
		messages.ready.destroy()
	}
	mut failure := ?IError(none)
	code := s.serve(mut messages) or {
		failure = err
		1
	}
	messages.stop()
	s.wire.stop() or {
		cause := failure or { return err }
		message := '${cause.msg()} (${err.msg()})'
		return error_with_code(message, cause.code())
	}
	if failed := failure { return failed }
	return code
}

fn (mut s Server) serve(mut messages Mailbox) !int {
	for {
		result := s.dispatch(mut messages)!
		if result is Exit { return result.code }
		s.start_jobs(mut messages)!
		s.maintain(mut messages)!
	}
	return 1
}

fn (mut s Server) maintain(mut messages Mailbox) ! {
	if s.session.state != .running { return }
	mut d := &s.session.documents
	version := WorkspaceVersion.of(d)
	publications := d.publications(version)
	changed := s.indexed != ?WorkspaceVersion(version)
	warm := changed && d.folders.paths.len > 0
	if !warm { s.session.progress.finish(mut s.Outbox)! }
	if !warm && publications == none { return }
	token := messages.idle() or { return }
	d.files.cancel_with(token)
	defer { d.files.cancel_with(none) }
	if mut publisher := publications {
		publisher.update(mut d, mut s.Outbox)!
	}
	if !warm { return }
	if token.cancelled() { return }
	d.indexing = s.session.progress.reporter(&s.Outbox) or { return }
	defer { d.indexing = IndexReporter{} }
	s.session.prime_workspace() or {
		if err is ProgressPending { return }
		if failure := s.failure { return failure }
		if token.cancelled() { return }
		log := LogMessage{ message: 'workspace indexing: ${err}' }
		s.send(Notification.packet('window/logMessage', log))!
	}
	s.session.progress.finish(mut s.Outbox)!
	s.indexed = version
}

fn (mut s Server) dispatch(mut messages Mailbox) !DispatchResult {
	mut batch := messages.take()
	defer { messages.complete(mut batch) }
	for input in batch.items {
		action := s.process(input, mut messages)!
		if action is DocumentJob {
			s.pending.push(action)
			batch.bytes -= action.bytes
			continue
		}
		match action {
			Request { s.send(action.encode())! }
			Notification { s.send(action.encode())! }
			Response { s.send(...action.fragments())! }
			Exit { return action }
			else {}
		}
	}
	return Silent{}
}

fn (mut s Server) process(input Incoming, mut messages Mailbox) !Action {
	if input is InputFailure {
		if input.fatal && input.error is io.Eof { return Exit{1} }
		if input.fatal { return input.error }
		return Response.failure(none, input.error)
	}
	if input is Response { return s.completed(input, mut messages)! }
	scheduled := input as Scheduled
	context := RequestContext{
		Control:    scheduled.Control
		output:     &s.Outbox
		background: scheduled.Registration
	}
	action := s.session.handle(scheduled.message, context)
	if action !is DocumentJob { messages.finish(scheduled.Registration, 0) }
	return action
}

fn (mut s Server) start_jobs(mut inbox Mailbox) ! {
	if mut active := s.active {
		active.check(s.session)
		return
	}
	for !s.pending.is_empty() {
		job := s.pending.pop()!
		s.start(job, mut inbox)!
		if s.active != none { return }
	}
}

fn (mut s Server) start(job DocumentJob, mut inbox Mailbox) ! {
	job.validate(s.session) or {
		inbox.finish(job.Registration, job.bytes)
		reply := Response.failure(job.id, err)
		return s.send(...reply.fragments())
	}
	documents := &s.session.documents
	view := documents.store.view(job.anchor.file)!
	worker := spawn job.run(view, documents.encoding, mut inbox)
	s.active = &ActiveJob{ DocumentJob: job, worker: worker }
}

fn (mut s Server) completed(result Response, mut inbox Mailbox) !Response {
	mut active := s.active or { return error('no pending operation') }
	active.worker.wait()
	s.active = none
	active.check(s.session)
	inbox.finish(active.Registration, active.bytes)
	if fault := active.failure { return Response.failure(active.id, fault) }
	return result
}
