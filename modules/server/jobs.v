module server

import sync
import modules.task { Cancellation, Control }
import modules.rpc { Codec, Id, Message, Notification, Request }

struct Registration {
	Control
	key   string
	bytes int
}

struct Scheduled {
	Registration
	message Message
}

struct InputFailure {
	error IError
	fatal bool
}

type Incoming = InputFailure | Scheduled | rpc.Response

struct IncomingBatch {
mut:
	items []Incoming
	bytes int
}

struct CancelParams {
	id Id
}

@[heap]
struct Mailbox {
	limit int
	ready &sync.Semaphore = sync.new_semaphore()
mut:
	mutex      sync.Mutex
	requests   map[string]&Cancellation
	background ?&Cancellation
	pending    IncomingBatch
	bytes      int
	closed     bool
}

fn Mailbox.key(id Id) string {
	return match id {
		i32 { 'n${id}' }
		string { 's${id}' }
	}
}

fn (mut r Mailbox) cancel(note Notification) {
	payload := note.params or { return }
	params := payload.decode[CancelParams]() or { return }
	r.mutex.lock()
	defer { r.mutex.unlock() }
	mut token := r.requests[Mailbox.key(params.id)] or { return }
	token.cancel()
}

fn (mut r Mailbox) finish(item Registration, released int) {
	token := item.token or { return }
	r.mutex.lock()
	defer { r.mutex.unlock() }
	r.bytes -= released
	current := r.requests[item.key] or { return }
	if voidptr(current) == voidptr(token) {
		r.requests.delete(item.key)
	}
}

fn (mut r Mailbox) close_requests() {
	r.closed = true
	for _, mut token in r.requests { token.cancel() }
	r.requests.clear()
}

fn (mut m Mailbox) read[T](codec Codec, input T) {
	mut connection := input
	for {
		body := connection.receive() or {
			m.put(InputFailure{err, true}, 0)
			return
		}
		if !m.enqueue(codec, body) { return }
	}
}

fn (mut m Mailbox) enqueue(codec Codec, body string) bool {
	message := codec.decode(body) or {
		failure := Incoming(InputFailure{err, false})
		return m.put(failure, body.len)
	}
	if message is Notification && message.method == '$/cancelRequest' {
		m.cancel(message)
		return true
	}
	scheduled := if message is Request {
		key := Mailbox.key(message.id)
		control := Control{ token: &Cancellation{} }
		Scheduled{Registration{control, key, body.len}, message}
	} else {
		Scheduled{ message: message }
	}
	if !m.put(scheduled, body.len) { return false }
	return !(message is Notification && message.method == 'exit')
}

fn (mut m Mailbox) idle() ?&Cancellation {
	m.mutex.lock()
	defer { m.mutex.unlock() }
	if m.closed || m.pending.items.len > 0 { return none }
	token := &Cancellation{}
	m.background = token
	return token
}

fn (mut m Mailbox) put(input Incoming, bytes int) bool {
	m.mutex.lock()
	if m.closed {
		m.mutex.unlock()
		return false
	}
	if mut token := m.background {
		token.cancel()
		m.background = none
	}
	wake := m.pending.items.len == 0
	defer {
		if wake { m.ready.post() }
		m.mutex.unlock()
	}
	if bytes > m.limit - m.bytes {
		failure := error('pending messages exceed byte budget')
		m.pending.items << InputFailure{failure, true}
		m.close_requests()
		return false
	}
	m.pending.items << input
	m.pending.bytes += bytes
	m.bytes += bytes
	if input is Scheduled {
		token := input.token or { return true }
		if mut previous := m.requests[input.key] { previous.cancel() }
		m.requests[input.key] = token
	}
	return true
}

fn (mut m Mailbox) take() IncomingBatch {
	m.ready.wait()
	m.mutex.lock()
	batch := m.pending
	m.pending = IncomingBatch{}
	m.mutex.unlock()
	return batch
}

fn (mut m Mailbox) stop() {
	m.mutex.lock()
	defer { m.mutex.unlock() }
	m.close_requests()
	m.pending = IncomingBatch{}
	m.bytes = 0
}

fn (mut m Mailbox) complete(mut batch IncomingBatch) {
	bytes := batch.bytes
	unsafe { batch.items.free() }
	batch = IncomingBatch{}
	m.mutex.lock()
	defer { m.mutex.unlock() }
	m.bytes -= bytes
}
