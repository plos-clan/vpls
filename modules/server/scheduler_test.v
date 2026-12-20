module server

import modules.formatting { Document, DocumentFormatter }
import modules.text as positions
import json2
import time
import modules.testkit.protocol
import modules.task { Cancellation, Control }
import modules.rpc {
	Codec,
	Id,
	Notification,
	Payload,
	RemoteError,
	Request,
	Response,
}
import modules.vfs { Store }

fn test_mailbox_consumes_one_signal_per_batch_without_stale_wakeups() {
	mut mailbox := &Mailbox{ limit: 4 }
	defer { mailbox.ready.destroy() }
	item := InputFailure{error('message'), false}
	for _ in 0 .. 100 {
		idle := mailbox.idle()?
		assert mailbox.put(item, 1)
		assert idle.cancelled()
		assert mailbox.idle() == none
		assert mailbox.put(item, 1)
		mut batch := mailbox.take()
		assert batch.items.len == 2
		assert !mailbox.ready.try_wait()
		mailbox.complete(mut batch)
		assert mailbox.bytes == 0
	}
	for _ in 0 .. 100 {
		pending := spawn mailbox.take()
		assert mailbox.put(item, 1)
		mut batch := pending.wait()
		assert batch.items.len == 1
		assert !mailbox.ready.try_wait()
		mailbox.complete(mut batch)
	}
	mailbox.stop()
}

fn test_cancelled_queries_respond_without_publishing_partial_results() {
	mut store := &Store{}
	id := store.open('untitled:cancelled', 1, 'fn f() {}')!
	mut session_workspace := &protocol.Workspace{ store: store }
	mut session := Session.new(store, session_workspace)
	session.state = .running
	mut token := &Cancellation{}
	token.cancel()
	params := '{"textDocument":{"uri":"untitled:cancelled"}}'
	body := '{"jsonrpc":"2.0","id":7,"method":"textDocument/documentSymbol",' +
		'"params":${params}}'
	request := Codec{}.decode(body)!
	cancelled := session.handle(request, token: token) as Response
	assert (cancelled.outcome as RemoteError).code == -32800
	assert session.documents.files.cached(id) == none
	completed := session.handle(request) as Response
	assert completed.outcome is Payload
	assert session.documents.files.cached(id) != none
}

fn test_cancellation_distinguishes_id_types_and_reused_requests() {
	mut inbox := &Mailbox{ limit: 4096 }
	defer { inbox.ready.destroy() }
	number := Request{Id(i32(7)), 'workspace/symbol', none}
	text := Request{Id('7'), 'workspace/symbol', none}
	params := Payload.from(CancelParams{number.id})
	cancel := Notification{'$/cancelRequest', params}
	for message in [number.encode(), text.encode(), cancel.encode()] {
		assert inbox.enqueue(Codec{}, message)
	}
	mut batch := inbox.take()
	first := batch.items[0] as Scheduled
	second := batch.items[1] as Scheduled
	assert first.token?.cancelled()
	assert !second.token?.cancelled()
	assert inbox.enqueue(Codec{}, number.encode())
	inbox.finish(first.Registration, 0)
	inbox.finish(second.Registration, 0)
	inbox.complete(mut batch)
	assert inbox.enqueue(Codec{}, cancel.encode())
	mut again := inbox.take()
	newer := again.items[0] as Scheduled
	assert newer.token?.cancelled()
	inbox.finish(newer.Registration, 0)
	inbox.complete(mut again)
	assert inbox.requests.len == 0
}

fn test_receiver_cancels_beyond_the_previous_channel_capacity() {
	mut wire := &QueuedRequests{}
	mut messages := &Mailbox{ limit: 16384 }
	defer { messages.ready.destroy() }
	messages.read(Codec{}, wire)
	batch := messages.take().items
	assert batch.len == 101
	first := batch[0] as Scheduled
	assert (first.message as Request).id == Id(i32(0))
	assert first.token?.cancelled()
	last := batch[100] as Scheduled
	assert (last.message as Notification).method == 'exit'
}

struct QueuedRequests {
mut:
	cursor int
}

fn (mut w QueuedRequests) receive() !string {
	index := w.cursor
	w.cursor++
	if index < 100 {
		return Request{Id(i32(index)), 'workspace/symbol', none}.encode()
	}
	if index == 100 {
		params := Payload.from(CancelParams{Id(i32(0))})
		return Notification{'$/cancelRequest', params}.encode()
	}
	return Notification{'exit', none}.encode()
}

fn test_pending_byte_budget_terminates_without_blocking_intake() {
	mut mailbox := &Mailbox{ limit: 4 }
	defer { mailbox.ready.destroy() }
	item := InputFailure{error('invalid'), false}
	assert mailbox.put(item, 4)
	assert !mailbox.put(item, 1)
	batch := mailbox.take().items
	assert batch.len == 2
	failure := batch[1] as InputFailure
	assert failure.fatal
	mailbox.stop()
	assert !mailbox.put(item, 0)
}

fn test_pending_budget_includes_the_dispatched_batch() {
	mut mailbox := &Mailbox{ limit: 4 }
	defer { mailbox.ready.destroy() }
	item := InputFailure{error('invalid'), false}
	assert mailbox.put(item, 4)
	mut batch := mailbox.take()
	assert mailbox.bytes == 4
	mailbox.complete(mut batch)
	assert mailbox.bytes == 0
	assert batch.items.len == 0
	assert batch.bytes == 0
	assert mailbox.put(item, 4)
	mut active := mailbox.take()
	assert !mailbox.put(item, 1)
	mailbox.complete(mut active)
	mailbox.stop()
}

@[heap]
struct BlockingWire {
	request    string
	cancel     ?&Cancellation
	failure    string
	stop_error string
	released   chan bool = chan bool{cap: 1}
	reading    chan bool = chan bool{cap: 1}
mut:
	writes  []string
	opened  bool
	stopped bool
}

fn BlockingWire.wait(signal chan bool, timeout string) ! {
	select {
		_ := <-signal {
		}
		2 * time.second {
			return error(timeout)
		}
	}
}

fn (mut w BlockingWire) receive() !string {
	if !w.opened {
		w.opened = true
		return w.request
	}
	w.reading <- true
	BlockingWire.wait(w.released, 'receiver timed out')!
	return error('receiver stopped')
}

fn (mut w BlockingWire) send(parts ...string) ! {
	w.writes << parts.join('')
	if mut token := w.cancel {
		token.cancel()
		return
	}
	if w.failure == '' { return }
	BlockingWire.wait(w.reading, 'receiver did not start')!
	return error(w.failure)
}

fn (mut w BlockingWire) stop() ! {
	w.stopped = true
	w.released <- true
	if w.stop_error != '' { return error(w.stop_error) }
}

fn test_receiver_interrupt_failure_reaches_the_server_caller() {
	packet := '{"jsonrpc":"2.0","method":"exit"}'
	wire := &BlockingWire{
		request:    packet
		stop_error: 'interrupt failed'
	}
	client := protocol.Client.start('utf-8')!
	mut app := Server.new(wire, Codec{}, client.session)
	if _ := app.run() {
		assert false
	} else {
		assert err.msg() == wire.stop_error
	}
}

fn test_dispatch_failure_stops_and_joins_the_blocked_receiver() {
	existing := '{"uri":"untitled:removed","value":"old"}'
	params := '{"previousResultIds":[${existing}],"partialResultToken":7}'
	args := Payload.fragments(params)
	request := Request{Id(i32(1)), 'workspace/diagnostic', args}
	wire := &BlockingWire{
		request:    request.encode()
		failure:    'write failed'
		stop_error: 'stop failed'
	}
	client := protocol.Client.start('utf-8')!
	mut app := Server.new(wire, Codec{}, client.session)
	if _ := app.run() {
		assert false
	} else {
		assert err.msg() == 'write failed (stop failed)'
	}
	assert wire.stopped && wire.released.len == 0
	assert wire.writes.len == 1
	note := Codec{}.decode(wire.writes[0])! as Notification
	assert note.method == '$/progress'
}

fn test_workspace_diagnostic_cancel_after_first_report_allows_retry() {
	document := '"textDocument":{"diagnostic":{}}'
	workspace := '"workspace":{"diagnostics":{"refreshSupport":true}}'
	mut client := protocol.Client.initialize('{${document},${workspace}}')!
	token := &Cancellation{}
	wire := &BlockingWire{ cancel: token }
	output := &Outbox{ wire: wire }
	for uri in ['untitled:first', 'untitled:second'] {
		client.store.open(uri, 1, 'fn broken() {')!
	}
	params := '{"previousResultIds":[],"partialResultToken":1}'
	context := RequestContext{ token: token, output: output }
	cancelled := client.request('workspace/diagnostic', params, context)!
	assert (cancelled.outcome as RemoteError).code == -32800
	assert wire.writes.len == 1
	change := '{"changes":[{"uri":"file:///new.v","type":1}]}'
	refresh := client.notify('workspace/didChangeWatchedFiles', change)!
	assert (refresh as Request).method == 'workspace/diagnostic/refresh'
	query := '{"previousResultIds":[]}'
	repeated := client.request('workspace/diagnostic', query)!
	files := (repeated.outcome as Payload).to_json()
	assert files.contains('untitled:first') && files.contains('untitled:second')
	assert wire.writes.len == 1
}

struct PausedFormatter {
	release chan bool
}

fn (f PausedFormatter) format(document Document, control Control) !string {
	_ := <-f.release
	control.poll(0)!
	return document.content + '\n'
}

fn test_formatting_allows_edits_and_rejects_the_outdated_response() {
	for method, _ in external_formats {
		check_outdated_formatting(method)!
	}
}

fn check_outdated_formatting(method string) ! {
	store := &Store{}
	uri := 'untitled:format'
	file := store.open(uri, 1, 'fn main() {}')!
	source := &protocol.Workspace{ store: store }
	formatter := PausedFormatter{chan bool{cap: 1}}
	mut session := Session.new(store, source, DocumentFormatter(formatter))
	session.state = .running
	session.format_on_save = true
	wire := &BlockingWire{}
	mut app := Server.new(wire, Codec{}, session)
	mut inbox := &Mailbox{ limit: 4096 }
	defer { inbox.ready.destroy() }
	opts := '"options":{"tabSize":4,"insertSpaces":false}'
	document := '{"textDocument":{"uri":"${uri}"},${opts}'
	range := positions.Range{ end: positions.Position{0, 3} }
	encoded := json2.encode(range)
	end := match method {
		before_save_method { ',"reason":1}' }
		'textDocument/rangeFormatting' { ',"range":${encoded}}' }
		'textDocument/rangesFormatting' { ',"ranges":[${encoded}]}' }
		else { '}' }
	}
	args := Payload.fragments(document, end)
	call := Request{Id(i32(1)), method, args}
	packet := call.encode()
	assert inbox.enqueue(Codec{}, packet)
	app.dispatch(mut inbox)!
	app.start_jobs(mut inbox)!
	assert inbox.bytes == packet.len
	change := '{"textDocument":{"uri":"${uri}","version":2},' +
		'"contentChanges":[{"text":"fn edited() {}"}]}'
	edit := Notification{'textDocument/didChange', Payload.fragments(change)}
	assert inbox.enqueue(Codec{}, edit.encode())
	app.dispatch(mut inbox)!
	assert store.version(file)! == 2
	assert wire.writes.len == 0
	app.start_jobs(mut inbox)!
	active := app.active or { return error('expected active formatting job') }
	token := active.token or { return error('expected cancellation token') }
	assert token.cancelled()
	formatter.release <- true
	app.dispatch(mut inbox)!
	reply := Codec{}.decode(wire.writes[0])! as Response
	assert (reply.outcome as RemoteError).code == -32801
	assert inbox.bytes == 0
}
