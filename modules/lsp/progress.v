module lsp

import modules.rpc { Notification, Payload, Request }

pub struct WindowCapabilities {
pub:
	work_done_progress bool @[json: 'workDoneProgress']
}

pub struct ProgressToken {
pub:
	id string @[json: 'token']
}

pub enum ProgressKind {
	begin
	report
	end
}

pub struct WorkDone {
pub:
	kind    ProgressKind
	title   string @[omitempty]
	message string @[omitempty]
}

struct ProgressParams {
	token string
	value WorkDone
}

pub fn (p ProgressToken) create() Request {
	method := 'window/workDoneProgress/create'
	return Request{p.id, method, Payload.from(p)}
}

pub fn (p ProgressToken) notify(value WorkDone) Notification {
	params := ProgressParams{p.id, value}
	return Notification{'$/progress', Payload.from(params)}
}
