module server

import v.vmod
import modules.analysis { File }
import modules.formatting { DocumentFormatter }
import modules.lsp {
	DocumentParams,
	PositionParams,
	ServerCapabilities,
	TokenDeltaParams,
}
import modules.rpc {
	Fault,
	Message,
	Notification,
	Payload,
	RemoteError,
	Request,
	Response,
}
import modules.task { Control }
import modules.vfs
import modules.project {
	ImportContext,
	ImportLookup,
	SourceInputs,
	RenameContexts,
	RenameQuery,
	WorkspaceInputs,
	RenamePlan,
	PathRenames,
}

pub interface WorkspaceSource {
	project.EntryResolver
	workers int

	read(uri string) !string
	run_file(uri string) !project.RunFile
	import_context(uri string) !ImportContext
	imports(context ImportContext, inputs SourceInputs) !ImportLookup
	discover(input WorkspaceInputs) !project.Workspace
	rename_contexts(q RenameQuery, input WorkspaceInputs) !RenameContexts
	rename_files(moves PathRenames, input WorkspaceInputs) !RenamePlan
}

enum State {
	uninitialized
	initializing
	running
	shutdown
}

const token_refresh = 'workspace/semanticTokens/refresh'
const lens_refresh = 'workspace/codeLens/refresh'
const hint_refresh = 'workspace/inlayHint/refresh'
const diagnostic_refresh = 'workspace/diagnostic/refresh'

@[flag]
enum RefreshScope {
	document
	workspace
}

enum RefreshState {
	idle
	queued
	pending
	dirty
}

struct Subscription {
mut:
	scope RefreshScope
	state RefreshState
}

type RefreshQueue = map[string]Subscription

fn (mut q RefreshQueue) observe(method string, scope RefreshScope) {
	sub := q[method] or { return }
	q[method].scope = sub.scope | scope
}

fn (mut q RefreshQueue) changed(scope RefreshScope) Action {
	for _, mut sub in q {
		if !sub.scope.has(scope) { continue }
		if sub.state == .idle { sub.state = .queued }
		if sub.state == .pending { sub.state = .dirty }
	}
	return q.dispatch()
}

fn (mut q RefreshQueue) acknowledge(method string, response Response) Action {
	sub := q[method] or { return Silent{} }
	if sub.state !in [.pending, .dirty] { return Silent{} }
	retry := sub.state == .dirty && response.outcome !is RemoteError
	q[method].state = if retry { .queued } else { .idle }
	return q.dispatch()
}

fn (mut q RefreshQueue) dispatch() Action {
	for method, mut sub in q {
		if sub.state != .queued { continue }
		sub.state = .pending
		return Request{ id: method, method: method }
	}
	return Silent{}
}

pub struct Silent {}

pub struct Exit {
pub:
	code int
}

pub type Action = DocumentJob | Exit | Silent | rpc.Notification | rpc.Request | rpc.Response

@[params]
pub struct RequestContext {
	Control
	output     ?&Outbox
	background ?Registration
}

const request_cancelled = Fault{.request_cancelled, 'request cancelled'}

struct Call {
	Request
	RequestContext
}

fn (call Call) execute(mut session Session) Action {
	call.poll(0) or { return Response.failure(call.id, request_cancelled) }
	action := session.request(call) or {
		Action(Response.failure(call.id, err))
	}
	call.poll(0) or { return Response.failure(call.id, request_cancelled) }
	return action
}

type RequestHandler = fn (mut Session, Call) !Payload

const request_handlers = map[string]RequestHandler{
	'textDocument/diagnostic':           DiagnosticReports.document
	'workspace/diagnostic':              DiagnosticReports.workspace
	'textDocument/documentSymbol':       StructureReports.serve
	'workspace/willRenameFiles':         WorkspaceRename.relocate
	'workspace/symbol':                  SymbolIndexer.search
	'workspaceSymbol/resolve':           SymbolIndexer.resolve
	'textDocument/selectionRange':       StructureReports.selection
	folding_method:                      StructureReports.serve
	'textDocument/semanticTokens/full':  TokenCache.serve[DocumentParams]
	token_range_method:                  range_tokens
	token_delta_method:                  TokenCache.serve[TokenDeltaParams]
	'textDocument/hover':                DocumentPosition.hover
	'completionItem/resolve':            Suggestions.resolve
	'textDocument/completion':           Suggestions.list
	'textDocument/signatureHelp':        DocumentPosition.signature
	'textDocument/documentColor':        DocumentColors.list
	'textDocument/colorPresentation':    DocumentColors.present
	'textDocument/documentLink':         StructureReports.links
	'documentLink/resolve':              StructureReports.resolve_link
	'textDocument/inlayHint':            InlayQuery.list
	'inlayHint/resolve':                 InlayQuery.resolve
	goto_declaration:                    DocumentPosition.navigate
	'textDocument/definition':           DocumentPosition.navigate
	goto_type:                           DocumentPosition.navigate
	goto_impl:                           DocumentPosition.navigate
	prepare_calls_method:                DocumentPosition.prepare
	'textDocument/prepareTypeHierarchy': DocumentPosition.prepare
	incoming_calls_method:               HierarchyQuery.request
	outgoing_calls_method:               HierarchyQuery.request
	supertypes_method:                   HierarchyQuery.request
	'typeHierarchy/subtypes':            HierarchyQuery.request
	'textDocument/references':           ReferenceSet.request
	'codeLens/resolve':                  FileLenses.resolve
	'textDocument/codeLens':             FileLenses.list
	'workspace/executeCommand':          FileLenses.execute
	'textDocument/codeAction':           CodeActions.list
	'codeAction/resolve':                CodeActions.resolve
	'textDocument/prepareRename':        RenameBinding.prepare
	'textDocument/rename':               WorkspaceRename.request
	'textDocument/documentHighlight':    DocumentPosition.highlights
	'textDocument/onTypeFormatting':     DocumentJob.on_type
}

@[heap; noinit]
pub struct Session {
	formatter ?DocumentFormatter
mut:
	state              State
	documents          Documents
	outline_options    lsp.SymbolOptions
	fold_options       lsp.FoldingOptions
	navigation         lsp.NavigationCapabilities
	hover_format       lsp.MarkupKind
	token_options      lsp.TokenOptions
	refresh            RefreshQueue
	progress           IndexProgress
	signature_options  lsp.SignatureOptions
	inlay_fields       lsp.HintFields
	format_on_save     bool
	watch_files        bool
	versioned_edits    bool
	action_options     lsp.CodeActionOptions
	lenses             lsp.LensOptions
	completion_options lsp.CompletionOptions
}

pub fn Session.new(store &vfs.Store, source WorkspaceSource,
	formatter ?DocumentFormatter) &Session {
	synchronization := Documents.new(store, source)
	return &Session{
		formatter: formatter
		documents: synchronization
	}
}

pub fn (mut s Session) handle(message Message, ctx RequestContext) Action {
	s.documents.files.cancel_with(ctx.token)
	defer {
		s.documents.files.cancel_with(none)
		s.documents.trim()
	}
	return match message {
		Request { Call{message, ctx}.execute(mut s) }
		Notification { s.notification(message) }
		Response { s.acknowledged(message) }
	}
}

fn (mut s Session) request(request Call) !Action {
	if request.method == 'initialize' {
		return Response{request.id, s.initialize(request.Request)!}
	}
	if s.state == .uninitialized || s.state == .initializing {
		return Fault{.not_initialized, 'server is not initialized'}
	}
	if s.state == .shutdown {
		return Fault{.invalid_request, 'server is shut down'}
	}
	shutdown := request.method == 'shutdown'
	if shutdown && request.params != none {
		return Fault{.invalid_params, 'shutdown takes no parameters'}
	}
	if shutdown {
		if mut out := request.output { s.progress.finish(mut out)! }
		s.state = .shutdown
		return Response{request.id, Payload{}}
	}
	method := request.method
	if handler := request_handlers[method] {
		return Response{request.id, handler(mut s, request)!}
	}
	if format := external_formats[method] { return format(mut s, request) }
	return Fault{.method_not_found, 'unknown method: ${method}'}
}

fn (mut s Session) initialize(request Request) !Payload {
	if s.state != .uninitialized {
		return Fault{.invalid_request, 'initialize is only allowed once'}
	}
	initialized := request.arguments[lsp.InitializeParams]()!
	manifest := vmod.decode(@VMOD_FILE)!
	capabilities := s.configure(initialized) or {
		return Fault{.invalid_params, err.msg()}
	}
	s.action_options = capabilities.code_actions or { lsp.CodeActionOptions{} }
	client := initialized.capabilities
	s.watch_files = client.workspace.watched_files.dynamic_registration
	if client.window.work_done_progress { s.progress.state = .idle }
	info := lsp.ServerInfo{manifest.name, manifest.version}
	result := lsp.InitializeResult{capabilities, info}
	s.state = .initializing
	return Payload.from(result)
}

fn (mut s Session) configure(params lsp.InitializeParams) !ServerCapabilities {
	client := params.capabilities
	document := client.text_document
	edits := client.workspace.workspace_edit or { lsp.WorkspaceEditCapabilities{} }
	s.versioned_edits = edits.document_changes
	folding := document.folding_range.options()!
	tokens := client.tokens()!
	delta := project.Folders{ added: params.roots() }
	mut d := &s.documents
	d.folders = d.folders.update(d.workspace_source, delta)!
	s.completion_options = document.completion.options()
	s.fold_options = folding
	s.outline_options = document.document_symbol.options()
	s.documents.symbols.options = client.workspace.symbol.options()
	s.navigation = document.NavigationCapabilities
	s.hover_format = lsp.MarkupKind.preferred(document.hover.content_format)
	s.signature_options = document.signature_help.options()
	s.inlay_fields = lsp.HintFields.negotiate(document.inlay_hint)
	s.token_options = tokens
	refresh := client.workspace.semantic_tokens.refresh_support
	if refresh && tokens.provider != none {
		s.refresh[token_refresh] = Subscription{}
	}
	if document.diagnostic == none {
		versioned := document.diagnostic_push.version_support
		s.documents.publisher = &DiagnosticPublisher{ versioned: versioned }
	} else if client.workspace.diagnostics.refresh_support {
		s.refresh[diagnostic_refresh] = Subscription{}
	}
	if client.workspace.inlay_hint.refresh_support {
		s.refresh[hint_refresh] = Subscription{}
	}
	s.lenses = params.lenses()
	lenses := s.lenses.provider()
	commands := if s.lenses.runnables() {
		lsp.ExecuteCommandOptions{}
	} else {
		none
	}
	if lenses != none && client.workspace.code_lens.refresh_support {
		s.refresh[lens_refresh] = Subscription{}
	}
	base := client.negotiate(params.formatting(s.formatter != none))
	s.documents.symbols.deferred = base.workspace_symbols.resolve_provider
	s.documents.encoding = base.position_encoding
	s.format_on_save = base.text_document_sync.save_edits
	return ServerCapabilities{
		...base
		inlay_hints:     lsp.ResolveProvider{s.inlay_fields.deferred()}
		code_lens:       lenses
		execute_command: commands
		semantic_tokens: tokens.provider
	}
}

fn (mut s Session) acknowledged(response Response) Action {
	if s.state != .running { return Silent{} }
	id := response.id or { return Silent{} }
	if id !is string { return Silent{} }
	if action := s.progress.acknowledge(id, response) { return action }
	if id != lsp.workspace_files.id {
		return s.refresh.acknowledge(id, response)
	}
	if !s.watch_files { return Silent{} }
	s.watch_files = false
	if response.outcome !is RemoteError {
		roots := s.documents.folders.paths
		s.documents.directories = &project.DirectoryCache{ watched: roots }
		return Silent{}
	}
	detail := response.outcome.message
	message := lsp.LogMessage{
		message: 'file watching registration failed: ${detail}'
	}
	return Notification{'window/logMessage', Payload.from(message)}
}

fn (mut s Session) notification(note Notification) Action {
	if note.method == 'exit' {
		return Exit{if s.state == .shutdown { 0 } else { 1 }}
	}
	if note.method == 'initialized' && s.state == .initializing {
		s.state = .running
		if !s.watch_files { return Silent{} }
		watch := lsp.workspace_files
		params := lsp.RegistrationParams{[watch]}
		body := Payload.from(params)
		return Request{watch.id, 'client/registerCapability', body}
	}
	if s.state != .running {
		return Silent{}
	}
	mut d := &s.documents
	before := WorkspaceVersion.of(d)
	d.synchronize(note) or {
		message := lsp.LogMessage{ message: '${note.method}: ${err.msg()}' }
		return Notification{'window/logMessage', rpc.Payload.from(message)}
	}
	if s.refresh.len == 0 { return Silent{} }
	scope := before.refresh(d) or { return Silent{} }
	return s.refresh.changed(scope)
}

fn (mut s Session) prime_workspace() ! {
	mut d := &s.documents
	read := WorkspaceRead.open(mut d, .consumers)!
	indexer := SymbolIndexer{d.files.OutlineScanner, &read}
	indexer.prepare()!
	if !s.completion_options.auto_import { return }
	id := d.store.last_open_file() or { return }
	d.synchronized(id)!
	uri := d.store.uri(id)!
	ExportRequest.open(mut d, uri)!
}

fn (mut s Session) position(params PositionParams) !DocumentPosition {
	view := s.documents.view(params.text_document.uri)!
	encoding := s.documents.encoding
	offset := params.position.offset(view.text, encoding)!
	source := s.documents.files.source(view)!
	return DocumentPosition{source, offset, &s.documents}
}

fn (mut s Session) analysis(uri string) !File {
	view := s.documents.view(uri)!
	return s.documents.files.parse(view, .file)
}
