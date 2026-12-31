module lsp

import json2 { decode_standard }
import modules.text { Encoding }

pub struct WorkspaceFolder {
pub:
	uri  string @[required]
	name string @[required]
}

pub struct SaveFormat {
	enabled bool @[json: 'formatOnSave']
}

pub struct InitializeParams {
pub:
	options           string = 'null'    @[json: 'initializationOptions'; raw]
	capabilities      ClientCapabilities @[required]
	root_uri          ?string            @[json: 'rootUri']
	workspace_folders ?[]WorkspaceFolder @[json: 'workspaceFolders']
}

pub fn (p InitializeParams) lenses() LensOptions {
	options := decode_standard[LensOptions](p.options) or {
		return LensOptions{}
	}
	display := options.display
	if display.implementations { return options }
	if display.references {
		kinds := display.reference_kinds or { return options }
		if kinds.len > 0 { return options }
	}
	return LensOptions{ ...options, locations: '' }
}

pub fn (p InitializeParams) roots() []string {
	if folders := p.workspace_folders { return folders.map(it.uri) }
	if uri := p.root_uri { return [uri] }
	return []
}

pub fn (p InitializeParams) formatting(available bool) ?SaveFormat {
	if !available { return none }
	return decode_standard[SaveFormat](p.options, strict: true) or {
		SaveFormat{}
	}
}

pub struct WorkspaceCapabilities {
pub:
	code_lens       RefreshCapabilities @[json: 'codeLens']
	folders         bool                @[json: 'workspaceFolders']
	diagnostics     RefreshCapabilities
	inlay_hint      RefreshCapabilities @[json: 'inlayHint']
	semantic_tokens RefreshCapabilities @[json: 'semanticTokens']
	watched_files   DynamicRegistration @[json: 'didChangeWatchedFiles']
	symbol          WorkspaceSymbolCapabilities
	file_operations FileOperations[bool]       @[json: 'fileOperations']
	workspace_edit  ?WorkspaceEditCapabilities @[json: 'workspaceEdit']
}

pub struct ValueSet[T] {
pub:
	value_set ?[]T @[json: 'valueSet']
}

pub struct TextDocumentCapabilities {
	NavigationCapabilities
pub:
	synchronization SyncCapabilities
	inlay_hint      ?InlayCapabilities @[json: 'inlayHint']
	rename          RenameCapabilities
	code_action     CodeActionCapabilities @[json: 'codeAction']
	diagnostic      ?DynamicRegistration
	diagnostic_push PublishDiagnosticsCapabilities @[json: 'publishDiagnostics']
	completion      CompletionCapabilities
	hover           HoverCapabilities
	signature_help  SignatureCapabilities @[json: 'signatureHelp']
	semantic_tokens ?SemanticCapabilities @[json: 'semanticTokens']
	document_symbol SymbolCapabilities    @[json: 'documentSymbol']
	range_format    RangeOptions          @[json: 'rangeFormatting']
	folding_range   FoldingCapabilities   @[json: 'foldingRange']
}

pub struct RefreshCapabilities {
pub:
	refresh_support bool @[json: 'refreshSupport']
}

pub struct DynamicRegistration {
pub:
	dynamic_registration bool @[json: 'dynamicRegistration']
}

pub struct GeneralCapabilities {
pub:
	position_encodings ?[]string @[json: 'positionEncodings']
}

pub struct ServerInfo {
pub:
	name    string
	version string
}

pub struct InitializeResult {
pub:
	capabilities ServerCapabilities
	server_info  ServerInfo @[json: 'serverInfo']
}

pub struct ResolveSupport {
pub:
	properties []string
}

pub struct ResolveProvider {
pub:
	resolve_provider bool @[json: 'resolveProvider']
}

pub struct ServerCapabilities {
pub:
	workspace           ?WorkspaceServerCapabilities
	position_encoding   Encoding               @[json: 'positionEncoding']
	text_document_sync  SyncOptions            @[json: 'textDocumentSync']
	semantic_tokens     ?SemanticProvider      @[json: 'semanticTokensProvider']
	diagnostic_provider ?DiagnosticOptions     @[json: 'diagnosticProvider']
	signature_help      SignatureProvider      @[json: 'signatureHelpProvider']
	code_lens           ?ResolveProvider       @[json: 'codeLensProvider']
	execute_command     ?ExecuteCommandOptions @[json: 'executeCommandProvider']
	code_actions        ?CodeActionOptions     @[json: 'codeActionProvider']
	rename              RenameOptions          @[json: 'renameProvider']
	completion          CompletionProvider     @[json: 'completionProvider']

	formatting       bool          @[json: 'documentFormattingProvider']
	range_formatting ?RangeOptions @[json: 'documentRangeFormattingProvider']
	on_type          OnTypeOptions @[json: 'documentOnTypeFormattingProvider']

	hover               bool = true     @[json: 'hoverProvider']
	declaration         bool = true     @[json: 'declarationProvider']
	definition          bool = true     @[json: 'definitionProvider']
	type_definition     bool = true     @[json: 'typeDefinitionProvider']
	implementation      bool = true     @[json: 'implementationProvider']
	call_hierarchy      bool = true     @[json: 'callHierarchyProvider']
	type_hierarchy      bool = true     @[json: 'typeHierarchyProvider']
	inlay_hints         ResolveProvider @[json: 'inlayHintProvider']
	colors              bool = true     @[json: 'colorProvider']
	document_links      ResolveProvider @[json: 'documentLinkProvider']
	references          bool = true     @[json: 'referencesProvider']
	document_highlights bool = true     @[json: 'documentHighlightProvider']
	workspace_symbols   ResolveProvider @[json: 'workspaceSymbolProvider']
	document_symbols    bool = true     @[json: 'documentSymbolProvider']
	selection_ranges    bool = true     @[json: 'selectionRangeProvider']
	folding_ranges      bool = true     @[json: 'foldingRangeProvider']
}

pub struct WorkspaceServerCapabilities {
pub:
	file_operations   ?FileProviders         @[json: 'fileOperations']
	workspace_folders WorkspaceFolderSupport @[json: 'workspaceFolders']
}

pub struct WorkspaceFolderSupport {
pub:
	supported            bool = true
	change_notifications bool @[json: 'changeNotifications']
}

pub struct SyncOptions {
pub:
	open_close bool = true @[json: 'openClose']
	change     i32  = 2
	save       bool
	save_edits bool @[json: 'willSaveWaitUntil']
}

pub struct SyncCapabilities {
	did_save   bool @[json: 'didSave']
	save_edits bool @[json: 'willSaveWaitUntil']
}

pub struct ClientCapabilities {
pub:
	window        WindowCapabilities
	workspace     WorkspaceCapabilities
	general       ?GeneralCapabilities
	text_document TextDocumentCapabilities @[json: 'textDocument']
}

pub fn (c ClientCapabilities) encoding() Encoding {
	general := c.general or { return .utf16 }
	names := general.position_encodings or { return .utf16 }
	for name in names {
		if name == 'utf-8' { return .utf8 }
		if name == 'utf-16' { return .utf16 }
		if name == 'utf-32' { return .utf32 }
	}
	return .utf16
}

pub fn (c ClientCapabilities) tokens() !TokenOptions {
	tokens := c.text_document.semantic_tokens or { return TokenOptions{} }
	return tokens.options()
}

pub fn (c ClientCapabilities) negotiate(tool ?SaveFormat) ServerCapabilities {
	actions := CodeActionOptions.negotiate(c)
	folders := WorkspaceFolderSupport{true, c.workspace.folders}
	workspace := WorkspaceServerCapabilities{
		workspace_folders: folders
		file_operations:   c.workspace.file_operations.provider()
	}
	document := c.text_document
	client := document.synchronization
	requested := tool or { SaveFormat{} }
	sync := SyncOptions{
		save:       client.did_save
		save_edits: client.save_edits && requested.enabled
	}
	ranges := if tool != none { document.range_format } else { none }
	deferred := 'location.range' in c.workspace.symbol.resolve.properties
	return ServerCapabilities{
		workspace:           workspace
		document_links:      ResolveProvider{true}
		workspace_symbols:   ResolveProvider{deferred}
		formatting:          tool != none
		range_formatting:    ranges
		text_document_sync:  sync
		position_encoding:   c.encoding()
		diagnostic_provider: DiagnosticOptions.negotiate(c)
		rename:              RenameOptions{document.rename.prepare_support}
		code_actions:        actions
	}
}
