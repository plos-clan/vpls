import { basename } from 'node:path'
import {
  commands,
  Disposable,
  ProcessExecution,
  Range,
  Task,
  TaskScope,
  type TextDocument,
  tasks,
  type WorkspaceFolder,
  window,
  workspace
} from 'vscode'
import {
  CodeLensRequest,
  ExecuteCommandRequest,
  type LanguageClient,
  type Location,
  type OptionalVersionedTextDocumentIdentifier,
  type Position
} from 'vscode-languageclient/node'

export const lensCommands = {
  runnableCommand: 'v.run',
  debugCommand: 'v.debug',
  showReferencesCommand: 'v.showLocations'
}

interface LensLocations {
  uri: string
  position: Position
  locations: Location[]
  interfaces?: string[]
}

interface RunnableAnchor {
  uri: string
  revision: number
  offset: number
}

interface RunPlan {
  cwd: string
  args: string[]
  textDocument: OptionalVersionedTextDocumentIdentifier
}

export interface Runnable {
  compiler: string
  cwd: string
  args: string[]
  name: string
  folder?: WorkspaceFolder
}

function run({ compiler, args, cwd, name, folder }: Runnable) {
  const execution = new ProcessExecution(compiler, args, { cwd })
  const definition = { type: 'v', compiler, args, cwd }
  const scope = folder ?? TaskScope.Workspace
  const task = new Task(definition, scope, name, 'V', execution)
  return tasks.executeTask(task)
}

function configureLenses(client: LanguageClient) {
  const { method, type } = CodeLensRequest
  const feature = client.getFeature(method)
  const encode = client.code2ProtocolConverter
  const decode = client.protocol2CodeConverter
  type Coverage = { request: number; ranges: Range[] }
  const coverage = new WeakMap<TextDocument, Coverage>()
  let sequence = 0

  const visible = (doc: TextDocument) =>
    window.visibleTextEditors.flatMap(view =>
      view.document === doc ? view.visibleRanges : []
    )

  const covers = (ranges: Range[], areas: readonly Range[]) =>
    areas.every(area => ranges.some(r => r.contains(area)))

  const refresh = (doc: TextDocument) => {
    coverage.delete(doc)
    feature.getProvider(doc)?.onDidChangeCodeLensEmitter.fire()
  }

  client.middleware.provideCodeLenses = async (doc, token, next) => {
    const request = ++sequence
    const version = doc.version
    const ranges = visible(doc).map(({ start, end }) => {
      const height = end.line - start.line + 1
      const first = Math.max(0, start.line - height)
      const last = Math.min(doc.lineCount - 1, end.line + height)
      const limit = doc.lineAt(last).range.end
      return new Range(first, 0, limit.line, limit.character)
    })
    if (!ranges.length) return next(doc, token)
    const params = {
      ...encode.asCodeLensParams(doc),
      resolveRanges: ranges.map(range => encode.asRange(range))
    }
    const items = await client
      .sendRequest(type, params, token)
      .catch(error => client.handleFailedRequest(type, token, error, null))
    if (!items || token.isCancellationRequested) return
    const result = await decode.asCodeLenses(items, token)
    if (token.isCancellationRequested || doc.version !== version) return
    const current = coverage.get(doc)
    const panes = visible(doc)
    if (!covers(ranges, panes)) {
      if (!current || !covers(current.ranges, panes)) refresh(doc)
      return
    }
    if (current && request < current.request) {
      return covers(ranges, current.ranges) ? result : undefined
    }
    coverage.set(doc, { request, ranges })
    return result
  }

  return window.onDidChangeTextEditorVisibleRanges(event => {
    const doc = event.textEditor.document
    const ranges = coverage.get(doc)?.ranges
    if (ranges && !covers(ranges, event.visibleRanges)) refresh(doc)
  })
}

export function registerCodeLenses(
  client: LanguageClient,
  compiler: string,
  debug: (target: Runnable) => Promise<void>
) {
  const convert = client.protocol2CodeConverter
  const chooseInterface = async (names: string[], sites: Location[]) => {
    if (sites.length <= 1) return sites[0]
    const choices = sites.map((site, index) => ({
      label: names[index] ?? basename(site.uri),
      description: workspace.asRelativePath(convert.asUri(site.uri)),
      site
    }))
    const choice = await window.showQuickPick(choices, {
      placeHolder: 'Go to interface'
    })
    return choice?.site
  }
  const show = async (target: LensLocations) => {
    const names = target.interfaces
    if (names) {
      const site = await chooseInterface(names, target.locations)
      if (!site) return
      const { uri, range } = convert.asLocation(site)
      return window.showTextDocument(uri, { selection: range })
    }
    const locations = await convert.asReferences(target.locations)
    return commands.executeCommand(
      'editor.action.showReferences',
      convert.asUri(target.uri),
      convert.asPosition(target.position),
      locations
    )
  }

  const launch = async (
    anchor: RunnableAnchor,
    execute: (target: Runnable) => Thenable<unknown>
  ) => {
    if (!compiler) throw new Error('Set v.compiler.path to run or debug V code')
    const uri = convert.asUri(anchor.uri)
    const key = uri.toString()
    const document = workspace.textDocuments.find(d => d.uri.toString() === key)
    if (document?.isDirty && !(await document.save())) return

    const params = { command: 'vpls.resolveRunnable', arguments: [anchor] }
    const plan = await client.sendRequest<RunPlan>(
      ExecuteCommandRequest.method,
      params
    )
    const stale = document && document.version !== plan.textDocument.version
    if (document?.isClosed || document?.isDirty || stale) {
      throw new Error('The V source changed. Select the updated CodeLens.')
    }

    const { cwd, args } = plan
    const name = (args[0] === '-run-only' && args[1]) || basename(cwd)
    const folder = workspace.getWorkspaceFolder(uri)
    await execute({ compiler, args, cwd, name, folder })
  }

  return Disposable.from(
    configureLenses(client),
    commands.registerCommand(lensCommands.showReferencesCommand, show),
    commands.registerCommand(lensCommands.runnableCommand, anchor =>
      launch(anchor, run)
    ),
    commands.registerCommand(lensCommands.debugCommand, anchor =>
      launch(anchor, debug)
    )
  )
}
