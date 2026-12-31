import { Disposable, type LogOutputChannel, workspace } from 'vscode'
import {
  type InitializeParams,
  LanguageClient,
  type ProgressToken,
  SemanticTokenTypes,
  State
} from 'vscode-languageclient/node'
import { lensCommands, type Runnable, registerCodeLenses } from './codeLens'
import { configureInlayHints } from './inlayHints'
import type { CurrentStatus } from './server'

const lexical = new Set<string>([
  SemanticTokenTypes.keyword,
  SemanticTokenTypes.comment,
  SemanticTokenTypes.string,
  SemanticTokenTypes.number
])

export class Client extends LanguageClient {
  private readonly bindings: Disposable

  constructor(
    outputChannel: LogOutputChannel,
    current: CurrentStatus,
    debug: (target: Runnable) => Promise<void>
  ) {
    const settings = workspace.getConfiguration('v')
    const command = settings.get<string>('server.path')?.trim()
    if (!command) throw new Error('Set v.server.path to the server executable')
    const compiler = settings.get<string>('compiler.path')?.trim()
    const env = compiler ? { ...process.env, VPLS_VEXE: compiler } : process.env
    const server = { command, options: { env } }
    const codeLens = settings.get('codeLens')
    const options = {
      documentSelector: [
        { language: 'v', scheme: 'file' },
        { language: 'v', scheme: 'untitled' }
      ],
      initializationOptions: { ...lensCommands, codeLens },
      outputChannel
    }
    super('v', 'V', server, options)
    this.bindings = Disposable.from(
      this.observe(current),
      configureInlayHints(this),
      registerCodeLenses(this, env.VPLS_VEXE ?? 'v', debug)
    )
  }

  override dispose(timeout?: number) {
    this.bindings.dispose()
    const failed = this.state === State.StartFailed
    return super.dispose(timeout).catch(error => {
      if (!failed) throw error
    })
  }

  private observe(current: CurrentStatus) {
    let active: ProgressToken | undefined
    this.middleware.handleWorkDoneProgress = (token, value, next) => {
      const begin = value.kind === 'begin'
      if (begin && !value.cancellable) active ??= token
      if (token !== active) return next(token, value)
      if (value.kind === 'report' && !value.message) return
      const text = begin ? value.message || value.title : value.message
      if (value.kind !== 'end') return current()?.progress(text)
      active = undefined
      current()?.progress()
      next(token, value)
    }

    let started = false
    return this.onDidChangeState(({ newState }) => {
      const status = current()
      if (!status) return
      active = undefined
      if (!started && newState !== State.Running) return
      if (newState === State.Starting) return status.update('Restarting')
      if (newState !== State.Running) return status.update('Failed')
      started = true
      const version = this.initializeResult?.serverInfo?.version
      const executable = this.serverProcess?.spawnfile
      if (executable) this.outputChannel.info(`Started ${executable}`)
      status.update('Running', version, executable)
    })
  }

  protected override fillInitializeParams(params: InitializeParams): void {
    super.fillInitializeParams(params)
    const tokens = params.capabilities.textDocument?.semanticTokens
    if (!tokens) return

    tokens.tokenModifiers.push('mutable', 'global')
    tokens.tokenTypes = tokens.tokenTypes.filter(type => !lexical.has(type))
  }
}
