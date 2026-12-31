import { commands, type ExtensionContext, window, workspace } from 'vscode'
import { Client } from './client'
import { NativeDebugger } from './debugger'
import { type CurrentStatus, Server } from './server'
import { Status } from './status'

const restartSettings = ['v.server.path', 'v.compiler.path', 'v.codeLens']

let shutdown: (() => Promise<unknown>) | undefined

export function deactivate() {
  return shutdown?.()
}

export function activate(context: ExtensionContext) {
  const output = window.createOutputChannel('V', { log: true })
  const lldb = new NativeDebugger(message => output.warn(message))
  const status = new Status(context.extension.id)
  const create = (current: CurrentStatus) =>
    new Client(output, current, target => lldb.launch(target))
  const server = new Server(create, status, error => {
    output.error(error instanceof Error ? error.message : String(error))
    output.show(true)
  })
  shutdown = () => Promise.all([server.dispose(), lldb.dispose()])

  const select = () => {
    const id = window.activeTextEditor?.document.languageId
    const visible = id === 'v' || id === 'vmod'
    status.visible = visible
    if (visible) void server.start('automatic')
  }
  context.subscriptions.push(
    output,
    status,
    commands.registerCommand('v.startServer', () => server.start()),
    commands.registerCommand('v.stopServer', () => server.stop()),
    commands.registerCommand('v.restartServer', () => server.restart()),
    commands.registerCommand('v.showOutput', () => output.show(true)),
    window.onDidChangeActiveTextEditor(select),
    workspace.onDidChangeConfiguration(event => {
      const changed = (key: string) => event.affectsConfiguration(key)
      if (restartSettings.some(changed)) void server.restart()
    })
  )

  select()
}
