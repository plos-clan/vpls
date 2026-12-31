import {
  StatusBarAlignment as Align,
  commands,
  MarkdownString,
  window
} from 'vscode'
import type { ServerState, ServerStatus } from './server'

const labels: Partial<Record<ServerState, string>> = {
  Running: 'vpls',
  Stopped: '$(stop-circle) vpls',
  Failed: '$(warning) vpls'
}

export class Status implements ServerStatus {
  private readonly item = window.createStatusBarItem('vpls', Align.Left)
  private readonly settings: string
  private state: ServerState = 'Stopped'
  private name = 'vpls'
  private executable?: string
  private message?: string
  private delay?: NodeJS.Timeout

  constructor(extension: string) {
    this.item.name = 'V Language Server'
    const args = JSON.stringify([`@ext:${extension}`])
    this.settings = `?${encodeURIComponent(args)}`
  }

  set visible(value: boolean) {
    if (value) this.item.show()
    else this.item.hide()
  }

  update(state: ServerState, version?: string, executable?: string) {
    this.state = state
    this.name = version ? `vpls ${version}` : 'vpls'
    this.executable = executable
    const stopped = state === 'Stopped'
    this.item.command = stopped ? 'v.startServer' : 'v.showOutput'
    void commands.executeCommand('setContext', 'v.serverState', state)
    this.reset()
    this.render()
  }

  progress(message?: string) {
    if (message === this.message) return
    if (!message && this.delay) return this.reset()
    if (!this.message) this.delay = setTimeout(this.render, 300)
    this.message = message
    if (!this.delay) this.render()
  }

  private reset() {
    clearTimeout(this.delay)
    this.delay = undefined
    this.message = undefined
  }

  dispose() {
    this.reset()
    this.item.dispose()
  }

  private readonly render = () => {
    this.delay = undefined
    const status = this.message ?? this.state
    const idle = !this.message && labels[this.state]
    const label = `${this.name} · ${status}`
    this.item.text = idle || `$(loading~spin) vpls ${status}`
    this.item.accessibilityInformation = { label }
    this.item.tooltip = this.tooltip(status)
  }

  private tooltip(status: string) {
    const card = new MarkdownString('**', true)
    card.appendText(this.name).appendMarkdown('** · ').appendText(status)
    if (this.executable) card.appendText(`\n${this.executable}`)
    card.appendMarkdown('\n\n---')

    const enabledCommands: string[] = []
    const link = (id: string, title: string, query = '') => {
      enabledCommands.push(id)
      card.appendMarkdown(`\n\n[${title}](command:${id}${query})`)
    }
    if (this.state === 'Stopped' || this.state === 'Failed') {
      link('v.startServer', '$(play) Start Server')
    }
    link('v.showOutput', '$(terminal) Open Logs')
    const settings = 'workbench.action.openSettings'
    link(settings, '$(gear) Settings', this.settings)
    if (this.state === 'Running') {
      link('v.restartServer', '$(debug-restart) Restart Server')
      link('v.stopServer', '$(debug-stop) Stop Server')
    }
    card.isTrusted = { enabledCommands }
    return card
  }
}
