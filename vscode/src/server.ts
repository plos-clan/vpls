import { type LanguageClient, State } from 'vscode-languageclient/node'

export type ServerState =
  | 'Starting'
  | 'Running'
  | 'Restarting'
  | 'Stopping'
  | 'Stopped'
  | 'Failed'

export interface ServerStatus {
  update(state: ServerState, version?: string, executable?: string): void
  progress(message?: string): void
}

export type CurrentStatus = () => ServerStatus | undefined

export class Server {
  private client?: LanguageClient
  private pending = Promise.resolve()
  private generation: number | undefined = 0
  private enabled?: boolean

  constructor(
    private readonly create: (current: CurrentStatus) => LanguageClient,
    private readonly status: ServerStatus,
    private readonly reportError: (error: unknown) => void
  ) {}

  start(mode: 'automatic' | 'manual' = 'manual') {
    if (mode === 'automatic' && this.enabled !== undefined) {
      return this.pending
    }
    if (this.enabled && this.client?.needsStop()) return this.pending
    return this.replace(true)
  }

  stop() {
    return this.replace(false)
  }

  restart() {
    return this.enabled ? this.replace(true) : this.pending
  }

  private replace(enabled: boolean) {
    if (this.generation === undefined) return this.pending
    this.enabled = enabled
    const generation = ++this.generation
    this.pending = this.pending.then(() => this.transition(generation))
    return this.pending
  }

  private async transition(generation: number) {
    const current = () =>
      generation === this.generation ? this.status : undefined
    if (!current()) return
    const starting = this.client ? 'Restarting' : 'Starting'
    this.status.update(this.enabled ? starting : 'Stopping')
    try {
      await this.release()
      if (!current()) return
      if (!this.enabled) return this.status.update('Stopped')

      this.client = this.create(current)
      await this.client.start()
    } catch (error) {
      const logged = this.client?.state === State.StartFailed
      await this.release()?.catch(this.reportError)
      if (!current()) return
      this.status.update('Failed')
      if (!logged) this.reportError(error)
    }
  }

  private release() {
    const client = this.client
    this.client = undefined
    return client?.dispose()
  }

  dispose() {
    this.generation = undefined
    return this.pending.then(() => this.release())
  }
}
