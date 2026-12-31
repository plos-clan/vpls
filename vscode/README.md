# V

V language support for VS Code and VSCodium, powered by vpls. Features include
code completion, navigation, diagnostics, refactoring and semantic highlighting.

## Usage

1. Install `v.vsix` with **Extensions: Install from VSIX**.
2. Add `vpls` to your `PATH` or set `v.server.path` to its absolute path.
3. Open a V file.

For SSH, WSL or Dev Containers, install vpls in the remote environment.

Use **Run** or **Debug** above `main`, or **Run test** above a test function.
Click a reference or implementation count to peek at the matching locations.

Hover over **vpls** in the status bar for server details, controls and settings.

## Development

Run `make` at the repository root to build `build/vpls`. To package the
extension as `dist/v.vsix`, run these commands from `vscode/`.

```sh
bun install --frozen-lockfile
bun run package
```

## Settings

Search for `@ext:wendster.v` in Settings. Changing `v.server.path` or
`v.compiler.path` restarts vpls automatically.

- `v.compiler.path` selects the V compiler for standard library lookup,
  formatting, Run and Debug. It defaults to `VPLS_VEXE` or `v` on `PATH`.
- `v.debugger.path` selects the LLDB debug adapter (`lldb-dap`).
- `v.codeLens.references` and `v.codeLens.implementations` toggle the counts above declarations.
- `v.inlayHints.variableTypes` and `v.inlayHints.parameterNames` toggle
  inferred types and parameter names independently.

Enable `editor.formatOnSave` for V to run `v fmt` on save.
