# vpls

vpls is V's Performant Language Server. It works with any editor that supports
the Language Server Protocol (LSP) over stdio.

The V toolchain is optional at runtime. vpls reads `vlib` to resolve standard
library symbols and invokes `v` only for formatting.

## Usage

Run `make` from the repository root with V and GNU Make installed. The
default C compiler is Clang. The Windows build requires Windows 10 or
later and LLVM-MinGW's Clang.

vpls finds `v` on `PATH` and uses its `vlib`. Override the compiler path with
`VPLS_VEXE` or the standard library directory with `VLIB`.

### VS Code and VSCodium

See the [VS Code extension README](vscode/README.md).

### Zed

Install [V (Vlang)](https://github.com/lv37/zed-v) from Zed's extensions
panel. In `settings.json`, set the server path to your vpls executable.

```json
{
  "lsp": {
    "v": {
      "binary": { "path": "/absolute/path/to/vpls" }
    }
  }
}
```

### Neovim 0.11+

Add this to `init.lua` to enable Neovim's built-in LSP client for V files.

```lua
vim.lsp.config('vpls', {
  cmd = { 'vpls' },
  filetypes = { 'v' },
  root_markers = { 'v.mod', '.git' },
})
vim.lsp.enable('vpls')
```

## Development

The filesystem integration tests create symbolic links. On Windows this
may require Developer Mode or an elevated shell.

To select a specific V compiler, run `make V=/path/to/v`.
Pass arguments with `make fuzz ARGS=100` or `make bench ARGS="interactive 5"`.

- `make test` — Run unit and integration tests
- `make unit` — Run unit tests only
- `make integration` — Build the server and run integration tests
- `make fuzz` — Build and run the fuzzer
- `make check` — Run the tests and the fuzzer
- `make bench` — Build and run benchmarks
- `make fmt` — Format V sources in place
- `make clean` — Remove the entire `build/` directory

## Contributing

Pull requests are currently closed on this repository.
Bug reports, minimal reproducers, and feedback via GitHub Issues are very welcome.

## License

vpls and its VS Code extension are licensed under the [MIT License](LICENSE).
