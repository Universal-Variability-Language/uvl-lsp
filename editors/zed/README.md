# UVL for Zed

Support for the [Universal Variability Language](https://github.com/Universal-Variability-Language) in the
[Zed](https://zed.dev) editor: syntax highlighting, outline, bracket matching and indentation from the
tree-sitter grammar of this repository, and completions, error messages, goto definition, inlays and analysis
from the UVL language server (UVLS).

## Install

The extension is not in the extension registry of Zed yet. Install it from a checkout of this repository: open
the command palette, run `zed: install dev extension` and select the folder `editors/zed`. Zed needs
[Rust](https://rustup.rs) to build a dev extension.

## The language server

The extension looks for the server in this order:

1. `lsp.uvls.binary.path` in the Zed settings;
2. `uvls` on the `PATH`;
3. the latest [release](https://github.com/Universal-Variability-Language/uvl-lsp/releases) for your platform,
   which it downloads (Linux and macOS on x86-64 and ARM, Windows on x86-64).

```json
{
  "lsp": {
    "uvls": {
      "binary": { "path": "/path/to/uvls" }
    }
  }
}
```

The analysis of a feature model needs [z3](https://github.com/Z3Prover/z3) on the `PATH`, see the
[README](../../README.md#z3-support) of the repository.

## Not supported

The configuration editor and the visualization of a feature model are part of the extension for VS Code; Zed
extensions cannot open a web view.

## Development

```sh
cd editors/zed && cargo build --target wasm32-wasip2
```

The grammar is `tree-sitter-uvl` of this repository, at the commit that `rev` in `extension.toml` names. Zed
compiles `src/parser.c` and `src/scanner.c` of the grammar to WebAssembly. After a change of the grammar, set
`rev` to the commit that holds it. To try a change of the grammar that is not pushed, point `repository` in
`extension.toml` at your checkout (`file:///path/to/uvl-lsp`) and `rev` at its commit.

The queries in `languages/uvl` use the capture names of Zed, which differ from those of
`tree-sitter-uvl/queries/highlights.scm`.
