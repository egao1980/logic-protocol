---
system: logic-protocol
test-system: logic-protocol/tests
brief: ../lane-cl-stack-optimize-op4-6c2e/docs/capabilities/optimize.md
---

# OP4: logic-protocol/optimize (logic-protocol 0.9.0)

Queue item: https://github.com/egao1980/cl-stack/issues/1135

Implement the system `logic-protocol/optimize` exactly as the brief's section
"OP4 contract: logic-protocol/optimize (logic-protocol 0.9.0)" says. That
section is locked. The tests under `tests/optimize/` are the specification
where the brief is silent.

## What exists

- `logic-protocol.asd` already declares `logic-protocol/optimize`
  (`src/optimize/`) and `logic-protocol/optimize/tests` (`tests/optimize/`),
  and `logic-protocol/tests` depends on the latter. The version is 0.9.0.
- `src/optimize/package.lisp` exports the whole surface. The other files under
  `src/optimize/` are stubs: every function signals an error saying it is not
  implemented. Replace the stubs. Keep the package and its exports.
- `tests/optimize/` fails on the stubs. `tests/` (all of it), this file and
  the brief are read-only.

## Rules of the slice

- Public interface only: use only what `logic-protocol` and
  `optimize-protocol` export. No `pkg::internal`, no `find-symbol`. This holds
  inside this repository too: `logic-protocol/optimize` is another system than
  `logic-protocol`.
- No new dependency of `logic-protocol/optimize` beyond `logic-protocol` and
  `optimize-protocol`. No backend is loaded by it.
- Errors are conditions with restarts (CLHS 9), as the brief lists them.
- Nothing of `logic-protocol` (the core system: `src/*.lisp`) changes.
- A gap in optimize-protocol, a backend or logic-backend-datalog is reported
  in `.team-solve/notes.md` with what is missing; it is not worked around and
  no internal symbol is used.
- Reference checkout of optimize-protocol 0.5.0, read-only:
  `../lane-optimize-protocol-optimize-op4-6c2e`.

## Machine rules (Windows 11, SBCL 2.6.11)

- Lisp source (`.lisp`, `.asd`) is read and written only through the
  `lisp-code` MCP server (`source-*`, `edit`), from the first search. No
  generic grep, Select-String or sed over Lisp source.
- Live work on one named `lisp-image` connection. `repl-spawn` fails in
  cl-repo projects: spawn with `repl-spawn` `command: "ros +Q run --"` and set
  a source registry over `C:/Users/egao1/.local/share/cl-repository/systems/`
  plus this checkout (or run `cl-repo.cmd sync` here first and use
  `.cl-repository/`). Disconnect with kill before returning.
- Shell: PowerShell, every command through
  `pwsh D:\work\cl-workspace\scripts\run_cmd.ps1 -- …` from
  `D:\work\cl-workspace`. `cl-repo` is `cl-repo.cmd`
  (`$env:Path = "$HOME\.roswell\bin;$env:Path"; $env:CL_REPOSITORY_DEST = "$HOME\.cl-repository-client"`);
  never an extensionless `cl-repo`.
- Scratch: `$env:TEMP\optimize-op4-6c2e\<step>`; nothing else outside this
  checkout. Other lanes run beside this one: touch no other folder or process.
