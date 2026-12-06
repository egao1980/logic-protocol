# logic-protocol

CLOS logic protocol for cl-stack (nickname `stack-logic`), slice L0 of Track L:

- terms, atoms and facts as plain data (`(edge 1 2)`, logic variables `?x`), one defined order (`term<`, `fact<`) for every list returned;
- rules `(rule HEAD :- BODY…)` with negation, built-ins (`=`, `/=`, `<`…, `glob`, `prefix`), Dedalus time-step heads `(next …)`, and the ASP shapes (`(rule :- …)`, `(choice LO HI …)`, weak constraints `(weak W TERM…)` or `(weak (W L) TERM…)`) parsed for later backends;
- weak constraints on any backend (0.2): `weak-instances` grounds weak rules against a program's model and returns the `(weight level . terms)` instances with their ground bodies, ready to compile to a SAT objective; `weak-cost` sums them per level (`:weak-constraints` in `backend-features` means the backend runs them itself);
- range-restriction and stratification checks (`rule-unsafe-variables`, `stratify`);
- programs: `make-program`, `add-rule(s)`, `assert-fact`, `retract-fact`, an incremental `update` returning a `delta` (added / removed facts of the model), `query` / `holds-p` with `:assume`, `explain` (proof tree or why-not trace), `tick`;
- threads (0.3): reads (`query`, `holds-p`, `explain`, `weak-instances`, `program-facts`), with or without `:assume`, never write the program, so many threads can read one program at once; writes (`add-rules`, `update`, `tick`) need it to themselves. `:assume` reads a state from `backend-assume` (default: a fresh state; backends override it with an overlay);
- budgets on every operation, and CLHS 9 conditions with restarts: `logic-unsafe-rule`, `logic-unstratifiable` (`drop-rule`, `use-backend`), `logic-unsupported-rule`, `logic-budget-exceeded` (`continue`, `use-value`), `logic-no-backend`.

No backend inside. The default is [logic-backend-datalog](https://github.com/egao1980/logic-backend-datalog).

## Systems

| System | What |
|--------|------|
| `logic-protocol` | the protocol |
| `logic-protocol/tests` | protocol tests on a mock backend (checks, restarts, migration, normalization, budgets) |
| `logic-protocol/conformance` | the backend conformance suite: runs against `*logic-backend*`, skips what a backend's `backend-features` lack. Every backend (Datalog now, ASP in L5, Prolog in L6) runs it from its own test-op |

Design: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md).

## License

MIT — see [LICENSE](LICENSE).

## Changes

- 0.3.0: `:assume` no longer writes the program. New GF `backend-assume` (default method rebuilds a fresh state); the thread contract is in the header of `src/program.lisp`. Conformance: `concurrency-test` (8 threads x 200 calls on one program). Tests depend on `bordeaux-threads`.
