# logic-protocol

CLOS logic protocol for cl-stack (nickname `stack-logic`), slice L0 of Track L:

- terms, atoms and facts as plain data (`(edge 1 2)`, logic variables `?x`), one defined order (`term<`, `fact<`) for every list returned;
- rules `(rule HEAD :- BODY…)` with negation, built-ins (`=`, `/=`, `<`…, `glob`, `prefix`), Dedalus time-step heads `(next …)`, and the ASP shapes (`(rule :- …)`, `(choice LO HI …)`, weak constraints `(weak W TERM…)` or `(weak (W L) TERM…)`) parsed for later backends;
- reserved relation names (`+reserved-relation-names+`): `next`, `choice`, `weak`, `not`, `and`, `rule` and the built-ins (`=`, `/=`, `<`, `<=`, `>`, `>=`, `glob`, `prefix`), matched by symbol name in any package. `(next ?d ?e)` is not an atom; the error names the reserved word;
- weak constraints on any backend (0.2): `weak-instances` grounds weak rules against a program's model and returns the `(weight level . terms)` instances with their ground bodies, ready to compile to a SAT objective; `weak-cost` sums them per level (`:weak-constraints` in `backend-features` means the backend runs them itself);
- range-restriction and stratification checks (`rule-unsafe-variables`, `stratify`); `add-rules` stratifies once per call (0.4), linear in the rules;
- programs: `make-program`, `add-rule(s)`, `assert-fact`, `retract-fact`, an incremental `update` returning a `delta` (added / removed facts of the model), `query` / `holds-p` with `:assume`, `explain` (proof tree or why-not trace; `:depth N` cuts deep proofs, `proof-rules` and `proof-base-facts` summarize any proof), `tick`;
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

- 0.4.1: conformance test `concurrent-assume-negation`: 8 threads of `:assume` reads through `not` (logic-backend-datalog#11).
- 0.4.0: `add-rules` stratifies the batch once (was once per rule, quadratic); `%strata` linear. Errors name reserved relation names (`next`, `choice`, `weak`, …), new `+reserved-relation-names+`. `explain :depth`, `truncate-proof`, `proof-rules`, `proof-truncated-p`; proof summaries walk shared subproofs once. Per-rule checks of a batch now all run before its stratification check.
- 0.3.0: `:assume` no longer writes the program. New GF `backend-assume` (default method rebuilds a fresh state); the thread contract is in the header of `src/program.lisp`. Conformance: `concurrency-test` (8 threads x 200 calls on one program). Tests depend on `bordeaux-threads`.
