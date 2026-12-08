# logic-protocol

CLOS logic protocol for cl-stack (nickname `stack-logic`), slice L0 of Track L:

- terms, atoms and facts as plain data (`(edge 1 2)`, logic variables `?x`), one defined order (`term<`, `fact<`) for every list returned;
- real numbers (0.6): rationals (`9/10`) are constants and compare with integers in `<`, `<=`, `>`, `>=`, `=`, `/=`. A float is read exactly, as `(rational x)`, by every front function (`exact-form`), so `0.5d0` and `1/2` are one constant and a comparison gives the same answer as the float comparison. NaN and infinities are refused (`logic-syntax-error`);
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
| `logic-protocol/conformance` | the backend conformance suite: runs against `*logic-backend*`, skips what a backend's `backend-features` lack. Every backend (Datalog now, ASP in L5, Prolog in L6) runs it from its own test-op. Every test that builds a program ends with `check-model` |

Design: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md).

## Checking a model (`check-model`, 0.5)

`logic-protocol/conformance` has a checker that shares no code with any backend. It reads a program through the front functions and evaluates rule bodies and built-ins itself, with a naive nested loop.

```lisp
(check-model program)            ; T, or signals MODEL-CHECK-FAILURE
(check-model program :model (cons '(path 4 1) (program-facts program)))
;; => MODEL-CHECK-FAILURE: ((:UNSUPPORTED :FACT (PATH 4 1) …))
```

- closed: no `:normal` rule instance has a true body and a head outside the model, stratum by stratum (order from `stratify`); negation reads lower strata;
- supported: every fact has a valid `explain` proof (right rule instance, premises in the model, negations false, built-ins true, bindings in rule order, finite, no fact below itself);
- why-not: for a sample of absent facts, one reason per matching rule, each naming the first literal whose body prefix has no solution;
- `check-proof`, `check-why-not`: one proof or trace against a model;
- `check-delta delta before after`, `check-tick before-model after-base rules`, `check-weak program rules instances`;
- `(checked program form)`: run a write and check its delta, the new model and, after `tick`, the new base facts.

Problems come back as `model-check-problems`, a list of `(KIND . PLIST)`. Not covered yet: the ASP stable-model check and the `logic-protocol/sat` grounding check (logic-protocol#13 follow-up).

## License

MIT — see [LICENSE](LICENSE).

## Changes

- 0.6.0: real numbers (logic-protocol#18). Constants include rationals; the order is rationals (by value) < strings < symbols. `<`, `<=`, `>`, `>=` compare any two rationals. New `exact-form`: floats in facts, rules, patterns, `:assume` and `explain` are read as `(rational x)` (CLHS 12.1.4.1, the value CL itself compares with), so query answers hold the rational and `(float r 1d0)` gives back the double. NaN and infinities signal `logic-syntax-error`. A float in a weak-constraint term now reads as a rational instead of failing. Conformance: `real-test` (comparisons, threshold table at the float edges, mixed order, explain and update); `check-model` compares rationals.
- 0.5.0: `check-model` in `logic-protocol/conformance` (logic-protocol#13): an independent model, proof and why-not checker, plus `check-proof`, `check-why-not`, `check-delta`, `check-tick`, `check-weak`, `checked` and the condition `model-check-failure`. Every conformance test that builds a program ends with `check-model`; the incremental, delta and time-step suites check each write with `checked`. Planted wrong models (extra fact, missing fact, cyclic proof, false reason, wrong delta) are refused.
- 0.4.1: conformance test `concurrent-assume-negation`: 8 threads of `:assume` reads through `not` (logic-backend-datalog#11).
- 0.4.0: `add-rules` stratifies the batch once (was once per rule, quadratic); `%strata` linear. Errors name reserved relation names (`next`, `choice`, `weak`, …), new `+reserved-relation-names+`. `explain :depth`, `truncate-proof`, `proof-rules`, `proof-truncated-p`; proof summaries walk shared subproofs once. Per-rule checks of a batch now all run before its stratification check.
- 0.3.0: `:assume` no longer writes the program. New GF `backend-assume` (default method rebuilds a fresh state); the thread contract is in the header of `src/program.lisp`. Conformance: `concurrency-test` (8 threads x 200 calls on one program). Tests depend on `bordeaux-threads`.
