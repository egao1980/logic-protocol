# logic-protocol

CLOS logic protocol for cl-stack (nickname `stack-logic`), slice L0 of Track L:

- terms, atoms and facts as plain data (`(edge 1 2)`, logic variables `?x`), one defined order (`term<`, `fact<`) for every list returned;
- real numbers (0.6): rationals (`9/10`) are constants and compare with integers in `<`, `<=`, `>`, `>=`, `=`, `/=`. A float is read exactly, as `(rational x)`, by every front function (`exact-form`), so `0.5d0` and `1/2` are one constant and a comparison gives the same answer as the float comparison. NaN and infinities are refused (`logic-syntax-error`);
- rules `(rule HEAD :- BODY…)` with negation, built-ins (`=`, `/=`, `<`…, `glob`, `prefix`), Dedalus time-step heads `(next …)`, and the ASP shapes (`(rule :- …)`, `(choice LO HI …)`, weak constraints `(weak W TERM…)` or `(weak (W L) TERM…)`) parsed for later backends;
- stratified aggregates (0.7): `(aggregate :min|:max|:sum RESULT TERM LIT…)` and `(aggregate :count RESULT LIT…)` in rule bodies and patterns, for backends with `:aggregates` (see below);
- reserved relation names (`+reserved-relation-names+`): `next`, `choice`, `weak`, `aggregate`, `not`, `and`, `rule` and the built-ins (`=`, `/=`, `<`, `<=`, `>`, `>=`, `glob`, `prefix`), matched by symbol name in any package. `(next ?d ?e)` is not an atom; the error names the reserved word;
- weak constraints on any backend (0.2): `weak-instances` grounds weak rules against a program's model and returns the `(weight level . terms)` instances with their ground bodies, ready to compile to a SAT objective; `weak-cost` sums them per level (`:weak-constraints` in `backend-features` means the backend runs them itself);
- range-restriction and stratification checks (`rule-unsafe-variables`, `stratify`); `add-rules` stratifies once per call (0.4), linear in the rules;
- programs: `make-program`, `add-rule(s)`, `assert-fact`, `retract-fact`, an incremental `update` returning a `delta` (added / removed facts of the model), `query` / `holds-p` with `:assume`, `explain` (proof tree or why-not trace; `:depth N` cuts deep proofs, `proof-rules` and `proof-base-facts` summarize any proof), `tick`;
- threads (0.3): reads (`query`, `holds-p`, `explain`, `weak-instances`, `program-facts`), with or without `:assume`, never write the program, so many threads can read one program at once; writes (`add-rules`, `update`, `tick`) need it to themselves. `:assume` reads a state from `backend-assume` (default: a fresh state; backends override it with an overlay);
- many fact sets, one rule set (0.8): `copy-program` gives a new program with another's rules, base facts and model, plus `:facts`, without re-checking the rules; writes to either stay there, and copying is a read (many threads may copy one program). `backend-copy-state` (default: rebuild through the backend GFs) lets a backend share its compiled rules. For one read with nothing kept, `query … :assume` is cheaper still;
- budgets on every operation, and CLHS 9 conditions with restarts: `logic-unsafe-rule`, `logic-unstratifiable` (`drop-rule`, `use-backend`), `logic-unsupported-rule`, `logic-budget-exceeded` (`continue`, `use-value`), `logic-no-backend`.

No backend inside. The default is [logic-backend-datalog](https://github.com/egao1980/logic-backend-datalog).

## Systems

| System | What |
|--------|------|
| `logic-protocol` | the protocol |
| `logic-protocol/choices` | choice rules and integrity constraints over a program's model, solved on sat-protocol (0.11; see below) |
| `logic-protocol/tests` | protocol tests on a mock backend (checks, restarts, migration, normalization, budgets) |
| `logic-protocol/conformance` | the backend conformance suite: runs against `*logic-backend*`, skips what a backend's `backend-features` lack. Every backend (Datalog now, ASP in L5, Prolog in L6) runs it from its own test-op. Every test that builds a program ends with `check-model` |

Design: [cl-stack/docs/capabilities/logic.md](https://github.com/egao1980/cl-stack/blob/main/docs/capabilities/logic.md).

## Aggregates (0.7)

```lisp
;; The first free day after a weekend holiday:
(rule (substitute ?h ?t) :- (arrive ?h)
      (aggregate :min ?t ?d (free ?d) (> ?d ?h)))

;; Competing holidays, first in first out: the next one takes the first
;; free day after itself and after the previous one's substitute.
(rule (prev ?h ?p) :- (arrive ?h) (aggregate :max ?p ?x (arrive ?x) (< ?x ?h)))
(rule (substitute ?h ?t) :- (arrive ?h) (aggregate :count 0 (arrive ?x) (< ?x ?h))
      (aggregate :min ?t ?d (free ?d) (> ?d ?h)))
(rule (substitute ?h ?t) :- (prev ?h ?p) (substitute ?p ?q)
      (aggregate :min ?t ?d (free ?d) (> ?d ?h) (> ?d ?q)))
```

- **Group by**: the aggregate's variables that also occur elsewhere in the rule (`?h`, `?q`). They must be bound by the rest of the body. The others (`?d`, `?x`) are local: they are not rule variables (`rule-variables`), so they are not in proof bindings or query answers. Locals must be bound inside the aggregate.
- **Solutions** are the distinct bindings of the locals. `:count` counts them, `:sum` adds the rational `TERM`s (others skipped), `:min` / `:max` take the least / greatest by `term<`.
- **Empty groups**: `:min` and `:max` do not hold (nothing is derived); `:count` and `:sum` give 0. So `(aggregate :count 0 …)` reads "there is none".
- **Result**: an unbound variable is bound; a bound variable or a constant is compared.
- **Stratification**: every relation read inside an aggregate is in a strictly lower stratum, as for `not`. Aggregating through recursion signals `logic-aggregate-cycle` (a `logic-unstratifiable`, same restarts) naming the cycle. Recursion through the rule's ordinary atoms is fine (the second `substitute` rule).
- **Proofs**: `proof-aggregates` holds one `aggregate-step` per aggregate: the instantiated literal, value, number of solutions and at most `+aggregate-witness-limit+` (8) witnesses, each the facts of one solution (for `:min` / `:max` the solutions at the value). Witnesses are not premises, so a "first free day" step is one node.
- A backend without `:aggregates` gets `logic-unsupported-rule` (feature `:aggregates`) for such rules and patterns. No successor built-in: with `min` and `max` the calendar rules need no counters or day chains.

## Choices and constraints (`logic-protocol/choices`, 0.11)

The program says what holds; a choice says what may be picked, a constraint what may not hold together. `solve-choices` finds a pick, or the rules and facts that leave none.

```lisp
(asdf:load-systems "logic-protocol/choices" "logic-backend-datalog" "sat-backend-cdcl")

(defvar *p* (logic-protocol:make-program
             :facts '((:task "lint") (:task "test") (:slot 1) (:slot 2) (:before "test" "lint"))))
(defvar *rules*
  (list (logic-protocol:parse-rule
         '(rule (choice 1 1 (each (:at ?t ?s) (:slot ?s))) :- (:task ?t)) :name "one-slot")
        (logic-protocol:parse-rule
         '(rule :- (:before ?a ?b) (:at ?a ?s) (:at ?b ?r) (>= ?s ?r)) :name "in-order")))

(let ((a (logic-protocol/choices:solve-choices *p* *rules*)))
  (logic-protocol/choices:answer-status a)     ; => :SOLUTION
  (logic-protocol/choices:answer-facts a))     ; => ((:AT "lint" 2) (:AT "test" 1))

;; the same rules check a given pick
(let ((a (logic-protocol/choices:solve-choices
          *p* *rules* :fixed '((:at (:at "lint" 1) (:at "test" 2))))))
  (logic-protocol/choices:answer-status a)     ; => :NONE
  (mapcar #'logic-protocol/choices:instance-body (logic-protocol/choices:answer-core a)))
;; => (((:BEFORE "test" "lint") (:AT "test" 2) (:AT "lint" 1) (>= 2 1)))
```

- **`(each ATOM LIT...)`** in a choice: the atom for every binding of its own variables under which the literals hold, clingo's `atom : lit, ...`. `rule-choice-elements` reads the elements.
- **The answer**: `answer-status` is `:solution`, `:none` or `:budget`; `answer-facts`, sorted; `answer-support`, the choice and the facts that allow an atom; `answer-core`, `ground-instance`s (`instance-rule`, `instance-body`, `instance-atoms`) that cannot hold together, none of them superfluous when no budget was given; `answer-unsupported`, fixed atoms that no choice allows.
- **The subset**: one layer of choices on a definite program, so the answers are those of ASP. A choice does not read what is chosen, and no constraint reads what the program derives from it: `logic-choice-error`. `check-choices` checks rules without solving. Recursion through a choice is for an ASP backend.
- Runs on `*logic-backend*` (the program's) and `sat-protocol:*sat-backend*` or `:backend`; loads neither. The program is only read. The same program and rules give the same answer on a deterministic backend.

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

- 0.11.0: the system `logic-protocol/choices` (`solve-choices`, `check-choices`) and, in the grammar of choices, the element `(each ATOM LIT...)` with `rule-choice-elements` (#42). A choice element's conditions count in the safety and stratification checks. Everything else is unchanged; `logic-protocol` still depends on no solver.
- 0.10.0: `logic-protocol/optimize` moved to optimize-protocol 0.10.0 as `optimize-protocol/logic` (package `optimize-protocol/logic`, nickname `stack-optimize-logic`): this protocol depends on no optimize system. Nothing else changed.
- 0.9.0: new system `logic-protocol/optimize` (cl-stack#1135): `make-fact-session`, `apply-delta`, `synchronize`, `update-facts`, `fact-values`, `value-facts`, `name-facts`, `explain-core`, the condition `logic-optimize-error`. `logic-protocol` itself is unchanged apart from its version.
- 0.8.1 uses `atomic-protocol` 0.2.0 to publish both sorted delta lists to concurrent readers on all supported Lisps (#24).
- 0.8.0: `copy-program` and `backend-copy-state` (one rule set evaluated against many fact sets, logic-backend-datalog#20); conformance `copy-test` (independent copies, copies with facts against `:assume` and a rebuilt program, 8 threads copying one program). The delta of `update`, `add-rules` and `tick` is sorted on its first read, not before it is returned (logic-protocol#21): most callers never read it. `delta-added` / `delta-removed` are now generic functions; `delta-empty-p` never sorts. Faster input checks: a relation is checked once per `update` / `:assume` call, `exact-form` walks list spines in a loop and copies nothing when there is no float, and answer sorting computes each answer's values once.
- 0.7.0: stratified aggregates (logic-protocol#7). New literal `(aggregate OP RESULT [TERM] LIT…)`, `aggregate` reserved; `aggregate-literal-p` and its readers, `aggregate-group-variables`, `aggregate-local-variables`, `rule-variables`; safety, stratification (`logic-aggregate-cycle`) and the `:aggregates` feature; `proof-aggregates`, `aggregate-step`. Query answers and proof bindings leave aggregate locals out. `check-model` evaluates aggregates and checks aggregate steps; conformance `aggregate-test` (calendar-shaped first-free-day and first-in-first-out substitutes over a 427-day window across a year end, group by, empty groups, bounded witnesses, updates, `:assume`, why-not, the recursion error).
- 0.6.0: real numbers (logic-protocol#18). Constants include rationals; the order is rationals (by value) < strings < symbols. `<`, `<=`, `>`, `>=` compare any two rationals. New `exact-form`: floats in facts, rules, patterns, `:assume` and `explain` are read as `(rational x)` (CLHS 12.1.4.1, the value CL itself compares with), so query answers hold the rational and `(float r 1d0)` gives back the double. NaN and infinities signal `logic-syntax-error`. A float in a weak-constraint term now reads as a rational instead of failing. Conformance: `real-test` (comparisons, threshold table at the float edges, mixed order, explain and update); `check-model` compares rationals.
- 0.5.0: `check-model` in `logic-protocol/conformance` (logic-protocol#13): an independent model, proof and why-not checker, plus `check-proof`, `check-why-not`, `check-delta`, `check-tick`, `check-weak`, `checked` and the condition `model-check-failure`. Every conformance test that builds a program ends with `check-model`; the incremental, delta and time-step suites check each write with `checked`. Planted wrong models (extra fact, missing fact, cyclic proof, false reason, wrong delta) are refused.
- 0.4.1: conformance test `concurrent-assume-negation`: 8 threads of `:assume` reads through `not` (logic-backend-datalog#11).
- 0.4.0: `add-rules` stratifies the batch once (was once per rule, quadratic); `%strata` linear. Errors name reserved relation names (`next`, `choice`, `weak`, …), new `+reserved-relation-names+`. `explain :depth`, `truncate-proof`, `proof-rules`, `proof-truncated-p`; proof summaries walk shared subproofs once. Per-rule checks of a batch now all run before its stratification check.
- 0.3.0: `:assume` no longer writes the program. New GF `backend-assume` (default method rebuilds a fresh state); the thread contract is in the header of `src/program.lisp`. Conformance: `concurrency-test` (8 threads x 200 calls on one program). Tests depend on `bordeaux-threads`.
