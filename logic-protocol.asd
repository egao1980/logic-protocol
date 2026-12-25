(defsystem "logic-protocol"
  :version "0.9.0"
  :description "CLOS logic protocol for cl-stack: facts, rules, queries, incremental update, proofs (Track L)"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ((:version "atomic-protocol" "0.2.0"))
  :serial t
  :pathname "src"
  :components ((:file "package")
               (:file "terms")
               (:file "rules")
               (:file "conditions")
               (:file "model")
               (:file "budget")
               (:file "backend")
               (:file "program")
               (:file "weak"))
  :in-order-to ((test-op (test-op "logic-protocol/tests"))))

(defsystem "logic-protocol/tests"
  :description "Protocol tests: terms, rule syntax, safety, stratification, restarts, budgets, normalization, weak constraints (mock backend); then the tests of logic-protocol/optimize"
  :depends-on ("logic-protocol" (:version "rove" "0.15.1") (:version "rove-fixtures" "0.1.2") "bordeaux-threads"
               "logic-protocol/optimize/tests")
  :pathname "tests"
  :serial t
  :components ((:file "package")
               (:file "support")
               (:file "term-test")
               (:file "rule-test")
               (:file "safety-test")
               (:file "stratify-test")
               (:file "backend-test")
               (:file "budget-test")
               (:file "model-test")
               (:file "weak-test")
               (:file "concurrency-test")
               (:file "real-test")
               (:file "aggregate-test")
               (:file "copy-test"))
  ;; ROVE:RUN returns NIL on failure and does not signal. Both suites always
  ;; run; the test-op fails when either one failed.
  :perform (test-op (o c)
                    (let ((own (symbol-call :rove :run c))
                          (optimize (symbol-call :logic-protocol/optimize/tests
                                                 :run-optimize-tests)))
                      (unless (and own optimize)
                        (error "tests failed for ~A~:[ (its own suite)~;~]~:[ (logic-protocol/optimize)~;~]"
                               (component-name c) own optimize)))))

(defsystem "logic-protocol/optimize"
  :version "0.9.0"
  :description "Optimization problems from facts: a program's :variable, :row and :term facts as an optimize-protocol session, fact deltas into it, an infeasible core explained back to rules and facts"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("logic-protocol"
               (:version "optimize-protocol" "0.5.0"))
  :serial t
  :pathname "src/optimize"
  :components ((:file "package")
               (:file "conditions")
               (:file "facts")
               (:file "session")
               (:file "delta")
               (:file "values")
               (:file "core")))

(defsystem "logic-protocol/optimize/tests"
  :version "0.9.0"
  :description "The tests of logic-protocol/optimize, on logic-backend-datalog, optimize-backend-simplex and optimize-backend-cassowary"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("logic-protocol"
               "logic-protocol/optimize"
               (:version "logic-backend-datalog" "0.8.1")
               (:version "optimize-backend-simplex" "0.2.0")
               (:version "optimize-backend-cassowary" "0.1.0")
               "optimize-protocol/acceptance"
               (:version "rove" "0.15.1"))
  :serial t
  :pathname "tests/optimize"
  :components ((:file "package")
               (:file "support")
               (:file "facts")
               (:file "session")
               (:file "symbols")
               (:file "checks")
               (:file "objective")
               (:file "delta")
               (:file "synchronize")
               (:file "update")
               (:file "values")
               (:file "integer")
               (:file "core")
               (:file "text")
               (:file "acceptance")
               (:file "review"))
  :perform (test-op (o c)
                    (unless (symbol-call :logic-protocol/optimize/tests :run-optimize-tests)
                      (error "tests failed for ~A" (component-name c)))))

(defsystem "logic-protocol/conformance"
  :description "Backend conformance suite: runs against *LOGIC-BACKEND* (see conformance/package.lisp); CHECK-MODEL, an independent model and proof checker"
  :depends-on ("logic-protocol" (:version "rove" "0.15.1") "bordeaux-threads")
  :pathname "conformance"
  :serial t
  :components ((:file "package")
               (:file "support")
               (:file "check-model")
               (:file "check-model-test")
               (:file "eval-test")
               (:file "query-test")
               (:file "delta-test")
               (:file "incremental-test")
               (:file "explain-test")
               (:file "budget-test")
               (:file "time-step-test")
               (:file "ui-form-test")
               (:file "policy-test")
               (:file "determinism-test")
               (:file "weak-test")
               (:file "concurrency-test")
               (:file "real-test")
               (:file "aggregate-test")
               (:file "copy-test")))
