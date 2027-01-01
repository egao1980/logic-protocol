(defsystem "logic-protocol"
  :version "0.11.0"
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
  :in-order-to ((test-op (test-op "logic-protocol/tests")
                         (test-op "logic-protocol/choices/tests"))))

;;; The protocol itself needs no solver; this system does.
(defsystem "logic-protocol/choices"
  :version "0.11.0"
  :description "Choice rules and integrity constraints over the model of a program, solved on sat-protocol: a solution, or the instances that cannot hold together. Loads no backend of either protocol"
  :author "Nikolai Matiushev"
  :license "MIT"
  :depends-on ("logic-protocol" (:version "sat-protocol" "0.9.0"))
  :serial t
  :pathname "src/choices"
  :components ((:file "package")
               (:file "ground")
               (:file "solve"))
  :in-order-to ((test-op (test-op "logic-protocol/choices/tests"))))

(defsystem "logic-protocol/choices/tests"
  :description "logic-protocol/choices on the Datalog and the CDCL backend, and against brute force"
  :depends-on ("logic-protocol/choices"
               (:version "logic-backend-datalog" "0.8.2")
               (:version "sat-backend-cdcl" "0.5.1")
               (:version "rove" "0.15.1"))
  :pathname "tests/choices"
  :serial t
  :components ((:file "package")
               (:file "choices-test"))
  :perform (test-op (o c)
                    (unless (symbol-call :rove :run c)
                      (error "tests failed for ~A" (component-name c)))))

(defsystem "logic-protocol/tests"
  :description "Protocol tests: terms, rule syntax, safety, stratification, restarts, budgets, normalization, weak constraints (mock backend)"
  :depends-on ("logic-protocol" (:version "rove" "0.15.1") (:version "rove-fixtures" "0.1.2") "bordeaux-threads")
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
  ;; ROVE:RUN returns NIL on failure and does not signal.
  :perform (test-op (o c)
                    (unless (symbol-call :rove :run c)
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
