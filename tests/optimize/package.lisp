;;; The tests of logic-protocol/optimize (brief: cl-stack
;;; docs/capabilities/optimize.md, "OP4 contract"). They use only what
;;; logic-protocol/optimize, logic-protocol (STACK-LOGIC), optimize-protocol
;;; (STACK-OPTIMIZE), optimize-protocol/acceptance and the three backends
;;; export.

(defpackage #:logic-protocol/optimize/tests
  (:use #:cl #:rove #:logic-protocol/optimize)
  (:export #:run-optimize-tests))
