;;; logic-protocol/optimize: optimization problems from facts (brief:
;;; cl-stack docs/capabilities/optimize.md, "OP4 contract").
;;;
;;; The package uses neither protocol's package: UPDATE, EXPLAIN and
;;; USE-BACKEND exist in both. Everything of logic-protocol and of
;;; optimize-protocol is written with its package prefix, and only what they
;;; export is used.

(defpackage #:logic-protocol/optimize
  (:use #:cl)
  (:nicknames #:stack-logic-optimize)
  (:export
   ;; the vocabulary (facts.lisp)
   #:+vocabulary+ #:problem-facts
   ;; fact sessions (session.lisp)
   #:fact-session #:make-fact-session
   #:fact-session-program #:fact-session-session #:fact-session-problem
   #:fact-session-facts
   ;; names: pairs in logic, symbols in optimize-protocol (session.lisp)
   #:variable-symbol #:variable-key #:row-symbol #:row-key #:name-facts
   ;; deltas (delta.lisp)
   #:apply-delta #:synchronize #:update-facts
   ;; values (values.lisp)
   #:fact-values #:fact-value #:value-facts
   ;; why not (core.lisp)
   #:explain-core #:core-explanation
   #:core-explanation-ids #:core-explanation-core #:core-explanation-facts
   #:core-explanation-proofs #:core-explanation-base-facts
   #:core-explanation-rules #:core-explanation-text
   ;; conditions (conditions.lisp); the restart CONTINUE is CL's
   #:logic-optimize-error #:logic-optimize-error-reason
   #:logic-optimize-error-facts))
