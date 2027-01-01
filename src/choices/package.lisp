(defpackage #:logic-protocol/choices
  (:use #:cl)
  (:nicknames #:stack-logic-choices)
  (:export
   #:check-choices
   #:solve-choices
   ;; the answer
   #:choice-answer
   #:answer-status
   #:answer-facts
   #:answer-support
   #:answer-core
   #:answer-unsupported
   ;; a ground instance of a choice or a constraint
   #:ground-instance
   #:instance-rule
   #:instance-body
   #:instance-atoms
   ;; conditions
   #:logic-choice-error
   #:logic-choice-error-rule
   #:logic-choice-error-reason)
  (:documentation "Choice rules and integrity constraints over the model of a
logic program, solved on sat-protocol."))
