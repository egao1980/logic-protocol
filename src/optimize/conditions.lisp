(in-package #:logic-protocol/optimize)

;;; Conditions (CLHS 9). One type; the reason is a keyword a handler can
;;; branch on. The six reasons of the checks (:MALFORMED-FACT,
;;; :CONFLICTING-VARIABLE, :CONFLICTING-ROW, :UNKNOWN-LEVEL, :UNKNOWN-ROW,
;;; :UNKNOWN-VARIABLE) are signalled with the restart CONTINUE: go on without
;;; the offending facts. :UNKNOWN-VARIABLE for a pair of the objective,
;;; :VARIABLE-IN-USE and :NOT-IN-MODEL have no CONTINUE.

(define-condition logic-optimize-error (logic-protocol:logic-error)
  ((reason :initarg :reason :reader logic-optimize-error-reason)
   (facts :initarg :facts :initform nil :reader logic-optimize-error-facts))
  (:report (lambda (c s)
             (format s "logic-protocol/optimize: ~(~S~)~{~%  ~S~}"
                     (logic-optimize-error-reason c)
                     (logic-optimize-error-facts c)))))

(defun not-implemented (name)
  "What every function of the contract stubs signals."
  (error "logic-protocol/optimize: ~A is not implemented" name))
