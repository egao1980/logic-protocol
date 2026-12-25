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

(defun refuse (program reason facts &key continue)
  "Signal a LOGIC-OPTIMIZE-ERROR of PROGRAM with REASON and FACTS (sorted by
FACT<). With CONTINUE true the restart CONTINUE is offered, associated with
the condition, and REFUSE returns NIL when it is taken; else it never returns."
  (declare (type keyword reason) (type list facts))
  (let ((condition (make-condition 'logic-optimize-error
                                   :program program
                                   :reason reason
                                   :facts (logic-protocol:sort-facts (copy-list facts)))))
    (if continue
        (restart-case (error condition)
          (continue ()
            :report "Go on without the offending facts."
            nil))
        (error condition))))
