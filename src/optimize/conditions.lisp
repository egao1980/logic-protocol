(in-package #:logic-protocol/optimize)

;;; Conditions (CLHS 9). One type; the reason is a keyword a handler can
;;; branch on. The six reasons of the checks (:MALFORMED-FACT,
;;; :CONFLICTING-VARIABLE, :CONFLICTING-ROW, :UNKNOWN-LEVEL, :UNKNOWN-ROW,
;;; :UNKNOWN-VARIABLE) are signalled with the restart CONTINUE: go on without
;;; the offending facts. :UNKNOWN-VARIABLE for a pair of the objective,
;;; :VARIABLE-IN-USE (a variable of the objective, or of a constraint the
;;; caller added to the optimize session, that a delta would remove) and
;;; :NOT-IN-MODEL have no CONTINUE.

(defun write-constant (constant stream)
  "Symbols by name in lower case without a package, keywords with their colon,
numbers as rationals, strings in double quotes."
  (typecase constant
    (keyword (write-char #\: stream)
             (write-string (string-downcase (symbol-name constant)) stream))
    (symbol (write-string (string-downcase (symbol-name constant)) stream))
    (t (with-standard-io-syntax
           (let ((*print-readably* nil))
             (prin1 constant stream))))))

(defun write-fact (fact stream)
  "FACT as a list of constants: (:row fits window :<= 500)."
  (write-char #\( stream)
  (loop for (constant . more) on fact
        do (write-constant constant stream)
           (when more (write-char #\Space stream)))
  (write-char #\) stream))

(defun reason-sentence (reason)
  "What is wrong, in words, for a reason of LOGIC-OPTIMIZE-ERROR; NIL for another."
  (case reason
    (:malformed-fact
     "not a fact of the vocabulary: the number of arguments, a kind, a relation, a number, a level or a weight is wrong")
    (:conflicting-variable "more than one :variable fact for a pair")
    (:conflicting-row "more than one :row fact for a pair")
    (:unknown-level "the level of a :row fact is neither :required nor in force")
    (:unknown-row "a :term fact names a row that has no :row fact")
    (:unknown-variable
     "a :term fact or the objective names a variable that has no :variable fact")
    (:variable-in-use
     "a variable that the objective or a constraint the caller added to the session mentions cannot go or change kind")
    (:not-in-model "a fact the session reflects is no longer in the program's model")))

(defun report-logic-optimize-error (condition stream)
  "The reason and what it means in words, then the offending facts, one a
line, printed as in the text of a core: nothing of the caller's printer
variables is read."
  (let ((reason (logic-optimize-error-reason condition)))
    (write-string "logic-protocol/optimize, " stream)
    (write-constant reason stream)
    (let ((sentence (reason-sentence reason)))
      (when sentence
        (write-string ": " stream)
        (write-string sentence stream)))
    (dolist (fact (logic-optimize-error-facts condition))
      (terpri stream)
      (write-string "  " stream)
      (if (listp fact)
          (write-fact fact stream)
          (write-constant fact stream)))))

(define-condition logic-optimize-error (logic-protocol:logic-error)
  ((reason :initarg :reason :reader logic-optimize-error-reason)
   (facts :initarg :facts :initform nil :reader logic-optimize-error-facts))
  (:report report-logic-optimize-error))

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
