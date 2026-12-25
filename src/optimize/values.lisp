(in-package #:logic-protocol/optimize)

(defun fact-values (fs)
  "((n k value) ...) in the session's order; NIL before the first answer."
  (declare (ignore fs))
  (not-implemented 'fact-values))

(defun fact-value (fs n k)
  "The value of the variable N K and T, or NIL and NIL."
  (declare (ignore fs n k))
  (not-implemented 'fact-value))

(defun value-facts (fs)
  "((:value n k value) ...) sorted by FACT<."
  (declare (ignore fs))
  (not-implemented 'value-facts))
