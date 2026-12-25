(in-package #:logic-protocol/optimize)

(defun fact-values (fs)
  "((n k value) ...) in the session's order; NIL before the first answer."
  (check-type fs fact-session)
  (loop for (symbol . value) in (optimize-protocol:session-values (session-session fs))
        for pair = (gethash symbol (variable-keys fs))
        when pair collect (append pair (list value))))

(defun fact-value (fs n k)
  "The value of the variable N K and T, or NIL and NIL."
  (let ((symbol (variable-symbol fs n k)))
    (if symbol
        (optimize-protocol:session-value (session-session fs) symbol)
        (values nil nil))))

(defun value-facts (fs)
  "((:value n k value) ...) sorted by FACT<."
  (logic-protocol:sort-facts
   (loop for entry in (fact-values fs)
         collect (cons :value entry))))
