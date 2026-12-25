(in-package #:logic-protocol/optimize)

(defparameter +vocabulary+ '(:variable :row :term)
  "The relations whose facts, in a program's model, are the problem.")

(defun problem-facts (program)
  "The vocabulary facts in PROGRAM's model, sorted by LOGIC-PROTOCOL:FACT<."
  (declare (ignore program))
  (not-implemented 'problem-facts))
