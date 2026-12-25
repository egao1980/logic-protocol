(in-package #:logic-protocol/optimize)

(defun apply-delta (fs delta)
  "Change the session by the vocabulary facts of DELTA; the changes made."
  (declare (ignore fs delta))
  (not-implemented 'apply-delta))

(defun synchronize (fs)
  "Change the session to the program's model; the changes made."
  (declare (ignore fs))
  (not-implemented 'synchronize))

(defun update-facts (fs &key assert retract budget logic-budget)
  "Update the program, apply its delta, update the session: the delta of
values, the status, the changes."
  (declare (ignore fs assert retract budget logic-budget))
  (not-implemented 'update-facts))
