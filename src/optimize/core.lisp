(in-package #:logic-protocol/optimize)

(defclass core-explanation ()
  ()
  (:documentation "An infeasible core, as facts, proofs, base facts, rules and text."))

(defun explain-core (fs &key (minimal t))
  "NIL when the required rows can hold, else a CORE-EXPLANATION."
  (declare (ignore fs minimal))
  (not-implemented 'explain-core))

(defun core-explanation-ids (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-ids))

(defun core-explanation-core (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-core))

(defun core-explanation-facts (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-facts))

(defun core-explanation-proofs (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-proofs))

(defun core-explanation-base-facts (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-base-facts))

(defun core-explanation-rules (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-rules))

(defun core-explanation-text (ce)
  (declare (ignore ce))
  (not-implemented 'core-explanation-text))
