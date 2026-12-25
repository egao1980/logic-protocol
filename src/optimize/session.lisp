(in-package #:logic-protocol/optimize)

(defclass fact-session ()
  ()
  (:documentation "A program's vocabulary facts as an optimize-protocol session."))

(defun make-fact-session (program &key backend objective levels violation)
  "A fact session of PROGRAM's vocabulary facts. Does not solve."
  (declare (ignore program backend objective levels violation))
  (not-implemented 'make-fact-session))

(defun fact-session-program (fs)
  (declare (ignore fs))
  (not-implemented 'fact-session-program))

(defun fact-session-session (fs)
  "The optimize-protocol session."
  (declare (ignore fs))
  (not-implemented 'fact-session-session))

(defun fact-session-problem (fs)
  "(OPTIMIZE-PROTOCOL:SESSION-PROBLEM (FACT-SESSION-SESSION FS))."
  (declare (ignore fs))
  (not-implemented 'fact-session-problem))

(defun fact-session-facts (fs)
  "The vocabulary facts the session reflects, sorted by FACT<."
  (declare (ignore fs))
  (not-implemented 'fact-session-facts))

(defun variable-symbol (fs n k)
  "The symbol of the variable named by the pair N K, or NIL."
  (declare (ignore fs n k))
  (not-implemented 'variable-symbol))

(defun variable-key (fs symbol)
  "The pair (N K) of the variable SYMBOL, or NIL."
  (declare (ignore fs symbol))
  (not-implemented 'variable-key))

(defun row-symbol (fs f k)
  "The id of the row named by the pair F K, or NIL."
  (declare (ignore fs f k))
  (not-implemented 'row-symbol))

(defun row-key (fs id)
  "The pair (F K) of the row whose id is ID, or NIL."
  (declare (ignore fs id))
  (not-implemented 'row-key))

(defun name-facts (fs)
  "((:variable-name SYMBOL N K) ... (:row-name SYMBOL F K) ...)."
  (declare (ignore fs))
  (not-implemented 'name-facts))
