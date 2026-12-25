(in-package #:logic-protocol/optimize)

(defclass core-explanation ()
  ((ids :initarg :ids :reader core-explanation-ids
        :documentation "The core as optimize-protocol gave it.")
   (core :initarg :core :reader core-explanation-core
         :documentation "The same as vocabulary facts, in that order: the :ROW fact
of a row id, the :VARIABLE fact of a bound id (:LOWER SYMBOL) or (:UPPER SYMBOL).
An id the fact session did not make has no fact here.")
   (facts :initarg :facts :reader core-explanation-facts
          :documentation "The core facts and the :TERM facts of their rows, sorted by FACT<.")
   (proofs :initarg :proofs :reader core-explanation-proofs
           :documentation "((fact . proof) ...), one per fact of the facts, in that order.")
   (base-facts :initarg :base-facts :reader core-explanation-base-facts
               :documentation "The base facts under the proofs, each once, sorted by FACT<.")
   (rules :initarg :rules :reader core-explanation-rules
          :documentation "The rules the proofs apply, each once (EQ), in order of first use.")
   (text :initarg :text :reader core-explanation-text
         :documentation "The explanation as text, with no trailing newline."))
  (:documentation "An infeasible core, as facts, proofs, base facts, rules and text."))

;;; The text. Its own printer (WRITE-FACT, with the conditions): nothing of the
;;; caller's printer variables is read.

(defun union-of-base-facts (proofs)
  "The base facts under PROOFS, each once, sorted by FACT<."
  (let ((seen (make-hash-table :test #'equal))
        (facts '()))
    (dolist (proof proofs)
      (dolist (fact (logic-protocol:proof-base-facts proof))
        (unless (gethash fact seen)
          (setf (gethash fact seen) t)
          (push fact facts))))
    (logic-protocol:sort-facts facts)))

(defun core-text (count core proofs term-facts)
  "The head line for COUNT ids; then each fact of CORE and, under it, the base
facts under its own proof and the proofs of its row's :TERM facts, the fact
itself left out. PROOFS is an EQUAL table from fact to proof; TERM-FACTS gives
the :TERM facts of a core fact."
  (with-output-to-string (stream)
    (if (= count 1)
        (write-string "infeasible: 1 row cannot hold" stream)
        (format stream "infeasible: ~D rows cannot hold together" count))
    (dolist (fact core)
      (terpri stream)
      (write-string "  " stream)
      (write-fact fact stream)
      (let ((under (loop for one in (cons fact (funcall term-facts fact))
                         collect (gethash one proofs))))
        (dolist (base (remove fact (union-of-base-facts under) :test #'equal))
          (terpri stream)
          (write-string "    " stream)
          (write-fact base stream))))))

;;; From the ids of a core back to the facts the session reflects.

(defun core-fact (fs form id)
  "The fact of the core id ID: the :ROW fact of a row of FS, the :VARIABLE fact
for a bound id (:LOWER SYMBOL) or (:UPPER SYMBOL) of a variable of FS, else NIL."
  (if (consp id)
      (let* ((pair (and (member (first id) '(:lower :upper))
                        (consp (rest id))
                        (gethash (second id) (variable-keys fs))))
             (entry (and pair (gethash pair (form-variable-index form)))))
        (and entry (variable-entry-fact entry)))
      (let* ((pair (gethash id (row-keys fs)))
             (entry (and pair (gethash pair (form-row-index form)))))
        (and entry (row-entry-fact entry)))))

(defun term-facts-by-row (fs)
  "An EQUAL table from the pair of a row to the :TERM facts FS reflects for
it, in FACT< order."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (fact (session-facts fs))
      (when (eq (first fact) :term)
        (push fact (gethash (fact-pair fact) table))))
    (maphash (lambda (pair facts)
               (setf (gethash pair table) (nreverse facts)))
             table)
    table))

(defun row-term-facts (index fact)
  "The :TERM facts of the row of the :ROW fact FACT in INDEX, a table of
TERM-FACTS-BY-ROW; NIL for another fact."
  (when (eq (first fact) :row)
    (values (gethash (fact-pair fact) index))))

(defun explain-core (fs &key (minimal t))
  "NIL when the required rows can hold, else a CORE-EXPLANATION.

The core is (OPTIMIZE-PROTOCOL:SESSION-INFEASIBLE-CORE session :minimal MINIMAL).
Every core fact and every :TERM fact of a core row is explained with
LOGIC-PROTOCOL:EXPLAIN on the program, which must still hold the facts the
session reflects: facts that are no longer in the model are a
LOGIC-OPTIMIZE-ERROR with the reason :NOT-IN-MODEL (no CONTINUE). Solves
nothing beyond what the core asks of the backend and writes nothing."
  (check-type fs fact-session)
  (let ((ids (optimize-protocol:session-infeasible-core (session-session fs)
                                                        :minimal minimal)))
    (when ids
      (let* ((program (session-program fs))
             (form (session-form fs))
             (index (term-facts-by-row fs))
             (core (loop for id in ids
                         for fact = (core-fact fs form id)
                         when fact collect fact))
             (facts (let ((seen (make-hash-table :test #'equal))
                          (facts '()))
                      (dolist (fact core)
                        (dolist (one (cons fact (row-term-facts index fact)))
                          (unless (gethash one seen)
                            (setf (gethash one seen) t)
                            (push one facts))))
                      (logic-protocol:sort-facts facts)))
             (answers (loop for fact in facts
                            collect (cons fact (logic-protocol:explain program fact))))
             (missing (loop for (fact . answer) in answers
                            unless (typep answer 'logic-protocol:proof)
                              collect fact)))
        (when missing
          (refuse program :not-in-model missing))
        (let ((proofs (make-hash-table :test #'equal))
              (used (make-hash-table :test #'eq))
              (rules '()))
          (loop for (fact . proof) in answers
                do (setf (gethash fact proofs) proof)
                   (dolist (rule (logic-protocol:proof-rules proof))
                     (unless (gethash rule used)
                       (setf (gethash rule used) t)
                       (push rule rules))))
          (make-instance 'core-explanation
                         :ids ids
                         :core core
                         :facts facts
                         :proofs answers
                         :base-facts (union-of-base-facts (mapcar #'cdr answers))
                         :rules (nreverse rules)
                         :text (core-text (length ids) core proofs
                                          (lambda (fact) (row-term-facts index fact)))))))))
