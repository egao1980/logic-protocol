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

;;; The text. Its own printer: nothing of the caller's printer variables is read.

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

(defun union-of-base-facts (proofs)
  "The base facts under PROOFS, each once, sorted by FACT<."
  (logic-protocol:sort-facts
   (remove-duplicates (loop for proof in proofs
                            append (copy-list (logic-protocol:proof-base-facts proof)))
                      :test #'equal)))

(defun core-text (count core proofs term-facts)
  "The head line for COUNT ids; then each fact of CORE and, under it, the base
facts under its own proof and the proofs of its row's :TERM facts, the fact
itself left out. PROOFS is ((fact . proof) ...); TERM-FACTS gives the :TERM
facts of a core fact."
  (with-output-to-string (stream)
    (if (= count 1)
        (write-string "infeasible: 1 row cannot hold" stream)
        (format stream "infeasible: ~D rows cannot hold together" count))
    (dolist (fact core)
      (terpri stream)
      (write-string "  " stream)
      (write-fact fact stream)
      (let ((under (loop for one in (cons fact (funcall term-facts fact))
                         collect (cdr (assoc one proofs :test #'equal)))))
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

(defun row-term-facts (fs fact)
  "The :TERM facts FS reflects for the row of the :ROW fact FACT, in FACT<
order; NIL for another fact."
  (when (eq (first fact) :row)
    (let ((pair (fact-pair fact)))
      (loop for other in (session-facts fs)
            when (and (eq (first other) :term) (equal (fact-pair other) pair))
              collect other))))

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
             (core (loop for id in ids
                         for fact = (core-fact fs form id)
                         when fact collect fact))
             (facts (logic-protocol:sort-facts
                     (remove-duplicates
                      (append core (loop for fact in core
                                         append (row-term-facts fs fact)))
                      :test #'equal)))
             (answers (loop for fact in facts
                            collect (cons fact (logic-protocol:explain program fact))))
             (missing (loop for (fact . answer) in answers
                            unless (typep answer 'logic-protocol:proof)
                              collect fact)))
        (when missing
          (refuse program :not-in-model missing))
        (let ((rules '()))
          (loop for (nil . proof) in answers
                do (dolist (rule (logic-protocol:proof-rules proof))
                     (pushnew rule rules :test #'eq)))
          (make-instance 'core-explanation
                         :ids ids
                         :core core
                         :facts facts
                         :proofs answers
                         :base-facts (union-of-base-facts (mapcar #'cdr answers))
                         :rules (nreverse rules)
                         :text (core-text (length ids) core answers
                                          (lambda (fact) (row-term-facts fs fact)))))))))
