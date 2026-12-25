(in-package #:logic-protocol/optimize)

(defparameter +vocabulary+ '(:variable :row :term)
  "The relations whose facts, in a program's model, are the problem.")

(defun vocabulary-fact-p (fact)
  "True when FACT is a fact of one of the relations of +VOCABULARY+."
  (and (consp fact) (member (first fact) +vocabulary+) t))

(defun problem-facts (program)
  "The vocabulary facts in PROGRAM's model, sorted by LOGIC-PROTOCOL:FACT<."
  (logic-protocol:sort-facts
   (loop for relation in +vocabulary+
         append (copy-list (logic-protocol:program-facts program :relation relation)))))

;;; The parts of a fact. A name is a pair of constants, compared with EQUAL.

(defun fact-pair (fact)
  "The pair that names the variable or the row of FACT: (N K) or (F K)."
  (list (second fact) (third fact)))

(defun term-variable (fact)
  "The pair (N J) of the variable of a :TERM fact."
  (list (fourth fact) (fifth fact)))

(defun variable-fact-kind (fact)
  "The kind of a well-formed :VARIABLE fact; :REAL when none is written."
  (if (cdddr fact) (fourth fact) :real))

(defun row-fact-level (fact)
  "The level of a well-formed :ROW fact, or NIL: a required row."
  (let ((level (sixth fact)))
    (if (and (nthcdr 5 fact) (not (eq level :required))) level nil)))

;;; The checks. Pure: facts and the levels in force to the first reason that
;;; has offending facts, with all of them.

(defun well-formed-p (fact)
  "True when the vocabulary fact FACT has one of the six shapes."
  (let ((arguments (and (listp (rest fact)) (null (cdr (last fact))) (length (rest fact)))))
    (and arguments
         (case (first fact)
           (:variable
            (or (= arguments 2)
                (and (= arguments 3)
                     (member (fourth fact) '(:real :integer :boolean)) t)))
           (:row
            (and (<= 4 arguments 6)
                 (member (fourth fact) '(:<= :>= :=))
                 (rationalp (fifth fact))
                 (or (< arguments 5) (symbolp (sixth fact)))
                 (or (< arguments 6)
                     (and (rationalp (seventh fact)) (plusp (seventh fact))))))
           (:term
            (and (= arguments 5) (rationalp (sixth fact))))))))

(defun facts-by-pair (facts relation)
  "An EQUAL table from pair to the facts of RELATION in FACTS that name it."
  (let ((table (make-hash-table :test #'equal)))
    (dolist (fact facts table)
      (when (eq (first fact) relation)
        (push fact (gethash (fact-pair fact) table))))))

(defun first-offence (facts levels)
  "The first reason of the six that has offending facts in FACTS under the
LEVELS in force, and those facts in the order of FACTS; NIL when there is none."
  (flet ((offenders (reason test)
           (let ((found (remove-if-not test facts)))
             (when found
               (return-from first-offence (values reason found))))))
    (offenders :malformed-fact (lambda (fact) (not (well-formed-p fact))))
    (let ((variables (facts-by-pair facts :variable))
          (rows (facts-by-pair facts :row)))
      (offenders :conflicting-variable
                 (lambda (fact)
                   (and (eq (first fact) :variable)
                        (rest (gethash (fact-pair fact) variables)))))
      (offenders :conflicting-row
                 (lambda (fact)
                   (and (eq (first fact) :row)
                        (rest (gethash (fact-pair fact) rows)))))
      (offenders :unknown-level
                 (lambda (fact)
                   (and (eq (first fact) :row)
                        (row-fact-level fact)
                        (not (member (row-fact-level fact) levels)))))
      (offenders :unknown-row
                 (lambda (fact)
                   (and (eq (first fact) :term)
                        (null (gethash (fact-pair fact) rows)))))
      (offenders :unknown-variable
                 (lambda (fact)
                   (and (eq (first fact) :term)
                        (null (gethash (term-variable fact) variables)))))
      nil)))

(defun checked-facts (program facts levels)
  "FACTS when no check has an offender. Else a LOGIC-OPTIMIZE-ERROR with the
first reason and all its offenders; its restart CONTINUE drops them and checks
the rest again from the first reason. Returns the facts that remain."
  (loop
    (multiple-value-bind (reason offenders) (first-offence facts levels)
      (unless reason
        (return facts))
      (refuse program reason offenders :continue t)
      (setf facts (remove-if (lambda (fact) (member fact offenders :test #'equal))
                             facts)))))
