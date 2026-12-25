(in-package #:logic-protocol/optimize)

;;; The normal form of a checked fact set: what the optimize session must hold.
;;; Immutable once built. Its lists are in FACT< order of the facts.

(defstruct (variable-entry (:constructor make-variable-entry (pair kind fact position))
                           (:copier nil) (:predicate nil))
  "A variable of a form: its pair, kind, :VARIABLE fact and place in the order."
  (pair nil :type list :read-only t)
  (kind :real :type keyword :read-only t)
  (fact nil :type list :read-only t)
  (position 0 :type fixnum :read-only t))

(defstruct (row-entry (:constructor make-row-entry (pair fact terms signature))
                      (:copier nil) (:predicate nil))
  "A row of a form: its pair, :ROW fact, terms ((VARIABLE-PAIR . SUM) ...) in the
order of the variables with zero sums left out, and the signature that tells
whether the row changed."
  (pair nil :type list :read-only t)
  (fact nil :type list :read-only t)
  (terms nil :type list :read-only t)
  (signature nil :type list :read-only t))

(defstruct (form (:constructor make-form (variables rows variable-index row-index))
                 (:copier nil) (:predicate nil))
  "The variables and rows of a checked fact set, with EQUAL tables by pair."
  (variables '() :type list :read-only t)
  (rows '() :type list :read-only t)
  (variable-index (make-hash-table :test #'equal) :type hash-table :read-only t)
  (row-index (make-hash-table :test #'equal) :type hash-table :read-only t))

(defun derive (facts)
  "The form of FACTS, a checked set of vocabulary facts sorted by FACT<.
Terms add; a sum of 0 is no term."
  (let ((variable-index (make-hash-table :test #'equal))
        (row-index (make-hash-table :test #'equal))
        (sums (make-hash-table :test #'equal))
        (row-terms (make-hash-table :test #'equal))
        (variables '())
        (rows '())
        (position 0))
    (dolist (fact facts)
      (case (first fact)
        (:variable
         (let ((entry (make-variable-entry (fact-pair fact) (variable-fact-kind fact)
                                           fact position)))
           (incf position)
           (setf (gethash (variable-entry-pair entry) variable-index) entry)
           (push entry variables)))
        (:term
         (incf (gethash (cons (fact-pair fact) (term-variable fact)) sums 0)
               (sixth fact)))))
    (maphash (lambda (key sum)
               (unless (zerop sum)
                 (push (cons (cdr key) sum) (gethash (car key) row-terms))))
             sums)
    (flet ((place (term)
             (variable-entry-position (gethash (car term) variable-index))))
      (dolist (fact facts)
        (when (eq (first fact) :row)
          (let* ((pair (fact-pair fact))
                 (terms (sort (copy-list (gethash pair row-terms)) #'< :key #'place))
                 (signature
                   (list fact
                         (loop for (variable . sum) in terms
                               collect (list variable
                                             (variable-entry-kind
                                              (gethash variable variable-index))
                                             sum))))
                 (entry (make-row-entry pair fact terms signature)))
            (setf (gethash pair row-index) entry)
            (push entry rows)))))
    (make-form (nreverse variables) (nreverse rows) variable-index row-index)))

;;; The fact session.

(defclass fact-session ()
  ((program :initarg :program :reader session-program)
   (session :initform nil :accessor session-session)
   (facts :initform '() :accessor session-facts
          :documentation "The reflected set: checked, sorted by FACT<.")
   (form :initform (derive '()) :accessor session-form
         :documentation "(DERIVE facts).")
   (row-order :initform '() :accessor session-row-order
              :documentation "The pairs of the rows in the order the optimize session has them.")
   (levels :initarg :levels :reader session-levels
           :documentation "The levels in force.")
   (problem-options :initarg :problem-options :reader session-problem-options
                    :documentation "The :LEVELS and :VIOLATION given, for MAKE-PROBLEM.")
   (objective :initform nil :accessor session-objective
              :documentation "The objective with symbols for pairs.")
   (objective-pairs :initform '() :accessor session-objective-pairs
                    :documentation "The pairs the objective mentions.")
   (variable-symbols :initform (make-hash-table :test #'equal) :reader variable-symbols
                     :documentation "Pair to symbol. Never forgets.")
   (row-symbols :initform (make-hash-table :test #'equal) :reader row-symbols
                :documentation "Pair to id. Never forgets.")
   (variable-keys :initform (make-hash-table :test #'eq) :reader variable-keys
                  :documentation "Symbol to pair.")
   (row-keys :initform (make-hash-table :test #'eq) :reader row-keys
             :documentation "Id to pair."))
  (:documentation "A program's vocabulary facts as an optimize-protocol session."))

(defun fact-session-program (fs)
  "The logic program whose vocabulary facts FS reflects."
  (check-type fs fact-session)
  (session-program fs))

(defun fact-session-session (fs)
  "The optimize-protocol session."
  (check-type fs fact-session)
  (session-session fs))

(defun fact-session-problem (fs)
  "(OPTIMIZE-PROTOCOL:SESSION-PROBLEM (FACT-SESSION-SESSION FS))."
  (optimize-protocol:session-problem (fact-session-session fs)))

(defun fact-session-facts (fs)
  "The vocabulary facts the session reflects, sorted by FACT<."
  (check-type fs fact-session)
  (copy-list (session-facts fs)))

;;; Names: a pair keeps its symbol for the life of the fact session. Whether a
;;; pair is a variable or a row now is the form's to say, not the table's.

(defun pair-name (pair)
  "The two constants of PAIR printed with ~A and joined by a dot."
  (with-standard-io-syntax
      (let ((*print-readably* nil))
        (format nil "~A.~A" (first pair) (second pair)))))

(defun intern-pair (pair symbols keys)
  "The symbol of PAIR in the table SYMBOLS, made and recorded in KEYS when new."
  (or (gethash pair symbols)
      (let ((symbol (make-symbol (pair-name pair)))
            (pair (copy-list pair)))
        (setf (gethash pair symbols) symbol
              (gethash symbol keys) pair)
        symbol)))

(defun variable-id (fs pair)
  "The symbol FS gives the variable PAIR, whether the session has it or not."
  (intern-pair pair (variable-symbols fs) (variable-keys fs)))

(defun row-id (fs pair)
  "The id FS gives the row PAIR, whether the session has it or not."
  (intern-pair pair (row-symbols fs) (row-keys fs)))

(defun variable-symbol (fs n k)
  "The symbol of the variable named by the pair N K, or NIL."
  (check-type fs fact-session)
  (let ((pair (list n k)))
    (and (gethash pair (form-variable-index (session-form fs)))
         (values (gethash pair (variable-symbols fs))))))

(defun variable-key (fs symbol)
  "The pair (N K) of the variable SYMBOL, or NIL."
  (check-type fs fact-session)
  (let ((pair (gethash symbol (variable-keys fs))))
    (and pair
         (gethash pair (form-variable-index (session-form fs)))
         (copy-list pair))))

(defun row-symbol (fs f k)
  "The id of the row named by the pair F K, or NIL."
  (check-type fs fact-session)
  (let ((pair (list f k)))
    (and (gethash pair (form-row-index (session-form fs)))
         (values (gethash pair (row-symbols fs))))))

(defun row-key (fs id)
  "The pair (F K) of the row whose id is ID, or NIL."
  (check-type fs fact-session)
  (let ((pair (gethash id (row-keys fs))))
    (and pair
         (gethash pair (form-row-index (session-form fs)))
         (copy-list pair))))

;;; From a form to optimize-protocol's forms.

(defun variable-form (fs entry)
  "The variable of ENTRY as optimize-protocol reads it."
  (let ((symbol (variable-id fs (variable-entry-pair entry)))
        (kind (variable-entry-kind entry)))
    (if (eq kind :real)
        symbol
        (list symbol :kind kind))))

(defun row-form (fs entry)
  "The constraint of the row ENTRY as optimize-protocol reads it."
  (destructuring-bind (relation rhs &optional level (weight nil weight-p))
      (cdddr (row-entry-fact entry))
    (let ((terms (loop for (variable . sum) in (row-entry-terms entry)
                       collect (list '* sum (variable-id fs variable)))))
      `(:constraint ,(row-id fs (row-entry-pair entry))
                    (,(ecase relation (:<= '<=) (:>= '>=) (:= '=))
                     ,(if terms (cons '+ terms) 0)
                     ,rhs)
                    ,@(when (and level (not (eq level :required)))
                        (list :strength (if weight-p (list level weight) level)))))))

(defun target-problem (fs form)
  "The problem of FORM under the symbols, the objective and the options of FS."
  (apply #'optimize-protocol:make-problem
         :variables (loop for entry in (form-variables form)
                          collect (variable-form fs entry))
         :constraints (loop for entry in (form-rows form)
                            collect (row-form fs entry))
         :objective (session-objective fs)
         (session-problem-options fs)))

;;; The objective: an optimize-protocol objective with pairs for variables.

(defun operator-name-p (head)
  "True when HEAD is a symbol named + - * / or SQUARE, in any package."
  (and (symbolp head)
       (member (symbol-name head) '("+" "-" "*" "/" "SQUARE") :test #'string=)
       t))

(defun pair-form-p (form)
  "True when FORM is a two-element list whose head is not an operator name."
  (and (consp form)
       (consp (cdr form))
       (null (cddr form))
       (not (operator-name-p (first form)))))

(defun map-expression-pairs (function expression)
  "EXPRESSION with every pair replaced by what FUNCTION returns for it."
  (cond ((pair-form-p expression) (funcall function expression))
        ((and (consp expression) (listp (cdr expression)) (null (cdr (last expression))))
         (cons (first expression)
               (loop for argument in (rest expression)
                     collect (map-expression-pairs function argument))))
        (t expression)))

(defun map-objective-pairs (function objective)
  "OBJECTIVE with every pair replaced by what FUNCTION returns for it. The
walk is by position: (:LEX OBJECTIVE ...) and (SENSE EXPRESSION) are not pairs."
  (cond ((atom objective) objective)
        ((eq (first objective) :lex)
         (cons :lex (loop for stage in (rest objective)
                          collect (map-objective-pairs function stage))))
        (t (cons (first objective)
                 (loop for expression in (rest objective)
                       collect (map-expression-pairs function expression))))))

(defun translate-objective (fs form objective)
  "OBJECTIVE with the symbols of FS for its pairs, and the pairs, each once. A
pair that is no variable of FORM is a LOGIC-OPTIMIZE-ERROR with the reason
:UNKNOWN-VARIABLE and the pair as its one fact; it has no CONTINUE."
  (let ((pairs '()))
    (values (map-objective-pairs
             (lambda (pair)
               (unless (gethash pair (form-variable-index form))
                 (refuse (session-program fs) :unknown-variable (list pair)))
               (pushnew pair pairs :test #'equal)
               (variable-id fs pair))
             objective)
            (nreverse pairs))))

(defun make-fact-session (program &key backend objective levels violation)
  "A fact session of PROGRAM's vocabulary facts. Does not solve.

BACKEND is the optimize backend (NIL: OPTIMIZE-PROTOCOL:*OPTIMIZE-BACKEND*).
OBJECTIVE is NIL or an optimize-protocol objective in which a variable is
written as its pair (N K). LEVELS and VIOLATION go to MAKE-PROBLEM as they are.
Signals LOGIC-OPTIMIZE-ERROR (restart CONTINUE on the six checks of the facts:
go on without the offending facts); optimize-protocol's conditions pass through."
  (let* ((in-force (optimize-protocol:problem-levels
                    (optimize-protocol:make-problem :levels levels)))
         (fs (make-instance 'fact-session
                            :program program
                            :levels in-force
                            :problem-options (list :levels levels :violation violation)))
         (facts (checked-facts program (problem-facts program) in-force))
         (form (derive facts)))
    (multiple-value-bind (translated pairs) (translate-objective fs form objective)
      (setf (session-objective fs) translated
            (session-objective-pairs fs) pairs))
    (setf (session-session fs)
          (optimize-protocol:make-session (target-problem fs form) :backend backend))
    (setf (session-facts fs) facts
          (session-form fs) form
          (session-row-order fs) (mapcar #'row-entry-pair (form-rows form)))
    fs))

(defun name-facts (fs)
  "((:variable-name SYMBOL N K) ... (:row-name SYMBOL F K) ...): the session's
variables, then its rows, each group in the session's order. Ground atoms for
OPTIMIZE-PROTOCOL/ACCEPTANCE:JUDGE ... :FACTS. What the caller added to the
session directly has no pair and is left out."
  (let ((problem (fact-session-problem fs))
        (ids (make-hash-table :test #'eq)))
    ;; The ids the session's problem has, by its rows; the order is the one FS
    ;; put the rows in, which no reader of the problem gives for required and
    ;; soft rows together.
    (loop for (id) in (optimize-protocol:problem-rows problem)
          do (setf (gethash id ids) t))
    (loop for (id) in (optimize-protocol:problem-soft-rows problem)
          do (setf (gethash id ids) t))
    (append
     (loop for variable in (optimize-protocol:problem-variables problem)
           for symbol = (optimize-protocol:variable-name variable)
           for pair = (variable-key fs symbol)
           when pair collect (list* :variable-name symbol pair))
     (loop for pair in (session-row-order fs)
           for id = (row-id fs pair)
           when (gethash id ids) collect (list* :row-name id (copy-list pair))))))
