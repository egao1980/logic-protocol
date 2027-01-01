(in-package #:logic-protocol/choices)

;;; From instances to sat-protocol and back. A possible atom is a variable; an
;;; atom that is known, a fact of the program or one of a fixed relation, is a
;;; constant. Each instance is one named formula, so that a core names rules and
;;; the facts they were read with, and not clauses.

(defclass choice-answer ()
  ((status :initarg :status :reader answer-status
           :documentation ":SOLUTION, :NONE (there is none) or :BUDGET (not decided
within the budget).")
   (facts :initarg :facts :initform '() :reader answer-facts
          :documentation "Of a :SOLUTION, the true atoms of the chosen relations,
sorted.")
   (core :initarg :core :initform '() :reader answer-core
         :documentation "Of :NONE, instances that cannot hold together, in the
order of the rules. Without a budget none of them can be left out. NIL when
UNSUPPORTED is the reason, and when the budget was too small to find them.")
   (unsupported :initarg :unsupported :initform '() :reader answer-unsupported
                :documentation "Of :NONE, the fixed atoms that no choice allows,
sorted.")
   (support :initarg :support :reader %answer-support))
  (:documentation "What SOLVE-CHOICES found."))

(defmethod print-object ((answer choice-answer) stream)
  (print-unreadable-object (answer stream :type t)
    (format stream "~s ~s" (answer-status answer)
            (or (answer-facts answer) (answer-core answer) (answer-unsupported answer)))))

(defun answer-support (answer fact)
  "What allows the chosen FACT: the choice, a rule, and the atoms of the program
read for it, in its body and in the condition of its element. NIL and NIL for an
atom no choice has."
  (destructuring-bind (&optional rule &rest atoms)
      (gethash fact (%answer-support answer))
    (values rule atoms)))

(defun bounds-formula (bounds formulas)
  "At least (CAR BOUNDS) and at most (CDR BOUNDS) of FORMULAS, variables and
constants, hold."
  (destructuring-bind (low . high) bounds
    (let* ((true (count (sat-protocol:sat-true) formulas :test #'equalp))
           (variables (remove-if-not #'sat-protocol:literal-p formulas))
           (most (+ true (length variables))))
      (sat-protocol:sat-and
       (cond ((or (null low) (<= low true)) (sat-protocol:sat-true))
             ((> low most) (sat-protocol:sat-false))
             (t (sat-protocol:sat-at-least-k variables (- low true))))
       (cond ((or (null high) (>= high most)) (sat-protocol:sat-true))
             ((< high true) (sat-protocol:sat-false))
             (t (sat-protocol:sat-at-most-k variables (- high true))))))))

(defun instance-formula (instance chosen truth)
  "INSTANCE as a formula; TRUTH gives that of an atom of the relations CHOSEN."
  (flet ((chosen-p (atom)
           (member (logic-protocol:atom-relation atom) chosen)))
    (if (eq :choice (logic-protocol:rule-kind (instance-rule instance)))
        (bounds-formula (logic-protocol:rule-choice-bounds (instance-rule instance))
                        (mapcar truth (instance-atoms instance)))
        (sat-protocol:sat-or*
         (loop for literal in (instance-body instance)
               for negated = (negated-atom literal)
               if (and negated (chosen-p negated))
                 collect (funcall truth negated)
               else if (and (logic-protocol:logic-atom-p literal) (chosen-p literal))
                 collect (sat-protocol:sat-not (funcall truth literal)))))))

(defun find-core (named backend budget)
  "The names of NAMED, (name . formula), that cannot hold together."
  (flet ((core (named minimal)
           (sat-protocol:unsat-core (sat-protocol:sat-true)
                                    :named named :minimal minimal
                                    :backend backend :budget budget)))
    (handler-case
        ;; the cheap core first: the search for a minimal one is over its elements
        (let ((some (core named nil)))
          (handler-case (core (remove-if-not (lambda (name) (member name some))
                                             named :key #'car)
                          t)
            (sat-protocol:sat-budget-exceeded () some)))
      (sat-protocol:sat-budget-exceeded () '()))))

(defun read-fixed (program fixed chosen)
  "FIXED, (relation fact...) lists, with its facts in exact form."
  (loop for (relation . facts) in fixed
        do (unless (member relation chosen)
             (refuse program nil "~s is fixed, and no choice has it" relation))
        collect (cons relation
                      (loop for fact in (logic-protocol:sort-facts
                                         (logic-protocol:exact-form facts))
                            unless (and (logic-protocol:ground-atom-p fact)
                                        (eq relation (logic-protocol:atom-relation fact)))
                              do (refuse program nil "~s is not a fact of ~s" fact relation)
                            collect fact))))

(defun solve-choices (program rules &key fixed backend budget logic-budget)
  "A CHOICE-ANSWER: atoms chosen by the choices of RULES, over the model of
PROGRAM, that break none of its constraints; or why there are none. RULES as for
CHECK-CHOICES, which is called first.

FIXED is a list of (RELATION FACT...) lists: of those relations exactly these atoms are
true, and the answer says whether the rest can be chosen. With all chosen
relations fixed this checks a given solution, and the core is one rule it breaks.

BACKEND is that of sat-protocol, else SAT-PROTOCOL:*SAT-BACKEND*. BUDGET bounds
the decisions of each search, LOGIC-BUDGET is that of each query. Reads PROGRAM and
does not write it. Everything is done in the order of the facts and the rules, so
the same program gives the same answer, as far as the backend is deterministic."
  (let* ((rules (check-choices program rules))
         (chosen (chosen-relations rules))
         (fixed (read-fixed program fixed chosen))
         (support (make-hash-table :test 'equal))
         (truths (make-hash-table :test 'equal))
         (names (make-hash-table))
         (choices (loop for rule in rules
                        when (eq :choice (logic-protocol:rule-kind rule))
                          append (ground-choice program rule logic-budget support)))
         (given (loop for relation in chosen
                      append (logic-protocol:program-facts program :relation relation)))
         (unsupported (loop for (nil . facts) in fixed
                            append (loop for fact in facts
                                         unless (or (gethash fact support)
                                                    (member fact given :test #'equal))
                                           collect fact))))
    (dolist (fact (append given (loop for (nil . facts) in fixed append facts)))
      (setf (gethash fact truths) (sat-protocol:sat-true)))
    (loop for instance in choices
          do (dolist (fact (instance-atoms instance))
               (unless (or (gethash fact truths)
                           (assoc (logic-protocol:atom-relation fact) fixed))
                 (let ((name (1+ (hash-table-count names))))
                   (setf (gethash name names) fact
                         (gethash fact truths) (sat-protocol:sat-var name))))))
    (flet ((answer (status &rest more)
             (apply #'make-instance 'choice-answer :status status :support support more))
           (truth (fact)
             (gethash fact truths (sat-protocol:sat-false))))
      (if unsupported
          (answer :none :unsupported (logic-protocol:sort-facts unsupported))
          (let* ((possible (loop for fact being the hash-keys of truths collect fact))
                 (constraints (loop for rule in rules
                                    when (eq :constraint (logic-protocol:rule-kind rule))
                                      append (ground-constraint program rule logic-budget
                                                                chosen possible)))
                 (named (loop for instance in (append choices constraints)
                              collect (cons instance
                                            (instance-formula instance chosen #'truth)))))
            (multiple-value-bind (model found)
                (handler-case
                    (sat-protocol:solve (sat-protocol:sat-and* (mapcar #'cdr named))
                                        :backend backend :budget budget)
                  (sat-protocol:sat-budget-exceeded () (values '() :budget)))
              (case found
                (:budget (answer :budget))
                ((nil) (answer :none :core (find-core named backend budget)))
                (t (answer :solution
                           :facts (logic-protocol:sort-facts
                                   (append given
                                           (loop for (nil . facts) in fixed append facts)
                                           (loop for (name . value) in model
                                                 when value
                                                   collect (gethash name names)))))))))))))
