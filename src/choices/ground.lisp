(in-package #:logic-protocol/choices)

;;; Choices and constraints over the model of a program (since 0.11.0).
;;;
;;; The program is the definite part: facts and normal rules, evaluated by its
;;; own backend. On top of it come rules of two kinds, which the program does
;;; not hold:
;;;
;;;   (rule (choice LO HI ELEMENT...) :- LIT...)   at least LO and at most HI of
;;;                                                the atoms are chosen
;;;   (rule :- LIT...)                             the LITs do not hold together
;;;
;;; This is the part of answer-set programming with one layer of choices, the
;;; same answers as clingo's. A relation a choice has as an atom is CHOSEN. An
;;; atom of it is true when it was chosen, and never otherwise; facts of the
;;; program under a chosen relation are true as well. Limits, each a
;;; LOGIC-CHOICE-ERROR:
;;;
;;;   - no rule of the program derives a chosen relation;
;;;   - a choice, its conditions included, does not read a chosen relation or one
;;;     the program derives from it;
;;;   - a constraint reads a chosen relation as an atom or in (not ATOM), not in
;;;     an aggregate, and reads none the program derives from it.
;;;
;;; So every body is evaluated once, by the backend of the program, with the
;;; atoms that may be chosen assumed, and what is left is propositional.
;;; Recursion through a choice is for an ASP backend.

(define-condition logic-choice-error (logic-protocol:logic-error)
  ((rule :initarg :rule :initform nil :reader logic-choice-error-rule)
   (reason :initarg :reason :reader logic-choice-error-reason))
  (:report (lambda (condition stream)
             (let ((rule (logic-choice-error-rule condition)))
               (format stream "~@[~s: ~]~a"
                       (and rule (logic-protocol:rule-form rule))
                       (logic-choice-error-reason condition)))))
  (:documentation "A rule SOLVE-CHOICES cannot use, or a fixed relation that no
choice has."))

(defun refuse (program rule control &rest arguments)
  (error 'logic-choice-error :program program :rule rule
                             :reason (apply #'format nil control arguments)))

(defun negated-atom (literal)
  "ATOM when LITERAL is (not ATOM), else NIL."
  (and (consp literal)
       (symbolp (first literal))
       (string= "NOT" (first literal))
       (logic-protocol:logic-atom-p (second literal))
       (second literal)))

(defun literal-relations (literal)
  "The relations LITERAL reads."
  (if (logic-protocol:aggregate-literal-p literal)
      (loop for inner in (logic-protocol:aggregate-body literal)
            append (literal-relations inner))
      (let ((atom (if (logic-protocol:logic-atom-p literal)
                      literal
                      (negated-atom literal))))
        (and atom (list (logic-protocol:atom-relation atom))))))

(defun chosen-relations (rules)
  (remove-duplicates (loop for rule in rules
                           when (eq :choice (logic-protocol:rule-kind rule))
                             append (mapcar #'logic-protocol:atom-relation
                                            (logic-protocol:rule-head-atoms rule)))))

(defun relations-from (relations rules)
  "The relations RULES derive from RELATIONS, those themselves left out."
  (let ((found '()))
    (loop
      (let ((more '()))
        (dolist (rule rules)
          (let ((head (logic-protocol:atom-relation (logic-protocol:rule-head rule))))
            (when (and (not (member head found))
                       (loop for literal in (logic-protocol:rule-body rule)
                             thereis (intersection (literal-relations literal)
                                                   (append found relations))))
              (pushnew head more))))
        (if more
            (setf found (append more found))
            (return found))))))

(defun check-body (program rule literals chosen after)
  "Refuse RULE when one of LITERALS reads what it may not."
  (let ((choice (eq :choice (logic-protocol:rule-kind rule))))
    (dolist (literal literals)
      (dolist (relation (literal-relations literal))
        (cond ((member relation after)
               (refuse program rule "it reads ~s, which the program derives from a choice"
                       relation))
              ((not (member relation chosen)))
              (choice
               (refuse program rule "a choice cannot read ~s, which is chosen" relation))
              ((logic-protocol:aggregate-literal-p literal)
               (refuse program rule "an aggregate cannot read ~s, which is chosen"
                       relation)))))))

(defun check-choices (program rules)
  "RULES, forms or rule objects of the kinds :CHOICE and :CONSTRAINT, as rule
objects that SOLVE-CHOICES takes with PROGRAM. Signals LOGIC-CHOICE-ERROR,
LOGIC-SYNTAX-ERROR or LOGIC-UNSAFE-RULE for the first that it cannot use. Reads the
rules of PROGRAM and none of its facts."
  (let* ((rules (loop for item in rules
                      collect (if (typep item 'logic-protocol:rule)
                                  item
                                  (logic-protocol:parse-rule item))))
         (chosen (chosen-relations rules))
         (after (relations-from chosen (logic-protocol:program-rules program))))
    (dolist (rule (logic-protocol:program-rules program))
      (let ((head (logic-protocol:atom-relation (logic-protocol:rule-head rule))))
        (when (member head chosen)
          (refuse program rule "it derives ~s, which is chosen" head))))
    (dolist (rule rules rules)
      (unless (member (logic-protocol:rule-kind rule) '(:choice :constraint))
        (refuse program rule "neither a choice nor a constraint"))
      (let ((unsafe (logic-protocol:rule-unsafe-variables rule)))
        (when unsafe
          (error 'logic-protocol:logic-unsafe-rule
                 :rule rule :form (logic-protocol:rule-form rule)
                 :variables unsafe :program program)))
      (check-body program rule
                  (append (logic-protocol:rule-body rule)
                          (loop for element in (logic-protocol:rule-choice-elements rule)
                                append (rest element)))
                  chosen after))))

;;; Instances

(defclass ground-instance ()
  ((rule :initarg :rule :reader instance-rule)
   (body :initarg :body :reader instance-body
         :documentation "The literals of the rule's body with the values of this
instance. Variables inside an aggregate stay.")
   (atoms :initarg :atoms :initform '() :reader instance-atoms
          :documentation "Of a choice: the atoms it chooses among, sorted."))
  (:documentation "A choice or a constraint for one binding of its body."))

(defmethod print-object ((instance ground-instance) stream)
  (print-unreadable-object (instance stream :type t)
    (format stream "~@[~a ~]~s" (logic-protocol:rule-name (instance-rule instance))
            (instance-body instance))))

(defun solutions (program literals budget &optional assume)
  "The bindings under which LITERALS hold, in the order of QUERY."
  (if literals
      (logic-protocol:query program (cons 'and literals) :budget budget :assume assume)
      (list '())))

(defun positive-atoms (literals)
  (remove-if-not #'logic-protocol:logic-atom-p literals))

(defun ground-choice (program rule budget support)
  "The instances of the choice RULE. SUPPORT, a table, gets for each atom that is
new what allows it: (RULE . the ground atoms read on the way)."
  (loop for binding in (solutions program (logic-protocol:rule-body rule) budget)
        for body = (logic-protocol:substitute-bindings (logic-protocol:rule-body rule) binding)
        for atoms = (make-hash-table :test 'equal)
        do (loop for element in (logic-protocol:rule-choice-elements rule)
                 for (atom . literals) = (logic-protocol:substitute-bindings element binding)
                 do (dolist (more (solutions program literals budget))
                      (let ((fact (logic-protocol:substitute-bindings atom more)))
                        (setf (gethash fact atoms) t)
                        (unless (gethash fact support)
                          (setf (gethash fact support)
                                (cons rule
                                      (remove-duplicates
                                       (append (positive-atoms body)
                                               (logic-protocol:substitute-bindings
                                                (positive-atoms literals) more))
                                       :test #'equal :from-end t)))))))
        collect (make-instance 'ground-instance
                               :rule rule :body body
                               :atoms (logic-protocol:sort-facts
                                       (loop for fact being the hash-keys of atoms
                                             collect fact)))))

(defun ground-constraint (program rule budget chosen possible)
  "The instances of the constraint RULE that the facts of PROGRAM and a choice
among POSSIBLE, atoms of the relations CHOSEN, could break. A (not ATOM) of a
chosen relation is not decided here."
  (let* ((body (logic-protocol:rule-body rule))
         (decided (remove-if (lambda (literal)
                               (let ((atom (negated-atom literal)))
                                 (and atom (member (logic-protocol:atom-relation atom) chosen))))
                             body)))
    (loop for binding in (solutions program decided budget possible)
          collect (make-instance 'ground-instance
                                 :rule rule
                                 :body (logic-protocol:substitute-bindings body binding)))))
