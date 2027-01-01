(in-package #:logic-protocol)

;;; Rules (brief: "Rules", "Negation", "Time-step rules", locked).
;;;
;;; Surface forms, read by PARSE-RULE. RULE and :- are matched by
;;; SYMBOL-NAME, so data read into any package works (:- is the keyword
;;; named "-").
;;;
;;;   (rule HEAD)                        kind :NORMAL, empty body
;;;   (rule HEAD :- LIT...)              kind :NORMAL
;;;   (rule (next ATOM) :- LIT...)       kind :NEXT   (time-step, Dedalus)
;;;   (rule :- LIT...)                   kind :CONSTRAINT (ASP integrity
;;;                                      constraint; head NIL; at least one LIT)
;;;   (rule (choice LO HI ATOM...) :- LIT...)
;;;                                      kind :CHOICE (ASP choice rule; LO and
;;;                                      HI are integers or NIL; one ATOM or more)
;;;   (rule (weak COST TERM...) :- LIT...)
;;;                                      kind :WEAK (ASP weak constraint; head
;;;                                      NIL; at least one LIT). See below.
;;;
;;; HEAD is an atom (LOGIC-ATOM-P). A body LIT is an atom, a built-in
;;; (BUILTIN-LITERAL-P), or (not X) where X is an atom or a built-in. NEXT,
;;; CHOICE and WEAK appear only in heads (WEAK is a reserved name, so (weak …)
;;; is never an atom). Anything else signals LOGIC-SYNTAX-ERROR with FORM = the
;;; whole rule form and a REASON string.
;;;
;;; Reserved relation names (+RESERVED-RELATION-NAMES+, by SYMBOL-NAME in any
;;; package): NEXT, CHOICE, WEAK, NOT, AND, RULE and the built-ins =, /=, <,
;;; <=, >, >=, GLOB, PREFIX. (next ?d ?e) is not an atom, so a relation
;;; named NEXT (a day successor, say) must be renamed. When a rule, fact or
;;; pattern fails because of one, the REASON names it: "NEXT is a reserved
;;; name, for time-step heads: (rule (next ATOM) :- …); a relation needs
;;; another name".
;;;
;;; The datalog backend supports :NORMAL and :NEXT; :CONSTRAINT, :CHOICE and
;;; :WEAK are parsed so that an ASP backend (L5) fits, and ADD-RULE signals
;;; LOGIC-UNSUPPORTED-RULE on a backend that lacks them.
;;;
;;; Weak constraints (since 0.2.0). (rule (weak COST TERM...) :- LIT...) is
;;; clingo's  :~ LIT, ... . [W@L, TERM, ...]  : every instance of the body
;;; that holds costs W at priority level L, and an optimal answer minimizes
;;; the costs level by level, highest level first. The grammar:
;;;
;;;   weak-head = (weak COST TERM*)        ; WEAK by SYMBOL-NAME, any package
;;;   COST      = W | (W L)
;;;   W         = an integer | a variable  ; the weight
;;;   L         = an integer               ; the level; 0 when COST is just W
;;;   TERM      = a term (LOGIC-TERM-P)    ; constant or variable, zero or more
;;;
;;; So (weak 3 ?x) is [3@0, X], (weak (?c 2) ?x ?y) is [C@2, X, Y], (weak
;;; (-1 1)) is [-1@1]; (weak 3 ?x) and (weak (3 0) ?x) parse to the same
;;; weight, level and terms.
;;; Weights and levels may be negative. A variable weight takes its value
;;; from the body; a level is always written as an integer. Each of these
;;; signals LOGIC-SYNTAX-ERROR (FORM = the whole rule form):
;;;   - no COST: (weak);
;;;   - a W that is not an integer or a variable: a string, a symbol
;;;     constant, NIL, a float or ratio, a list;
;;;   - a (W L) that is not a proper two-element list, or whose L is not an
;;;     integer (a variable level included);
;;;   - a TERM that is not a term (a list, NIL, a float), or an improper
;;;     (weak …) list;
;;;   - an empty body: (rule (weak 1)), (rule (weak 1) :-);
;;;   - (weak …) anywhere but the head: in the body, inside NEXT or CHOICE.
;;;
;;; The parsed rule: RULE-KIND :WEAK, RULE-HEAD NIL, RULE-HEAD-ATOMS NIL,
;;; RULE-BODY the literals, RULE-WEIGHT W, RULE-LEVEL L (0 when not written),
;;; RULE-TERMS the TERMs as a list (NIL when there are none), RULE-CHOICE-
;;; BOUNDS NIL, RULE-FORM the form as given. RULE-PROPERTIES is
;;;   (:WEIGHT W :LEVEL L :TERMS TERMS . P)
;;; where P is the caller's PROPERTIES plist with every :WEIGHT, :LEVEL and
;;; :TERMS entry removed: the form is the source of truth, and parsing a weak
;;; rule's RULE-FORM again with its own RULE-PROPERTIES gives the same
;;; properties. Rules of the other kinds keep PROPERTIES exactly as given, and
;;; their RULE-WEIGHT, RULE-LEVEL and RULE-TERMS are NIL.
;;;
;;; Instances (as defined here, and as WEAK-INSTANCES computes them against a
;;; model): an answer A of the body gives the instance (W' L . TERMS'), W'
;;; and TERMS' being W and TERMS under A. Instances are a set, as in clingo:
;;; the same (W L . TERMS) from two answers, or from two weak rules, is one
;;; instance and costs W once. Add a term to tell such cases apart.
;;;
;;; Safety (range restriction, RULE-UNSAFE-VARIABLES): start with the
;;; variables of the positive body atoms; then, repeatedly, for (= A B) in the
;;; body where one side is a constant or bound, the other side becomes bound.
;;; Every variable of the head (all head atoms of a choice rule, the inner
;;; atom of NEXT, the weight and the terms of a weak head), of a negated
;;; literal, and of a built-in other than = must end up bound, and both sides
;;; of every = too. The unbound ones, in first-occurrence order over the whole
;;; rule form, are the unsafe variables. So a weak rule is safe exactly when
;;; every variable of its weight and terms occurs in a positive body atom (or
;;; is bound through =), like any head variable: (rule (weak ?w ?x) :- (p ?x))
;;; is unsafe with (?W), and (rule (weak ?w ?x) :- (cost ?x ?w)) is safe.
;;;
;;; Aggregates (since 0.7.0, feature :AGGREGATES). A body literal
;;;
;;;   (aggregate :min   RESULT TERM LIT...)   ; least TERM (TERM<)
;;;   (aggregate :max   RESULT TERM LIT...)   ; greatest TERM (TERM<)
;;;   (aggregate :sum   RESULT TERM LIT...)   ; sum of the rational TERMs
;;;   (aggregate :count RESULT LIT...)        ; number of solutions
;;;
;;; AGGREGATE and the operator are matched by SYMBOL-NAME (any package).
;;; RESULT and TERM are terms; each LIT is an atom, a built-in or (not …) of
;;; one (no nested aggregate); at least one LIT. RESULT, when a variable,
;;; must not occur in the LITs.
;;;
;;; - GROUP variables: those of TERM and the LITs (other than RESULT) that
;;;   also occur elsewhere in the rule (head, other literals, a weak head).
;;;   They must be bound by the rest of the body, as for (not …).
;;;   LOCAL variables: the other ones. They exist only inside the aggregate,
;;;   are not rule variables (RULE-VARIABLES leaves them out, so proof
;;;   bindings and query answers do too), and must be bound by the LITs
;;;   (range restriction inside, the group taken as bound). Two aggregates
;;;   that use the same variable share it, so it is a group variable of
;;;   both: give locals distinct names.
;;; - SOLUTIONS: the distinct bindings of the local variables under which
;;;   every LIT holds, the group bound. :COUNT counts them; :SUM adds TERM
;;;   over them, skipping a TERM that is not a rational; :MIN / :MAX take the
;;;   least / greatest TERM by TERM<.
;;; - EMPTY: with no solution, :MIN and :MAX do not hold (the rule derives
;;;   nothing for that group), :COUNT and :SUM give 0.
;;; - RESULT: a variable not bound yet is bound to the value; a bound
;;;   variable or a constant is compared with it (EQUAL), so
;;;   (aggregate :count 0 (p ?x)) holds when there is no p.
;;; - SAFETY: the aggregate binds RESULT once the group is bound (like =).
;;; - STRATIFICATION: every relation of a LIT (positive or negated) gets a
;;;   strict edge to the head, as (not …) does: it is complete in a lower
;;;   stratum. Aggregating through recursion signals LOGIC-AGGREGATE-CYCLE
;;;   (a LOGIC-UNSTRATIFIABLE, same restarts) naming the cycle.
;;;
;;; The "first free day after D" rule:
;;;
;;;   (rule (substitute ?h ?t) :- (arrive ?h)
;;;         (aggregate :min ?t ?d (free ?d) (> ?d ?h)))
;;;
;;; Group (?h), local (?d), result ?t.
;;;
;;; Stratification (STRATIFY): the dependency graph has an edge from each
;;; body relation to each head relation of the same rule, negative when the
;;; body literal is (not ATOM) or the relation is read inside an aggregate.
;;; Built-ins add no edges. Rules of kind :NEXT
;;; add no edges (time separates them: the body is read at t, the head is a
;;; fact at t+1). :CONSTRAINT and :WEAK rules have no head and add no edges
;;; (the relations of their body atoms are still nodes), so negation in a
;;; weak rule's body never makes a program unstratifiable. A negative edge
;;; inside a strongly connected component makes the program unstratifiable.
;;; Aggregate literals are evaluated by backends with :AGGREGATES only; on
;;; the others ADD-RULE signals LOGIC-UNSUPPORTED-RULE (feature
;;; :AGGREGATES), and so does a query pattern with one.

(defclass rule ()
  ((head :initarg :head :reader rule-head
         :documentation "An atom (:NORMAL), the inner atom (:NEXT), NIL
(:CONSTRAINT, :WEAK) or the list of atoms (:CHOICE).")
   (body :initarg :body :initform '() :reader rule-body
         :documentation "The literals as written (plain lists).")
   (kind :initarg :kind :initform :normal :reader rule-kind
         :documentation ":NORMAL, :NEXT, :CONSTRAINT, :CHOICE or :WEAK.")
   (choice-bounds :initarg :choice-bounds :initform nil :reader rule-choice-bounds
                  :documentation "(LO . HI) for :CHOICE, else NIL.")
   (choice-elements :initarg :choice-elements :initform '() :reader rule-choice-elements
                    :documentation "For :CHOICE, one (ATOM . LITS) for each element
in order: the atom may be chosen for every binding under which LITS, its own
condition, hold; no LITS for an element written as a bare atom (0.11.0).")
   (weight :initarg :weight :initform nil :reader rule-weight
           :documentation "For :WEAK, the weight W of (weak COST TERM...): an
integer or a variable. NIL for the other kinds.")
   (level :initarg :level :initform nil :reader rule-level
          :documentation "For :WEAK, the level L of (weak (W L) TERM...), an
integer; 0 when COST is just W. NIL for the other kinds.")
   (terms :initarg :terms :initform nil :reader rule-terms
          :documentation "For :WEAK, the TERMs of (weak COST TERM...) as a list,
possibly empty. NIL for the other kinds.")
   (name :initarg :name :initform nil :reader rule-name)
   (properties :initarg :properties :initform '() :reader rule-properties
               :documentation "A plist the caller owns (L1 keeps the effect,
feedback and source rule here). The protocol never reads it. For a :WEAK
rule it starts with :WEIGHT W :LEVEL L :TERMS TERMS, followed by the
caller's plist without those keys (see the file header).")
   (form :initarg :form :reader rule-form
         :documentation "The surface form PARSE-RULE read.")))

(defmethod print-object ((r rule) stream)
  (print-unreadable-object (r stream :type t)
    (format stream "~S" (rule-form r))))

(defun rule-head-atoms (rule)
  "The atoms RULE derives: one for :NORMAL and :NEXT, the choice atoms for
:CHOICE, none for :CONSTRAINT and :WEAK."
  (ecase (rule-kind rule)
    ((:normal :next) (list (rule-head rule)))
    (:choice (rule-head rule))
    ((:constraint :weak) '())))

(defun not-literal-p (x)
  "Is X a list headed by NOT (by symbol name)?"
  (and (consp x) (named-p (car x) "NOT")))

(defun %simple-literal-p (x)
  "Is X an atom, a built-in, or (not X) of one of those?"
  (and (consp x)
       (proper-list-p x)
       (or (logic-atom-p x)
           (builtin-literal-p x)
           (and (not-literal-p x)
                (= (length x) 2)
                (let ((inner (second x)))
                  (and (consp inner)
                       (proper-list-p inner)
                       (or (logic-atom-p inner) (builtin-literal-p inner))))))))

(defun body-literal-p (x)
  "Is X a body literal: an atom, a built-in, (not X) of one of those, or an
aggregate (AGGREGATE-LITERAL-P)?"
  (or (%simple-literal-p x) (aggregate-literal-p x)))

;;; Aggregates (file header).

(defparameter +aggregate-operators+ '("MIN" "MAX" "SUM" "COUNT"))

(defun %aggregate-form-p (x)
  "Is X a list headed by AGGREGATE (by symbol name), well formed or not?"
  (and (consp x) (named-p (car x) "AGGREGATE")))

(defun aggregate-operator (literal)
  "The operator of the aggregate LITERAL: :MIN, :MAX, :SUM or :COUNT."
  (let ((op (second literal)))
    (and (symbolp op) op
         (let ((name (find (symbol-name op) +aggregate-operators+ :test #'string=)))
           (and name (intern name :keyword))))))

(defun aggregate-result (literal)
  "The RESULT term of the aggregate LITERAL."
  (third literal))

(defun aggregate-term (literal)
  "The TERM the aggregate LITERAL folds; NIL for :COUNT."
  (if (eq (aggregate-operator literal) :count) nil (fourth literal)))

(defun aggregate-body (literal)
  "The LITs of the aggregate LITERAL."
  (if (eq (aggregate-operator literal) :count) (nthcdr 3 literal) (nthcdr 4 literal)))

(defun %aggregate-problem (x)
  "NIL when X, a list headed by AGGREGATE, is a well-formed aggregate
literal; else a reason string."
  (cond ((not (proper-list-p x))
         "(aggregate OP RESULT [TERM] LIT...) must be a proper list")
        ((null (aggregate-operator x))
         (format nil "~S is not an aggregate operator: :min, :max, :sum or :count"
                 (second x)))
        ((not (logic-term-p (third x)))
         (format nil "the aggregate result ~S is not a term" (third x)))
        ((and (not (eq (aggregate-operator x) :count))
              (not (logic-term-p (fourth x))))
         (format nil "the aggregated ~S is not a term" (fourth x)))
        ((null (aggregate-body x))
         "an aggregate needs at least one literal")
        (t
         (or (loop for lit in (aggregate-body x)
                   unless (%simple-literal-p lit)
                     return (if (%aggregate-form-p lit)
                                "aggregates do not nest"
                                (%with-hint
                                 (format nil "~S is not a literal (atom, built-in or (not …))" lit)
                                 (if (and (not-literal-p lit) (consp (cdr lit))) (second lit) lit))))
             (let ((r (aggregate-result x)))
               (and (logic-variable-p r)
                    (member r (atom-variables (aggregate-body x)))
                    (format nil "the result ~S must not occur inside the aggregate" r)))))))

(defun aggregate-literal-p (x)
  "Is X a well-formed aggregate literal (file header)?"
  (and (%aggregate-form-p x) (null (%aggregate-problem x))))

(defun %variables-outside (form literal)
  "The variables of FORM outside the subform LITERAL (EQ)."
  (let ((seen '()))
    (labels ((walk (x)
               (cond ((eq x literal))
                     ((logic-variable-p x) (pushnew x seen))
                     ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk form))
    seen))

(defun %aggregate-inner-variables (literal)
  "The variables of LITERAL's TERM and LITs, RESULT left out."
  (remove (aggregate-result literal)
          (atom-variables (cons (aggregate-term literal) (aggregate-body literal)))))

(defun aggregate-local-variables (literal context)
  "The local variables of the aggregate LITERAL (file header): those of its
TERM and LITs that do not occur in CONTEXT outside LITERAL. CONTEXT is the
RULE, the rule form, or the list of literals (a pattern) that holds LITERAL
itself (EQ). First-occurrence order."
  (let ((outside (%variables-outside (if (typep context 'rule) (rule-form context) context)
                                     literal)))
    (remove-if (lambda (v) (member v outside)) (%aggregate-inner-variables literal))))

(defun aggregate-group-variables (literal context)
  "The group variables of the aggregate LITERAL in CONTEXT (as for
AGGREGATE-LOCAL-VARIABLES): those of its TERM and LITs that also occur
outside it. First-occurrence order."
  (let ((outside (%variables-outside (if (typep context 'rule) (rule-form context) context)
                                     literal)))
    (remove-if-not (lambda (v) (member v outside)) (%aggregate-inner-variables literal))))

(defun rule-variables (rule-or-body)
  "The variables of a RULE (or of a list of body literals, a pattern) in
first-occurrence order over its form, without the local variables of its
aggregates. Proof bindings and query answers have one entry per rule
variable."
  (multiple-value-bind (form body)
      (if (typep rule-or-body 'rule)
          (values (rule-form rule-or-body) (rule-body rule-or-body))
          (values rule-or-body rule-or-body))
    (let ((locals '()))
      (dolist (lit body)
        (when (aggregate-literal-p lit)
          (setf locals (append (aggregate-local-variables lit form) locals))))
      (if locals
          (remove-if (lambda (v) (member v locals)) (atom-variables form))
          (atom-variables form)))))

;;; The elements of a choice (since 0.11.0). An element of (choice LO HI
;;; ELEMENT...) is an atom, or (each ATOM LIT...), clingo's  atom : lit, ...  :
;;; the atom for every binding of its own variables under which the LITs hold.
;;; "Exactly one slot for each task":
;;;
;;;   (rule (choice 1 1 (each (at ?task ?slot) (slot ?slot))) :- (task ?task))
;;;
;;; EACH is matched by SYMBOL-NAME (any package); a LIT is an atom, a built-in
;;; or (not ...) of one; at least one LIT. Variables of the body are bound
;;; before; the others are the element's own and must be bound by its LITs.
;;; RULE-HEAD and RULE-HEAD-ATOMS are the atoms, RULE-CHOICE-ELEMENTS the atoms
;;; with their conditions. A relation named EACH is still possible: its
;;; arguments are terms.
(defun %choice-element (x)
  "The element X of a choice as (ATOM . LITS), or NIL when it is none."
  (cond ((logic-atom-p x) (list x))
        ((and (consp x) (proper-list-p x) (named-p (car x) "EACH")
              (cddr x)
              (logic-atom-p (second x))
              (every #'%simple-literal-p (cddr x)))
         (copy-list (cdr x)))
        (t nil)))

(defun %parse-rule (form name properties program)
  (let ((given form))
    (setf form (exact-form form))
    (%parse-exact-rule form given name properties program)))

(defun %parse-exact-rule (form given name properties program)
  "%PARSE-RULE on FORM, read with EXACT-FORM; errors name GIVEN, the form
as the caller wrote it."
  (flet ((fail (reason)
           (error 'logic-syntax-error :form given :reason reason :program program)))
    (unless (and (consp form) (proper-list-p form) (named-p (car form) "RULE"))
      (fail "not a (rule …) form"))
    (let* ((parts (cdr form))
           (pos (position-if (lambda (x) (named-p x "-")) parts))
           head-form body elements)
      (when (null parts) (fail "a rule needs a head or :-"))
      (cond ((eql pos 0)
             (setf head-form nil body (cdr parts))
             (when (null body) (fail "a constraint needs at least one body literal")))
            ((eql pos 1)
             (setf head-form (car parts) body (cddr parts)))
            ((null pos)
             (unless (null (cdr parts)) (fail "body literals must follow :-"))
             (setf head-form (car parts) body '()))
            (t (fail "a rule has exactly one head before :-")))
      (dolist (lit body)
        (when (and (%aggregate-form-p lit) (%aggregate-problem lit))
          (fail (format nil "~S: ~A" lit (%aggregate-problem lit))))
        (when (and (not-literal-p lit) (consp (cdr lit)) (%aggregate-form-p (second lit)))
          (fail (format nil "~S: an aggregate cannot be negated; use (aggregate :count 0 …)" lit)))
        (unless (body-literal-p lit)
          (fail (%with-hint
                 (format nil "~S is not a body literal (atom, built-in or (not …))" lit)
                 (if (and (not-literal-p lit) (consp (cdr lit))) (second lit) lit)))))
      (multiple-value-bind (kind head bounds)
          (cond ((null pos) (if (logic-atom-p head-form)
                                (values :normal head-form nil)
                                (values nil nil nil)))
                ((null head-form) (values :constraint nil nil))
                ((logic-atom-p head-form) (values :normal head-form nil))
                (t (values nil nil nil)))
        (unless kind
          (cond ((and (consp head-form) (proper-list-p head-form)
                      (named-p (car head-form) "NEXT"))
                 (unless (and (= (length head-form) 2) (logic-atom-p (second head-form)))
                   (fail (%with-hint "(next ATOM) takes exactly one atom" head-form)))
                 (setf kind :next head (second head-form)))
                ((and (consp head-form) (proper-list-p head-form)
                      (named-p (car head-form) "CHOICE"))
                 (destructuring-bind (&optional lo hi &rest forms) (cdr head-form)
                   (unless (and (typep lo '(or null integer)) (typep hi '(or null integer)))
                     (fail (%with-hint "choice bounds must be integers or NIL" head-form)))
                   (setf elements (mapcar #'%choice-element forms))
                   (unless (and elements (notany #'null elements))
                     (fail (%with-hint "(choice LO HI ELEMENT...) needs at least one element, an atom or (each ATOM LIT...)" head-form)))
                   (setf kind :choice head (mapcar #'car elements) bounds (cons lo hi))))
                ((and (consp head-form) (named-p (car head-form) "WEAK"))
                 (return-from %parse-exact-rule
                   (%parse-weak-rule form given head-form body name properties program)))
                (t (fail (%with-hint (format nil "~S is not a rule head" head-form) head-form)))))
        (make-instance 'rule :head head :body body :kind kind :choice-bounds bounds
                             :choice-elements elements
                             :name name :properties properties :form form)))))

(defun %parse-weak-rule (form given head-form body name properties program)
  "The :WEAK rule of FORM, whose head HEAD-FORM is a list headed by WEAK and
whose BODY literals %PARSE-RULE has already checked: validate HEAD-FORM and
BODY by the weak-constraint grammar (file header), then make the RULE with
kind :WEAK, head NIL, the weight, level and terms, NAME, the properties the
header defines from PROPERTIES, and FORM. Every violation signals
LOGIC-SYNTAX-ERROR with FORM, a non-empty REASON string and PROGRAM."
  (flet ((fail (reason)
           (error 'logic-syntax-error :form given :reason reason :program program))
         (weight-p (x)
           (or (integerp x) (logic-variable-p x))))
    (unless (proper-list-p head-form)
      (fail "(weak COST TERM...) must be a proper list"))
    (when (null (cdr head-form))
      (fail "(weak COST TERM...) needs a COST: W or (W L)"))
    (let ((cost (second head-form))
          (terms (copy-list (cddr head-form))))
      (multiple-value-bind (weight level)
          (cond ((weight-p cost) (values cost 0))
                ((and (consp cost) (proper-list-p cost) (= (length cost) 2)
                      (weight-p (first cost)) (integerp (second cost)))
                 (values (first cost) (second cost)))
                (t (fail (format nil "~S is not a weak COST: W or (W L), W an integer ~
                                      or a variable, L an integer"
                                 cost))))
        (dolist (term terms)
          (unless (logic-term-p term)
            (fail (format nil "~S is not a term (a constant or a variable)" term))))
        (when (null body)
          (fail "a weak constraint needs at least one body literal"))
        (make-instance 'rule :kind :weak :head nil :body body
                             :weight weight :level level :terms terms
                             :name name :form form
                             :properties (list* :weight weight :level level :terms terms
                                                (%plist-without properties
                                                                '(:weight :level :terms))))))))

(defun %plist-without (plist keys)
  "A fresh copy of PLIST without any entry whose key is in KEYS (every
occurrence), the other entries in their order."
  (loop for (key value) on plist by #'cddr
        unless (member key keys)
          nconc (list key value)))

(defun parse-rule (form &key name properties)
  "Parse the surface FORM (see the file header) into a RULE with NAME and
PROPERTIES (for a :WEAK rule, RULE-PROPERTIES adds :WEIGHT, :LEVEL and
:TERMS in front). Signals LOGIC-SYNTAX-ERROR. Does not check safety."
  (%parse-rule form name properties nil))

(defmacro rule (&rest parts)
  "(rule HEAD :- LIT...) evaluates to the parsed RULE; the parts are not
evaluated."
  `(parse-rule '(rule ,@parts)))

(defun rule-unsafe-variables (rule-or-body)
  "The unsafe variables of a RULE (see the file header), or of a list of body
literals read as a headless query. NIL when safe."
  (multiple-value-bind (body form)
      (if (typep rule-or-body 'rule)
          (values (rule-body rule-or-body) (rule-form rule-or-body))
          (values rule-or-body rule-or-body))
    (let* ((bound (bound-variables body form))
           (elements (and (typep rule-or-body 'rule) (rule-choice-elements rule-or-body)))
           (unsafe (remove-if (lambda (v) (member v bound))
                              ;; what an element binds itself is looked at below
                              (rule-variables (if elements body rule-or-body)))))
      (dolist (element elements)
        (let ((inner (bound-variables (cdr element) (cdr element) bound)))
          (dolist (v (atom-variables element))
            (unless (member v inner) (pushnew v unsafe)))))
      ;; Inside each aggregate: the locals, the group taken as bound.
      (dolist (lit body)
        (when (aggregate-literal-p lit)
          (let ((inner (bound-variables (aggregate-body lit) (aggregate-body lit)
                                        (aggregate-group-variables lit form))))
            (dolist (v (%aggregate-inner-variables lit))
              (unless (member v inner) (pushnew v unsafe))))))
      (if unsafe
          (remove-if-not (lambda (v) (member v unsafe)) (atom-variables form))
          '()))))

(defun bound-variables (body &optional (form body) initial)
  "The variables BODY binds, starting from INITIAL: those of its positive
atoms, then, to a fixpoint, the other side of each un-negated (= A B) whose
one side is a constant or bound, and the RESULT of each aggregate whose
group variables (in FORM, the rule form or BODY) are all bound."
  (let ((bound (union (copy-list initial)
                      (atom-variables (remove-if-not #'logic-atom-p body))))
        (equalities (remove-if-not (lambda (l) (and (builtin-literal-p l) (named-p (car l) "=")))
                                   body))
        (aggregates (loop for l in body
                          when (aggregate-literal-p l)
                            collect (cons (aggregate-result l)
                                          (aggregate-group-variables l form)))))
    (flet ((known-p (x) (or (logic-constant-p x) (member x bound))))
      (loop
        (let ((changed nil))
          (dolist (e equalities)
            (destructuring-bind (a b) (cdr e)
              (cond ((and (logic-variable-p b) (not (member b bound)) (known-p a))
                     (push b bound) (setf changed t))
                    ((and (logic-variable-p a) (not (member a bound)) (known-p b))
                     (push a bound) (setf changed t)))))
          (dolist (a aggregates)
            (let ((r (car a)))
              (when (and (logic-variable-p r) (not (member r bound))
                         (every #'known-p (cdr a)))
                (push r bound) (setf changed t))))
          (unless changed (return bound)))))))

(defun stratify (rules)
  "Strata of RULES (a list of RULE objects): a list of lists of relation
symbols, lowest stratum first, each sorted by TERM<. Every relation that
occurs in a head or body atom appears exactly once. A relation's stratum is
the least S such that, over every edge Q -> R into it, S >= stratum(Q) for a
positive edge and S > stratum(Q) for a negative one; relations with no
incoming edge are in stratum 0. Empty strata are omitted, so the result has
no empty list.

Signals LOGIC-UNSTRATIFIABLE when a negative edge lies inside a strongly
connected component: RULE is the first rule in RULES that has such an edge,
CYCLE the relations of that component sorted by TERM<. When that edge comes
from an aggregate, the condition is a LOGIC-AGGREGATE-CYCLE."
  (multiple-value-bind (strata bad-rule cycle kind) (%strata rules)
    (when bad-rule
      (error (%unstratifiable-type kind) :rule bad-rule :cycle cycle))
    strata))

(defun %unstratifiable-type (kind)
  "The condition type for a bad edge of KIND (:NOT or :AGGREGATE)."
  (if (eq kind :aggregate) 'logic-aggregate-cycle 'logic-unstratifiable))

(defun %literal-atoms (lit)
  "The atoms a body literal reads, as a list of (ATOM . KIND), KIND NIL
(positive), :NOT or :AGGREGATE (every atom inside an aggregate, negated or
not). NIL for built-ins."
  (cond ((logic-atom-p lit) (list (cons lit nil)))
        ((and (not-literal-p lit) (logic-atom-p (second lit))) (list (cons (second lit) :not)))
        ((aggregate-literal-p lit)
         (loop for inner in (aggregate-body lit)
               for atom = (cond ((logic-atom-p inner) inner)
                                ((and (not-literal-p inner) (logic-atom-p (second inner)))
                                 (second inner)))
               when atom collect (cons atom :aggregate)))
        (t '())))

(defun %group-strata (nodes edges component components)
  "Assign a level to each component in topological order.
Each member list doubles as the component's identity."
  (let ((incoming (make-hash-table :test 'eq))
        (levels (make-hash-table :test 'eq))
        (highest -1))
    (dolist (edge edges)
      (let ((source (gethash (first edge) component))
            (target (gethash (second edge) component)))
        (unless (eq source target)
          (push edge (gethash target incoming)))))
    (dolist (group components)
      (let ((level 0))
        (dolist (edge (gethash group incoming))
          (let ((predecessor (gethash (first edge) component))
                (step (if (third edge) 1 0)))
            (setf level (max level (+ (gethash predecessor levels) step)))))
        (setf (gethash group levels) level
              highest (max highest level))))
    (let ((buckets (make-array (1+ highest) :initial-element nil)))
      (dolist (node (reverse nodes))
        (push node (aref buckets (gethash (gethash node component) levels))))
      (remove nil (coerce buckets 'list)))))

(defun %strata (rules)
  "STRATIFY without signalling: (values STRATA BAD-RULE CYCLE KIND). BAD-RULE
is NIL when RULES are stratifiable; KIND is the bad edge's, :NOT or
:AGGREGATE."
  (let ((node-set (make-hash-table :test 'eq))
        (nodes '())
        (edges '()))                    ; (FROM TO KIND RULE), KIND NIL, :NOT or :AGGREGATE
    ;; Linear in the rules: nodes in a hash set, not a list (logic-protocol#5).
    (flet ((node (r) (setf (gethash r node-set) t)))
      (dolist (rule rules)
        (let ((heads (mapcar #'atom-relation (rule-head-atoms rule)))
              (edge-p (member (rule-kind rule) '(:normal :choice))))
          (mapc #'node heads)
          (dolist (lit (append (rule-body rule)
                               (loop for element in (rule-choice-elements rule)
                                     append (cdr element))))
            (loop for (atom . kind) in (%literal-atoms lit)
                  do (node (atom-relation atom))
                     (when edge-p
                       (dolist (h heads)
                         (push (list (atom-relation atom) h kind rule) edges))))))))
    (setf nodes (sort (loop for r being the hash-keys of node-set collect r) #'term<)
          edges (nreverse edges))
    (let ((succ (make-hash-table :test 'eq))
          (index (make-hash-table :test 'eq))
          (low (make-hash-table :test 'eq))
          (on-stack (make-hash-table :test 'eq))
          (component (make-hash-table :test 'eq))
          (stack '())
          (counter 0)
          (components '()))             ; Tarjan emits sinks first
      (let ((seen (make-hash-table :test 'equal)))
        (dolist (e edges)
          (let ((key (cons (first e) (second e))))
            (unless (gethash key seen)
              (setf (gethash key seen) t)
              (push (second e) (gethash (first e) succ))))))
      (labels ((visit (v)
                 (setf (gethash v index) counter (gethash v low) counter)
                 (incf counter)
                 (push v stack)
                 (setf (gethash v on-stack) t)
                 (dolist (w (gethash v succ))
                   (cond ((not (gethash w index))
                          (visit w)
                          (setf (gethash v low) (min (gethash v low) (gethash w low))))
                         ((gethash w on-stack)
                          (setf (gethash v low) (min (gethash v low) (gethash w index))))))
                 (when (= (gethash v low) (gethash v index))
                   (let ((members '()))
                     (loop (let ((w (pop stack)))
                             (setf (gethash w on-stack) nil)
                             (push w members)
                             (when (eq w v) (return))))
                     (dolist (w members) (setf (gethash w component) members))
                     (push members components)))))
        (dolist (v nodes)
          (unless (gethash v index) (visit v))))
      ;; Visit edges in rule order so the first bad rule wins.
      (dolist (edge edges)
        (destructuring-bind (from to kind rule) edge
          (let ((group (gethash from component)))
            (when (and kind (eq group (gethash to component)))
              (return-from %strata
                (values nil rule (sort (copy-list group) #'term<) kind))))))
      (values (%group-strata nodes edges component components) nil nil))))
