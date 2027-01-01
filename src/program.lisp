(in-package #:logic-protocol)

;;; Programs and the front functions. A PROGRAM is a backend, its opaque
;;; state, the accepted rules in order, and the time step.
;;;
;;; Threads: the reads (QUERY, HOLDS-P, EXPLAIN, all three with or without
;;; :ASSUME, WEAK-INSTANCES, PROGRAM-FACTS, PROGRAM-BASE-FACTS,
;;; PROGRAM-RULES) never change the program, and any number of threads may
;;; run them on one program at once. The writes (ADD-RULE, ADD-RULES,
;;; UPDATE, ASSERT-FACT, RETRACT-FACT, TICK) need the program to themselves:
;;; no other read or write at the same time. So a program built once and then
;;; only queried, such as a cached policy, needs no lock.
;;;
;;; Order guarantees (determinism): every list a front function returns is
;;; sorted. Facts and delta lists by FACT<; query answers by their values
;;; in variable order, compared left to right with TERM<; rules in the order
;;; they were added. Results never depend on hash-table order, evaluation
;;; order or the order facts were asserted in.
;;;
;;; Facts given to UPDATE, ASSERT-FACT, RETRACT-FACT and :ASSUME must be
;;; ground atoms; anything else signals LOGIC-SYNTAX-ERROR (FORM = that
;;; datum) before the backend is called.
;;;
;;; :ASSUME (QUERY, HOLDS-P, EXPLAIN, WEAK-INSTANCES): a list of facts that
;;; hold as extra base facts for this call only. The call reads a state from
;;; BACKEND-ASSUME (the program's state plus those facts) and drops it; the
;;; program's own state is never written, so the call is a read like any
;;; other. L1 evaluates a request this way: the request's facts are the
;;; assumption.

(defclass program ()
  ((backend :initarg :backend :accessor program-backend)
   (state :initarg :state :accessor program-state)
   (rules :initform '() :accessor program-rules
          :documentation "The accepted RULE objects, in the order added.")
   (time :initform 0 :accessor program-time
         :documentation "The time step: 0, then +1 per TICK.")))

(defmethod print-object ((p program) stream)
  (print-unreadable-object (p stream :type t :identity t)
    (format stream "~S, ~D rule~:P, t=~D"
            (ignore-errors (backend-name (program-backend p)))
            (length (program-rules p)) (program-time p))))

;;; Internal helpers

(defmacro with-use-value (&body body)
  "Run BODY with the USE-VALUE restart every budgeted front function offers
for LOGIC-BUDGET-EXCEEDED: abandon the call (backend GFs are transactional
and nothing is written to the program before they return) and return VALUE."
  `(restart-case (progn ,@body)
     (use-value (value)
       :report "Abandon the operation, leave the program as it was, and return VALUE."
       :test (lambda (c) (or (null c) (typep c 'logic-budget-exceeded)))
       :interactive (lambda ()
                      (format *query-io* "Value to return: ")
                      (force-output *query-io*)
                      (list (read *query-io*)))
       value)))

(defun %meter (budget operation program &optional variables)
  (let ((meter (make-budget-meter budget operation)))
    (setf (%meter-program meter) program
          (%meter-variables meter) variables)
    meter))

(defun %sorted-delta (delta)
  "DELTA, from a backend, as the caller gets it: sorted when first read."
  (%lazy-sorted-delta (delta-added delta) (delta-removed delta)))

(defun %check-facts (program facts)
  "Signal LOGIC-SYNTAX-ERROR unless FACTS is a list of ground atoms; return
them without duplicates. Floats are read with EXACT-FORM first. A relation
is checked once per call (GROUND-ATOM-P on its first fact, then only the
arguments of the others)."
  (setf facts (exact-form facts))
  (unless (and (listp facts) (proper-list-p facts))
    (error 'logic-syntax-error :form facts :reason "expected a list of facts" :program program))
  (let ((relations (make-hash-table :test 'eq)))
    (dolist (f facts)
      (unless (if (and (consp f) (gethash (car f) relations))
                  (and (proper-list-p f) (every #'logic-constant-p (cdr f)))
                  (and (ground-atom-p f)
                       (setf (gethash (car f) relations) t)))
        (error 'logic-syntax-error :form f :reason (%with-hint "a fact is a ground atom" f)
                                   :program program))))
  (%dedupe facts))

(defun %rule-feature (backend rule)
  "The feature BACKEND lacks for RULE, or NIL. The kind's feature is checked
first (:WEAK needs :WEAK-CONSTRAINTS), then negation (also inside an
aggregate), then aggregates."
  (let ((features (backend-features backend)))
    (flet ((lacks (f) (not (member f features))))
      (or (ecase (rule-kind rule)
            (:normal nil)
            (:next (and (lacks :time-step) :time-step))
            (:choice (and (lacks :choice) :choice))
            (:constraint (and (lacks :constraint) :constraint))
            (:weak (and (lacks :weak-constraints) :weak-constraints)))
          (or (%body-feature features (rule-body rule))
              (loop for element in (rule-choice-elements rule)
                      thereis (%body-feature features (cdr element))))))))

(defun %body-feature (features body)
  "The feature (of negation, then aggregates) FEATURES lack for BODY, or NIL."
  (flet ((lacks (f) (not (member f features))))
    (or (and (some (lambda (lit)
                     (or (not-literal-p lit)
                         (and (aggregate-literal-p lit)
                              (some #'not-literal-p (aggregate-body lit)))))
                   body)
             (lacks :stratified-negation)
             (lacks :unstratified-negation)
             :stratified-negation)
        (and (some #'aggregate-literal-p body)
             (lacks :aggregates)
             :aggregates))))

(defun %check-rule (program backend item)
  "Run ADD-RULES' per-rule checks on ITEM (a form or a RULE) in order: parse,
feature, safety. Return the RULE."
  (let ((rule (if (typep item 'rule) item (%parse-rule item nil nil program))))
    (let ((feature (%rule-feature backend rule)))
      (when feature
        (error 'logic-unsupported-rule :rule rule :feature feature :backend backend
                                       :program program)))
    (let ((unsafe (rule-unsafe-variables rule)))
      (when unsafe
        (error 'logic-unsafe-rule :rule rule :form (rule-form rule) :variables unsafe
                                  :program program)))
    rule))

(defun %first-unstratifiable (earlier batch)
  "NIL when EARLIER followed by BATCH (lists of rules) is stratifiable. Else
(values K CYCLE KIND): K the least index such that EARLIER plus the first K+1
rules of BATCH are not, CYCLE and KIND what %STRATA reports for that prefix. A prefix
of a stratifiable list is stratifiable, so one %STRATA call settles the
usual case and a binary search over prefixes finds K."
  (let ((all (append earlier batch)))
    (unless (nth-value 1 (%strata all))
      (return-from %first-unstratifiable nil))
    (let ((lo 0) (hi (1- (length batch))))   ; the prefix ending at HI is bad
      (loop while (< lo hi)
            do (let ((mid (floor (+ lo hi) 2)))
                 (if (nth-value 1 (%strata (append earlier (subseq batch 0 (1+ mid)))))
                     (setf hi mid)
                     (setf lo (1+ mid)))))
      (multiple-value-bind (strata rule cycle kind)
          (%strata (append earlier (subseq batch 0 (1+ lo))))
        (declare (ignore strata rule))
        (values lo cycle kind)))))

(defun %migrate (program backend meter)
  "A state on BACKEND holding PROGRAM's committed rules and base facts.
Returns it; PROGRAM itself is not changed."
  (let ((state (backend-make-state backend))
        (base (backend-base-facts (program-backend program) (program-state program))))
    (when (program-rules program)
      (backend-add-rules backend state (program-rules program) meter))
    (when base
      (backend-update backend state (%dedupe base) '() meter))
    state))

(defun %first-bad-literal (pattern)
  "The literal of PATTERN that is not a body literal (for a hint), or PATTERN."
  (or (and (consp pattern) (proper-list-p pattern) (named-p (car pattern) "AND")
           (find-if-not #'body-literal-p (cdr pattern)))
      pattern))

(defun %pattern-body (program pattern)
  "PATTERN as a list of body literals; LOGIC-SYNTAX-ERROR when malformed,
LOGIC-UNSAFE-RULE when unsafe. Floats are read with EXACT-FORM first."
  (setf pattern (exact-form pattern))
  (let ((body (cond ((body-literal-p pattern) (list pattern))
                    ((and (consp pattern) (proper-list-p pattern)
                          (named-p (car pattern) "AND")
                          (cdr pattern)
                          (every #'body-literal-p (cdr pattern)))
                     (copy-list (cdr pattern)))
                    (t (error 'logic-syntax-error
                              :form pattern :program program
                              :reason (%with-hint
                                       "a pattern is an atom, a built-in, (not …), an aggregate or (and LIT...)"
                                       (%first-bad-literal pattern)))))))
    (let ((unsafe (rule-unsafe-variables body)))
      (when unsafe
        (error 'logic-unsafe-rule :rule nil :form pattern :variables unsafe :program program)))
    (let* ((backend (program-backend program))
           (feature (%body-feature (backend-features backend) body)))
      (when feature
        (error 'logic-unsupported-rule :rule nil :feature feature :backend backend
                                       :program program)))
    body))

(defun %call-with-assumptions (program facts meter thunk)
  "Call THUNK with the state the call reads: PROGRAM's own state, or with
FACTS (checked, distinct) the state BACKEND-ASSUME makes from it. PROGRAM is
not written."
  (funcall thunk
           (if (null facts)
               (program-state program)
               (backend-assume (program-backend program) (program-state program)
                               (program-rules program) facts meter))))

(defun %query (program pattern limit budget assume)
  (let* ((body (%pattern-body program pattern))
         (assume (%check-facts program assume))
         (variables (rule-variables body))
         (meter (%meter budget :query program variables)))
    (%call-with-assumptions
     program assume meter
     (lambda (state)
       (let ((answers (normalize-answers
                       (backend-query (program-backend program) state body meter)
                       variables)))
         (if limit
             (subseq answers 0 (min limit (length answers)))
             answers))))))

;;; Front functions

(defun make-program (&key (backend *logic-backend*) rules facts budget)
  "A new program on BACKEND, then (ADD-RULES RULES) and (UPDATE :ASSERT FACTS)
under BUDGET. With no backend, signal LOGIC-NO-BACKEND with a USE-BACKEND
restart that takes the backend to use."
  (let* ((backend (or backend
                      (restart-case (error 'logic-no-backend)
                        (use-backend (backend)
                          :report "Use another backend for the new program."
                          :interactive (lambda ()
                                         (format *query-io* "Backend (evaluated): ")
                                         (force-output *query-io*)
                                         (list (eval (read *query-io*))))
                          backend))))
         (program (make-instance 'program :backend backend
                                          :state (backend-make-state backend))))
    (when rules (add-rules program rules :budget budget))
    (when facts (update program :assert facts :budget budget))
    program))

(defun add-rules (program rules &key budget)
  "Add RULES (surface forms or RULE objects) in order. First each rule, in
order: PARSE-RULE when it is a form (LOGIC-SYNTAX-ERROR); a rule kind the
backend lacks (:NEXT needs :TIME-STEP, :CHOICE and :CONSTRAINT their own
keyword, :WEAK :WEAK-CONSTRAINTS, a (not …) literal :STRATIFIED-NEGATION or
:UNSTRATIFIED-NEGATION; the kind is checked before negation) signals
LOGIC-UNSUPPORTED-RULE; RULE-UNSAFE-VARIABLES non-NIL signals
LOGIC-UNSAFE-RULE. Then, unless the backend has :UNSTRATIFIED-NEGATION, the
whole batch is stratified once with the program's rules (since 0.4.0; one
STRATIFY per call, not one per rule): when that fails, LOGIC-UNSTRATIFIABLE
names the first rule of the batch whose prefix (the program's rules and the
batch up to that rule) is unstratifiable, and the CYCLE STRATIFY reports for
that prefix: the same rule and cycle a rule-by-rule check finds, also when
STRATIFY would blame an earlier rule of the same cycle. Restarts per rule:
DROP-RULE for all four conditions, USE-BACKEND for LOGIC-UNSUPPORTED-RULE
and LOGIC-UNSTRATIFIABLE (see conditions.lisp). After DROP-RULE on a
stratification error the rest of the batch is stratified again. USE-BACKEND
moves the program; the per-rule checks then run again on the new backend
for that rule and the ones after it. Rules accepted earlier in the same call
go to the new backend too. The accepted rules then go to BACKEND-ADD-RULES
in one call (no call when none was accepted), and only then join
PROGRAM-RULES. Returns the DELTA."
  (let ((meter (%meter budget :add-rules program)))
    (with-use-value
      (let ((backend (program-backend program))
            (state (program-state program)))
        (flet ((move (new-backend)
                 (setf state (%migrate program new-backend meter)
                       backend new-backend))
               (backend-restart-p (c)
                 (or (null c) (typep c '(or logic-unstratifiable logic-unsupported-rule))))
               (read-backend ()
                 (format *query-io* "Backend (evaluated): ")
                 (force-output *query-io*)
                 (list (eval (read *query-io*)))))
          (labels ((check-each (items)
                     ;; The per-rule checks; the accepted RULEs in order.
                     (let ((accepted '()))  ; newest first
                       (dolist (item items (nreverse accepted))
                         (loop
                           (let ((outcome
                                   (restart-case (%check-rule program backend item)
                                     (drop-rule ()
                                       :report "Leave this rule out and go on with the rest."
                                       :drop)
                                     (use-backend (new-backend)
                                       :report "Move the program to another backend and retry the rule."
                                       :test backend-restart-p
                                       :interactive read-backend
                                       (move new-backend)
                                       :retry))))
                             (case outcome
                               (:drop (return))
                               (:retry)
                               (t (push outcome accepted) (return)))))))))
            (let ((new (check-each rules)))
              (loop
                (when (member :unstratified-negation (backend-features backend))
                  (return))
                (multiple-value-bind (k cycle kind) (%first-unstratifiable (program-rules program) new)
                  (unless k (return))
                  (let ((rule (nth k new)))
                    (restart-case
                        (error (%unstratifiable-type kind) :rule rule :cycle cycle :program program)
                      (drop-rule ()
                        :report "Leave this rule out and go on with the rest."
                        (setf new (append (subseq new 0 k) (nthcdr (1+ k) new))))
                      (use-backend (new-backend)
                        :report "Move the program to another backend and retry the rule."
                        :test backend-restart-p
                        :interactive read-backend
                        (move new-backend)
                        (setf new (append (subseq new 0 k) (check-each (nthcdr k new)))))))))
              (let ((delta (if new
                               (backend-add-rules backend state new meter)
                               (make-delta))))
                (setf (program-backend program) backend
                      (program-state program) state
                      (program-rules program) (append (program-rules program) new))
                (%sorted-delta delta)))))))))

(defun copy-program (program &key facts budget)
  "A new program with PROGRAM's backend, rules, base facts, model and time
step, then (UPDATE :ASSERT FACTS) on it under BUDGET (0.8.0). Writes to
either program leave the other alone. PROGRAM is only read, so this is a
read like QUERY: many threads may copy one program at once.

This is how one rule set is evaluated against many independent fact sets
and each result kept as a program (EXPLAIN, several queries, later
updates): build a rules-only program once, then copy it per fact set. The
copy costs about what the backend needs to share or copy the state
(BACKEND-COPY-STATE), not a re-parse and re-check of the rules. For a
single read, QUERY with :ASSUME is cheaper still. A budget exceeded in the
update signals LOGIC-BUDGET-EXCEEDED; its USE-VALUE returns the value given
instead of the copy."
  (let* ((facts (%check-facts program facts))
         (backend (program-backend program))
         (copy (make-instance 'program
                              :backend backend
                              :state (backend-copy-state backend (program-state program)
                                                         (program-rules program)))))
    (setf (program-rules copy) (copy-list (program-rules program))
          (program-time copy) (program-time program))
    (with-use-value
      (when facts
        (backend-update backend (program-state copy) facts '() (%meter budget :update copy)))
      copy)))

(defun add-rule (program rule &key budget)
  "(ADD-RULES PROGRAM (LIST RULE)). Returns the DELTA."
  (add-rules program (list rule) :budget budget))

(defun update (program &key assert retract budget)
  "Retract the base facts RETRACT, assert the base facts ASSERT (retractions
first: a fact in both ends up asserted), bring the model up to date
incrementally. Returns the DELTA of the model."
  (let ((assert (%check-facts program assert))
        (retract (%check-facts program retract))
        (meter (%meter budget :update program)))
    (with-use-value
      (%sorted-delta (backend-update (program-backend program) (program-state program)
                                     assert retract meter)))))

(defun assert-fact (program fact &key budget)
  "(UPDATE PROGRAM :ASSERT (LIST FACT)). Returns the DELTA."
  (update program :assert (list fact) :budget budget))

(defun retract-fact (program fact &key budget)
  "(UPDATE PROGRAM :RETRACT (LIST FACT)). Returns the DELTA."
  (update program :retract (list fact) :budget budget))

(defun query (program pattern &key limit budget assume)
  "Solutions of PATTERN: an atom, a built-in, (not …), or (and LIT...) of
those. Returns a list of binding alists ((VAR . VALUE) ...), one entry per
variable of PATTERN in first-occurrence order, without duplicates, sorted
(see the header); a ground pattern that holds gives (NIL). At most LIMIT
answers (the first ones in that order). An unsafe pattern signals
LOGIC-UNSAFE-RULE with RULE NIL and FORM PATTERN; a malformed one
LOGIC-SYNTAX-ERROR."
  (with-use-value
    (%query program pattern limit budget assume)))

(defun holds-p (program pattern &key budget assume)
  "True when PATTERN has a solution."
  (with-use-value
    (and (%query program pattern nil budget assume) t)))

(defun explain (program fact &key assume depth)
  "A PROOF when FACT is in the model, else a WHY-NOT (model.lisp). FACT must
be a ground atom (LOGIC-SYNTAX-ERROR). With DEPTH (a non-negative integer)
the proof is cut there (TRUNCATE-PROOF): the nodes at that depth keep their
rule and bindings but not their premises. PROOF-RULES and PROOF-BASE-FACTS
summarize a proof of any size."
  (setf fact (exact-form fact))
  (unless (ground-atom-p fact)
    (error 'logic-syntax-error :form fact
                               :reason (%with-hint "EXPLAIN takes a fact (a ground atom)" fact)
                               :program program))
  (let ((assume (%check-facts program assume)))
    (%call-with-assumptions
     program assume (%meter :unlimited :update program)
     (lambda (state)
       (let ((result (backend-explain (program-backend program) state fact)))
         (if (and depth (typep result 'proof))
             (truncate-proof result depth)
             result))))))

(defun tick (program &key budget)
  "Advance one time step (BACKEND-TICK); increments PROGRAM-TIME. Needs
:TIME-STEP (else LOGIC-UNSUPPORTED-RULE with RULE NIL). Returns the DELTA."
  (let ((backend (program-backend program)))
    (unless (member :time-step (backend-features backend))
      (error 'logic-unsupported-rule :rule nil :feature :time-step :backend backend
                                     :program program))
    (let ((meter (%meter budget :tick program)))
      (with-use-value
        (prog1 (%sorted-delta (backend-tick backend (program-state program) meter))
          (incf (program-time program)))))))

(defun program-facts (program &key relation)
  "The facts in the model, sorted; only RELATION's unless it is NIL."
  (sort-facts (backend-facts (program-backend program) (program-state program) relation)))

(defun program-base-facts (program &key relation)
  "The base facts, sorted; only RELATION's unless it is NIL."
  (sort-facts (remove-if-not (lambda (f) (or (null relation) (eq (atom-relation f) relation)))
                             (backend-base-facts (program-backend program)
                                                 (program-state program)))))
