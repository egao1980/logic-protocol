(in-package #:logic-protocol/optimize)

;;; One pipeline for APPLY-DELTA and SYNCHRONIZE: check the new set, derive its
;;; form, diff against the form the session reflects, plan, execute, commit.
;;; Everything that signals a LOGIC-OPTIMIZE-ERROR runs on values before the
;;; first call that changes the optimize session; the reflected set is assigned
;;; once, after the last such call returned.

(defun changed-entries (entries index pair same-p)
  "The ENTRIES that have no entry of the same pair in INDEX, or one that is not
SAME-P; in the order of ENTRIES."
  (remove-if (lambda (entry)
               (let ((other (gethash (funcall pair entry) index)))
                 (and other (funcall same-p entry other))))
             entries))

(defun same-kind-p (a b)
  (eq (variable-entry-kind a) (variable-entry-kind b)))

(defun same-row-p (a b)
  "True when the :ROW fact, the sums of the terms and the kinds of their
variables are the same. The :ROW fact is compared as written."
  (equal (row-entry-signature a) (row-entry-signature b)))

(defun diff (old new)
  "Four lists of entries, each in FACT< order of its facts: the rows of OLD that
go or change, the variables of OLD that go or change kind, the variables of NEW
that come or changed kind, the rows of NEW that come or changed."
  (values (changed-entries (form-rows old) (form-row-index new)
                           #'row-entry-pair #'same-row-p)
          (changed-entries (form-variables old) (form-variable-index new)
                           #'variable-entry-pair #'same-kind-p)
          (changed-entries (form-variables new) (form-variable-index old)
                           #'variable-entry-pair #'same-kind-p)
          (changed-entries (form-rows new) (form-row-index old)
                           #'row-entry-pair #'same-row-p)))

(defun plan (fs removed-rows removed-variables added-variables added-rows)
  "The changes as data, in the order they are made."
  (let ((edits (mapcar #'first (optimize-protocol:session-edit-variables
                                (session-session fs)))))
    (append
     (loop for row in removed-rows
           collect (list* :remove-row (row-entry-pair row)))
     (loop for variable in removed-variables
           for pair = (variable-entry-pair variable)
           when (member (variable-id fs pair) edits)
             collect (list* :remove-edit-variable pair))
     (loop for variable in removed-variables
           collect (list* :remove-variable (variable-entry-pair variable)))
     (loop for variable in added-variables
           collect (append (list :add-variable) (variable-entry-pair variable)
                           (list (variable-entry-kind variable))))
     (loop for row in added-rows
           collect (list* :add-row (row-entry-pair row))))))

(defun caller-mentions (fs)
  "An EQ table of the variables that a constraint the caller added to the
optimize session directly mentions: the terms of every row and soft row of the
session's problem that is not a row of FS and does not go with its variable.
What goes with a variable is its range, the ids (:LOWER SYMBOL) and
(:UPPER SYMBOL), and the wish (:EDIT SYMBOL) of an edit variable."
  (let* ((session (session-session fs))
         (problem (optimize-protocol:session-problem session))
         (edits (mapcar #'first (optimize-protocol:session-edit-variables session)))
         (row-index (form-row-index (session-form fs)))
         (mentions (make-hash-table :test #'eq)))
    (flet ((own-p (id)
             (if (consp id)
                 (case (first id)
                   ((:lower :upper) t)
                   (:edit (and (member (second id) edits) t)))
                 (let ((pair (gethash id (row-keys fs))))
                   (and pair (gethash pair row-index) t))))
           (note (row)
             (loop for (symbol) in (third row)
                   do (setf (gethash symbol mentions) t))))
      (dolist (row (optimize-protocol:problem-rows problem))
        (unless (own-p (first row))
          (note row)))
      (dolist (row (optimize-protocol:problem-soft-rows problem))
        (unless (own-p (first row))
          (note row))))
    mentions))

(defun variables-in-use (fs removed-variables)
  "Those of REMOVED-VARIABLES (entries of the form FS reflects) that cannot go:
the objective mentions them, or a constraint the caller added to the optimize
session does. Removing one would be refused by optimize-protocol after the
rows were removed, so it is looked for before the first change."
  (when removed-variables
    (let ((mentions (caller-mentions fs)))
      (remove-if-not (lambda (variable)
                       (let ((pair (variable-entry-pair variable)))
                         (or (member pair (session-objective-pairs fs) :test #'equal)
                             (gethash (variable-id fs pair) mentions))))
                     removed-variables))))

(defun may-require-more-p (added-variables added-rows)
  "True when what a delta adds can make the problem require more of the
backend than the session's problem does: a variable of a kind other than :REAL
(:INTEGER) or a soft row (:STRENGTHS, :QUADRATIC under a squared level). The
objective, which decides the rest, is fixed."
  (or (some (lambda (variable) (not (eq (variable-entry-kind variable) :real)))
            added-variables)
      (some (lambda (row)
              (let ((level (row-fact-level (row-entry-fact row))))
                (and level (not (eq level :required)))))
            added-rows)))

(defun preflight (fs new)
  "Signal optimize-protocol's own refusal of the problem of the form NEW before
the session is touched. Each change of a session is refused or made as a whole,
a sequence is not, and a removal cannot be undone (the value goes with the
variable). So when the problem would require more than the session's problem
does, the backend is asked through a scratch MAKE-SESSION that is dropped. The
condition is unwound and signalled again as it is: MAKE-SESSION's USE-BACKEND
must not be offered, a session keeps its backend. Builds two whole problems:
MOVE-TO calls it only for a delta that can require more (MAY-REQUIRE-MORE-P)."
  (let* ((session (session-session fs))
         (target (target-problem fs new)))
    (unless (subsetp (optimize-protocol:problem-requirements target)
                     (optimize-protocol:problem-requirements
                      (optimize-protocol:session-problem session))
                     :test #'equal)
      (let ((refusal (handler-case
                         (progn (optimize-protocol:make-session
                                 target :backend (optimize-protocol:session-backend session))
                           nil)
                       (optimize-protocol:optimize-unsupported (condition) condition))))
        (when refusal
          (error refusal))))))

(defun execute (fs new changes)
  "Make CHANGES on the optimize session; the forms come from the form NEW."
  (let ((session (session-session fs)))
    (dolist (change changes)
      (destructuring-bind (what a b &rest more) change
        (declare (ignore more))
        (let ((pair (list a b)))
          (ecase what
            (:remove-row
             (optimize-protocol:remove-constraint session (row-id fs pair)))
            (:remove-edit-variable
             (optimize-protocol:remove-edit-variable session (variable-id fs pair)))
            (:remove-variable
             (optimize-protocol:remove-variable session (variable-id fs pair)))
            (:add-variable
             (optimize-protocol:add-variable
              session (variable-form fs (gethash pair (form-variable-index new)))))
            (:add-row
             (optimize-protocol:add-constraint
              session (row-form fs (gethash pair (form-row-index new)))))))))))

(defun row-order-after (order removed-rows added-rows)
  "ORDER, the pairs of the rows in the order the optimize session has them,
after a delta: the removed rows gone, the added rows at the end, as
optimize-protocol sessions append."
  (let ((gone (make-hash-table :test #'equal)))
    (dolist (row removed-rows)
      (setf (gethash (row-entry-pair row) gone) t))
    (append (remove-if (lambda (pair) (gethash pair gone)) order)
            (mapcar #'row-entry-pair added-rows))))

(defun move-to (fs new-facts)
  "Make FS reflect NEW-FACTS (vocabulary facts, sorted by FACT<, not checked)
less what the checks drop by CONTINUE. The changes made."
  (let* ((program (session-program fs))
         (facts (checked-facts program new-facts (session-levels fs)))
         (new (derive facts)))
    (multiple-value-bind (removed-rows removed-variables added-variables added-rows)
        (diff (session-form fs) new)
      (let ((in-use (variables-in-use fs removed-variables)))
        (when in-use
          (refuse program :variable-in-use (mapcar #'variable-entry-fact in-use))))
      (let ((changes (plan fs removed-rows removed-variables added-variables added-rows)))
        (when changes
          (when (may-require-more-p added-variables added-rows)
            (preflight fs new))
          (execute fs new changes))
        (setf (session-facts fs) facts
              (session-form fs) new
              (session-row-order fs)
              (row-order-after (session-row-order fs) removed-rows added-rows))
        changes))))

(defun apply-delta (fs delta)
  "Change the session by the vocabulary facts of DELTA; the changes made.

DELTA is a logic-protocol delta. Nothing is read from the program's model: the
facts FS reflects become those it reflected, less DELTA's removed, plus its
added, checked as a whole. The changes are data, in the order they were made:
(:remove-row F K), (:remove-edit-variable N K), (:remove-variable N K),
(:add-variable N K KIND), (:add-row F K). A row is compared by its :ROW fact as
written, the sums of its terms and the kinds of their variables. Does not
solve. A delta with no vocabulary fact returns NIL and touches nothing.
Signals LOGIC-OPTIMIZE-ERROR before the session is touched (CONTINUE on the six
checks; none on :VARIABLE-IN-USE: a variable that would go or change kind while
the objective, or a constraint the caller added to the optimize session,
mentions it); OPTIMIZE-PROTOCOL:OPTIMIZE-UNSUPPORTED passes through. Not
handled, FS is as it was."
  (check-type fs fact-session)
  (flet ((vocabulary (facts)
           (loop for fact in facts
                 when (vocabulary-fact-p fact)
                   collect (logic-protocol:exact-form fact))))
    (let ((added (vocabulary (logic-protocol:delta-added delta)))
          (removed (vocabulary (logic-protocol:delta-removed delta))))
      (when (or added removed)
        (let ((set (make-hash-table :test #'equal)))
          (dolist (fact (session-facts fs))
            (setf (gethash fact set) t))
          (dolist (fact removed)
            (remhash fact set))
          (dolist (fact added)
            (setf (gethash fact set) t))
          (move-to fs (logic-protocol:sort-facts
                       (loop for fact being the hash-keys of set collect fact))))))))

(defun synchronize (fs)
  "Change the session to the program's model; the changes made.

As APPLY-DELTA, with (PROBLEM-FACTS program) as the new set: for a caller
without the delta, and to catch up after a delta that was refused."
  (check-type fs fact-session)
  (move-to fs (problem-facts (session-program fs))))

(defun update-facts (fs &key assert retract budget logic-budget)
  "Update the program, apply its delta, update the session: the delta of
values ((n k old new) ...) in optimize-protocol's order, the status, the changes.

LOGIC-BUDGET goes to LOGIC-PROTOCOL:UPDATE, BUDGET to OPTIMIZE-PROTOCOL:UPDATE.
With no facts the problem is solved as it stands. When APPLY-DELTA signals and
nobody handles it the program has the write and the session does not;
SYNCHRONIZE catches up. A variable the caller added to the session directly has
no pair and is not in the delta of values."
  (check-type fs fact-session)
  (let* ((delta (logic-protocol:update (session-program fs)
                                       :assert assert :retract retract
                                       :budget logic-budget))
         (changes (apply-delta fs delta)))
    (multiple-value-bind (value-delta status)
        (optimize-protocol:update (session-session fs) :budget budget)
      (values (loop for (symbol . values) in value-delta
                    for pair = (gethash symbol (variable-keys fs))
                    when pair collect (append pair values))
              status
              changes))))
