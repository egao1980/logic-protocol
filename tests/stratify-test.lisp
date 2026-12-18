(in-package #:logic-protocol/tests)

(defun rules (&rest forms)
  (mapcar #'parse-rule forms))

(deftest stratify-positive-recursion
  (ok (equal (stratify (rules '(rule (path ?x ?y) :- (edge ?x ?y))
                              '(rule (path ?x ?z) :- (edge ?x ?y) (path ?y ?z))))
             '((edge path)))))

(deftest stratify-negation-layers
  (ok (equal (stratify (rules '(rule (p ?x) :- (q ?x))
                              '(rule (r ?x) :- (d ?x) (not (p ?x)))
                              '(rule (s ?x) :- (r ?x) (not (q ?x)))))
             '((d p q) (r s))))
  (ok (equal (stratify (rules '(rule (reach ?y) :- (start ?y))
                              '(rule (reach ?y) :- (reach ?x) (edge ?x ?y))
                              '(rule (unreach ?x) :- (node ?x) (not (reach ?x)))))
             '((edge node reach start) (unreach))))
  (ok (equal (stratify (rules '(rule (c ?x) :- (n ?x))
                              '(rule (b ?x) :- (n ?x) (not (c ?x)))
                              '(rule (a ?x) :- (n ?x) (not (b ?x)))))
             '((c n) (b) (a)))))

(deftest stratify-many-components
  ;; Each negative dependency forces one new stratum.
  (let* ((names (loop for i below 300 collect (make-symbol (format nil "R~D" i))))
         (rules (loop for previous in (cons 'seed names)
                      for name in names
                      collect (parse-rule `(rule (,name ?x) :- (base ?x) (not (,previous ?x)))))))
    (ok (equal (stratify rules) (cons '(base seed) (mapcar #'list names))))))

(deftest stratify-builtins-and-empty
  (ok (equal (stratify (rules '(rule (big ?x) :- (n ?x) (> ?x 10) (not (glob "a*" ?x)))))
             '((big n))))
  (ok (null (stratify '()))))

(deftest stratify-next-rules-add-no-edges
  (ok (equal (stratify (rules '(rule (next (p)) :- (not (p)))))
             '((p))))
  (ok (equal (stratify (rules '(rule (next (p ?x)) :- (d ?x) (not (p ?x)))
                              '(rule (q ?x) :- (p ?x))))
             '((d p q)))))

(deftest stratify-constraints-add-no-edges
  (ok (equal (stratify (rules '(rule :- (p ?x) (not (q ?x)))))
             '((p q)))))

(deftest-parametrize stratify-negative-cycles
    ((forms culprit cycle)
     ('((rule (p ?x) :- (d ?x) (not (q ?x)))
        (rule (q ?x) :- (d ?x) (not (p ?x))))
      0 '(p q))
     ('((rule (p ?x) :- (d ?x) (not (p ?x))))
      0 '(p))
     ('((rule (a ?x) :- (d ?x))
        (rule (win ?x) :- (move ?x ?y) (not (win ?y))))
      1 '(win))
     ('((rule (q ?x) :- (p ?x))
        (rule (r ?x) :- (q ?x))
        (rule (p ?x) :- (d ?x) (not (r ?x))))
      2 '(p q r)))
  (let ((rs (mapcar #'parse-rule forms)))
    (ok (signals (stratify rs) 'logic-unstratifiable))
    (ok (handler-case (progn (stratify rs) nil)
          (logic-unstratifiable (c)
            (and (eq (logic-error-rule c) (nth culprit rs))
                 (equal (logic-error-cycle c) cycle)))))))

(defparameter *two-player*
  '((rule (p ?x) :- (d ?x) (not (q ?x)))
    (rule (q ?x) :- (d ?x) (not (p ?x)))))

(deftest add-rules-unstratifiable-restarts
  (let ((p (mock-program)))
    (ok (signals (add-rules p *two-player*) 'logic-unstratifiable))
    (ok (null (program-rules p)))
    (ok (signals-with-restarts (logic-unstratifiable drop-rule use-backend)
          (add-rules p *two-player*)))))

(deftest add-rules-unstratifiable-drop-rule
  (let ((p (mock-program)))
    (handler-bind ((logic-unstratifiable #'drop-rule))
      (add-rules p (append *two-player* '((rule (r ?x) :- (p ?x))))))
    (ok (equal (mapcar #'rule-form (program-rules p))
               (list (first *two-player*) '(rule (r ?x) :- (p ?x))))
        "the rule that closes the cycle is the one dropped; later rules still go in")))

(deftest add-rules-unstratifiable-use-backend
  (let* ((asp (make-mock :name :asp :features '(:stratified-negation :unstratified-negation)))
         (p (mock-program)))
    (update p :assert '((d 1) (d 2)))
    (handler-bind ((logic-unstratifiable (lambda (c) (use-backend asp c))))
      (add-rules p *two-player*))
    (ok (eq (program-backend p) asp))
    (ok (equal (mapcar #'rule-form (program-rules p)) *two-player*))
    (ok (equal (program-base-facts p) '((d 1) (d 2))) "base facts moved to the new backend")
    (ok (equal (mapcar #'rule-form (mock-state-rules (program-state p))) *two-player*))))

(deftest unstratified-backend-skips-the-check
  (let ((p (mock-program :features '(:stratified-negation :unstratified-negation))))
    (add-rules p *two-player*)
    (ok (= (length (program-rules p)) 2))))

(deftest stratification-spans-calls
  (let ((p (mock-program)))
    (add-rule p (first *two-player*))
    (ok (signals (add-rule p (second *two-player*)) 'logic-unstratifiable))
    (ok (= (length (program-rules p)) 1))))

;;; One stratification per ADD-RULES call (#5, #6)

(deftest add-rules-batch-reports-each-culprit
  (let ((p (mock-program))
        (seen '()))
    (handler-bind ((logic-unstratifiable
                     (lambda (c)
                       (push (list (rule-form (logic-error-rule c)) (logic-error-cycle c)) seen)
                       (drop-rule c))))
      (add-rules p '((rule (a ?x) :- (d ?x))
                     (rule (p ?x) :- (d ?x) (not (q ?x)))
                     (rule (q ?x) :- (d ?x) (not (p ?x)))
                     (rule (b ?x) :- (a ?x) (not (p ?x)))
                     (rule (w ?x) :- (m ?x ?y) (not (w ?y)))
                     (rule (c ?x) :- (b ?x)))))
    (ok (equal (reverse seen)
               '(((rule (q ?x) :- (d ?x) (not (p ?x))) (p q))
                 ((rule (w ?x) :- (m ?x ?y) (not (w ?y))) (w))))
        "the rule that closes each cycle, in batch order, with its cycle")
    (ok (equal (mapcar #'rule-form (program-rules p))
               '((rule (a ?x) :- (d ?x))
                 (rule (p ?x) :- (d ?x) (not (q ?x)))
                 (rule (b ?x) :- (a ?x) (not (p ?x)))
                 (rule (c ?x) :- (b ?x)))))))

(deftest add-rules-per-rule-checks-come-first
  ;; Since 0.4.0 every rule's own checks run before the batch is stratified.
  (let ((p (mock-program))
        (seen '()))
    (handler-bind ((logic-error (lambda (c) (push (type-of c) seen) (drop-rule c))))
      (add-rules p (append *two-player* '((rule (u ?x) :- (d ?y))))))
    (ok (equal (reverse seen) '(logic-unsafe-rule logic-unstratifiable)))
    (ok (equal (mapcar #'rule-form (program-rules p)) (list (first *two-player*))))))

(deftest add-rules-use-backend-rechecks-the-rest
  ;; After USE-BACKEND on a stratification error, the rest of the batch is
  ;; checked against the new backend (here it lacks :TIME-STEP).
  (let* ((asp (make-mock :name :asp :features '(:stratified-negation :unstratified-negation)))
         (p (mock-program))
         (seen '()))
    (handler-bind ((logic-unstratifiable (lambda (c) (use-backend asp c)))
                   (logic-unsupported-rule (lambda (c)
                                             (push (logic-error-feature c) seen)
                                             (drop-rule c))))
      (add-rules p (append *two-player* '((rule (next (t ?x)) :- (p ?x))))))
    (ok (eq (program-backend p) asp))
    (ok (equal seen '(:time-step)))
    (ok (equal (mapcar #'rule-form (program-rules p)) *two-player*))))

(defun layered-rules (n)
  "N stratified rules over about N/2 relations, with negation: rule I
derives (rI ?x) from (rJ ?x) and not (rK ?x) for J, K < I."
  (loop for i from 1 to n
        collect (let ((head (intern (format nil "R~D" i) :logic-protocol/tests))
                      (pos (intern (format nil "R~D" (floor i 2)) :logic-protocol/tests))
                      (neg (intern (format nil "R~D" (floor i 3)) :logic-protocol/tests)))
                  `(rule (,head ?x) :- (,pos ?x) (d ?x) (not (,neg ?x))))))

(defun build-seconds (rules)
  "Seconds of real time per build of a mock program from RULES, over one
window of at least 0.1 s (so a coarse clock tick is small next to it). A
full GC first, where the Lisp has one, so garbage from earlier windows is
not collected inside this one."
  #+sbcl (sb-ext:gc :full t)
  (let ((start (get-internal-real-time))
        (runs 0))
    (loop do (make-program :backend (make-mock) :rules rules :budget :unlimited)
             (incf runs)
          until (> (- (get-internal-real-time) start) (* internal-time-units-per-second 1/10)))
    (/ (- (get-internal-real-time) start) internal-time-units-per-second runs)))

(defun best-build-seconds (small large &key (trials 7))
  "(values SMALL-SECONDS LARGE-SECONDS): the least BUILD-SECONDS of each rule
list over TRIALS windows, alternating, so a GC pause, a slow clock tick or
a busy machine in one window does not decide the ratio (logic-protocol#17)."
  (let ((best-small nil) (best-large nil))
    (loop repeat trials
          do (let ((s (build-seconds small))
                   (l (build-seconds large)))
               (setf best-small (if best-small (min best-small s) s)
                     best-large (if best-large (min best-large l) l))))
    (values best-small best-large)))

(deftest add-rules-is-linear-in-the-batch
  (multiple-value-bind (small large)
      (best-build-seconds (layered-rules 250) (layered-rules 1000))
    (let ((ratio (/ large (max small 1d-9))))
      ;; Linear: about 4; one stratification per rule: about 16 or more.
      (ok (< ratio 9) (format nil "1000 rules / 250 rules: ~,1F (best of 7: ~,4Fs / ~,4Fs)"
                              ratio large small)))))
