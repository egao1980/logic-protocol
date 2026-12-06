(in-package #:logic-protocol/conformance)

;;; The checker itself (check-model.lisp): it accepts the backend's right
;;; answers and refuses planted wrong ones (an extra fact, a missing fact, a
;;; cyclic proof, a false why-not reason, a wrong delta, tick or weak cost).

(defun problem-kinds (thunk)
  "The problem kinds THUNK's MODEL-CHECK-FAILURE lists, or :ACCEPTED."
  (handler-case (progn (funcall thunk) :accepted)
    (model-check-failure (c) (remove-duplicates (mapcar #'car (model-check-problems c))))))

(defmacro refused-with (kind form)
  "True when FORM signals MODEL-CHECK-FAILURE listing a problem of KIND."
  `(let ((kinds (problem-kinds (lambda () ,form))))
     (and (listp kinds) (member ,kind kinds) t)))

(defun chain-program-3 ()
  (make-test-program :rules (closure-rules) :facts '((edge 1 2) (edge 2 3) (edge 3 4))))

(defun reach-program ()
  (make-test-program :rules *reach-rules*
                     :facts '((start 1) (node 1) (node 2) (node 3) (node 4)
                              (edge 1 2) (edge 2 3))))

(deftest check-model-accepts-right-models
  (ok (check-model (chain-program-3)))
  (requiring (:stratified-negation)
    (ok (check-model (reach-program))))
  (ok (check-model (make-test-program)) "the empty program")
  (ok (check-model (make-test-program :rules '((rule (on)))))))

(deftest check-model-refuses-an-extra-fact
  (let* ((p (chain-program-3)) (m (model p)))
    (ok (refused-with :unsupported (check-model p :model (cons '(path 4 1) m))))
    (ok (refused-with :unsupported (check-model p :model (cons '(edge 9 9) m)))
        "an extra fact of a base relation")
    (ok (refused-with :not-closed (check-model p :model (cons '(edge 4 5) m)
                                                 :base (cons '(edge 4 5) (program-base-facts p))))
        "an extra base fact whose consequences are missing"))
  (requiring (:stratified-negation)
    (let ((p (reach-program)))
      (ok (refused-with :unsupported (check-model p :model (cons '(reach 4) (model p)))))
      (ok (refused-with :negated-atom-holds (check-model p :model (cons '(reach 4) (model p))))
          "the proof of (unreach 4) now reads a negation that fails"))))

(deftest check-model-refuses-a-missing-fact
  (let* ((p (chain-program-3)) (m (model p)))
    (ok (refused-with :not-closed (check-model p :model (remove '(path 1 4) m :test #'equal))))
    (ok (refused-with :not-closed (check-model p :model (remove '(path 2 3) m :test #'equal) :proofs nil)))
    (ok (refused-with :proof-fact-not-in-model
                      (check-model p :model (remove '(path 2 4) m :test #'equal)))
        "the proof of (path 1 4) uses (path 2 4)")
    (ok (refused-with :base-fact-missing (check-model p :model (remove '(edge 1 2) m :test #'equal)))))
  (requiring (:stratified-negation)
    (let ((p (reach-program)))
      (ok (refused-with :not-closed (check-model p :model (remove '(unreach 4) (model p)
                                                                 :test #'equal)))))))

(defun %proof (fact rule bindings &rest premises)
  "A proof node by hand: RULE a RULE object (NIL for a base fact)."
  (flet ((inst (x) (substitute-bindings x bindings)))
    (make-instance 'proof :fact fact :rule rule :bindings bindings :premises premises
                          :negated (and rule (mapcar (lambda (l) (inst (second l)))
                                                     (remove-if-not (lambda (l) (and (consp l) (string= (symbol-name (car l)) "NOT")))
                                                                    (rule-body rule)))))))

(deftest check-proof-refuses-cyclic-proofs
  ;; edges 1 -> 2 -> 1, nonlinear closure.
  (let* ((p (make-test-program :rules (closure-rules :nonlinear) :facts '((edge 1 2) (edge 2 1))))
         (r1 (first (program-rules p)))
         (r2 (second (program-rules p)))
         (keys (list :model (model p) :base (program-base-facts p) :rules (program-rules p)))
         (e12 (%proof '(edge 1 2) nil nil))
         (e21 (%proof '(edge 2 1) nil nil))
         (p12 (%proof '(path 1 2) r1 '((?x . 1) (?y . 2)) e12))
         (p21 (%proof '(path 2 1) r1 '((?x . 2) (?y . 1)) e21))
         (p11 (%proof '(path 1 1) r2 '((?x . 1) (?z . 1) (?y . 2)) p12 p21)))
    (ok (apply #'check-proof p11 keys) "a right proof is accepted")
    ;; A finite tree with (path 1 2) below itself: each step is a right rule
    ;; instance, only the tree is not well-founded.
    (let ((outer (%proof '(path 1 2) r2 '((?x . 1) (?z . 2) (?y . 1)) p11 p12)))
      (ok (refused-with :cyclic-proof (apply #'check-proof outer keys))))
    ;; A node that is its own premise: (path 1 1) from (path 1 1), (path 1 1).
    (let ((self (%proof '(path 1 1) r2 '((?x . 1) (?z . 1) (?y . 1)))))
      (setf (slot-value self 'logic-protocol::premises) (list self self))
      (ok (refused-with :cyclic-proof (apply #'check-proof self keys))))))

(deftest check-proof-refuses-wrong-steps
  (let* ((p (chain-program-3))
         (r1 (first (program-rules p)))
         (keys (list :model (model p) :base (program-base-facts p) :rules (program-rules p))))
    (ok (refused-with :head-mismatch
                      (apply #'check-proof (%proof '(path 1 3) r1 '((?x . 1) (?y . 2))
                                                   (%proof '(edge 1 2) nil nil))
                             keys)))
    (ok (refused-with :base-proof-of-derived-fact
                      (apply #'check-proof (%proof '(path 1 2) nil nil) keys)))
    (ok (refused-with :bad-bindings
                      (apply #'check-proof (%proof '(path 1 2) r1 '((?y . 2) (?x . 1))
                                                   (%proof '(edge 1 2) nil nil))
                             keys)))
    (ok (refused-with :rule-not-in-program
                      (apply #'check-proof (%proof '(path 1 2) (parse-rule (rule-form r1))
                                                   '((?x . 1) (?y . 2))
                                                   (%proof '(edge 1 2) nil nil))
                             keys)))))

(deftest check-why-not-refuses-false-reasons
  (let* ((p (chain-program-3))
         (rules (program-rules p))
         (keys (list :model (model p) :rules rules))
         (fact '(path 1 9)))
    (ok (apply #'check-why-not (explain p fact) keys))
    (flet ((w (&rest reasons)
             (make-instance 'why-not
                            :fact fact
                            :reasons (loop for (rule literal index) in reasons
                                           collect (make-instance 'why-not-reason
                                                                  :rule rule :literal literal
                                                                  :index index)))))
      (ok (refused-with :why-not-literal-holds
                        (apply #'check-why-not
                               (w (list (first rules) '(edge 1 9) 0)
                                  (list (second rules) '(edge 1 ?y) 0))
                               keys))
          "(edge 1 ?y) has a solution")
      (ok (refused-with :why-not-candidates
                        (apply #'check-why-not (w (list (first rules) '(edge 1 9) 0)) keys))
          "a candidate rule is left out")
      (ok (refused-with :why-not-of-a-model-fact
                        (check-why-not (make-instance 'why-not :fact '(path 1 2)) :model (model p)
                                                                                 :rules rules))))))

(deftest check-delta-and-tick-refuse-wrong-answers
  (let ((before '((a 1) (b 1))) (after '((a 1) (c 1))))
    (ok (check-delta (make-delta :added '((c 1)) :removed '((b 1))) before after))
    (ok (refused-with :delta-added (check-delta (make-delta :removed '((b 1))) before after)))
    (ok (refused-with :delta-removed
                      (check-delta (make-delta :added '((c 1)) :removed '((a 1) (b 1))) before after))))
  (let ((rules (list (parse-rule '(rule (next (count ?n)) :- (count ?m) (succ ?m ?n))))))
    (ok (check-tick '((count 0) (succ 0 1)) '((count 1)) rules))
    (ok (refused-with :tick-base (check-tick '((count 0) (succ 0 1)) '((count 1) (succ 0 1)) rules)))
    (ok (refused-with :tick-base (check-tick '((count 0) (succ 0 1)) '() rules)))))

(deftest check-weak-refuses-wrong-instances
  (let ((p (make-test-program :facts '((cost 1 5) (cost 2 3) (big 2))))
        (rules '((rule (weak ?c ?x) :- (cost ?x ?c)) (rule (weak (1 2) ?x) :- (big ?x)))))
    (multiple-value-bind (instances groundings) (weak-instances p rules)
      (ok (check-weak p rules instances :groundings groundings))
      (ok (refused-with :weak-instances (check-weak p rules (cdr instances))))
      (ok (refused-with :weak-groundings
                        (check-weak p rules instances :groundings (reverse groundings)))))))
