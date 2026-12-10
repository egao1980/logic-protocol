(in-package #:logic-protocol/tests)

;;; 0.8.0: UPDATE's delta is sorted on first read (logic-protocol#21), and
;;; COPY-PROGRAM (BACKEND-COPY-STATE, default method on the mock backend).

(deftest delta-sorted-on-first-read
  (let* ((p (mock-program))
         (d (update p :assert '((p 3) (p 1) (p 2) (p 1)))))
    (ok (not (delta-empty-p d)))
    (ok (equal (delta-added d) '((p 1) (p 2) (p 3))) "sorted and deduplicated")
    (ok (eq (delta-added d) (delta-added d)) "sorted once")
    (ok (null (delta-removed d)))
    (ok (delta-empty-p (update p :assert '((p 1)))) "empty without a sort")
    (let ((d2 (update p :retract '((p 3) (p 1)))))
      (ok (string= (princ-to-string d2) (princ-to-string (make-delta :removed '((p 1) (p 3))))))
      (ok (equal (delta-removed d2) '((p 1) (p 3)))))))

(deftest copy-program-default-method
  (let* ((p (mock-program))
         (mock (program-backend p)))
    (add-rules p '((rule (q ?x) :- (p ?x))))
    (update p :assert '((p 1) (p 2)))
    (tick p)
    (update p :assert '((p 1) (p 2)))
    (setf (mock-calls mock) '())
    (let ((c (copy-program p :facts '((p 3) (p 3)))))
      (ok (eq (program-backend c) mock))
      (ok (equal (mapcar #'rule-form (program-rules c)) (mapcar #'rule-form (program-rules p))))
      (ok (= (program-time c) 1) "the time step is copied")
      (ok (equal (program-base-facts c) '((p 1) (p 2) (p 3))))
      (ok (equal (program-base-facts p) '((p 1) (p 2))) "the original is unchanged")
      (let ((calls (calls-of mock :add-rules :update)))
        (ok (equal (mapcar #'first calls) '(:add-rules :update :update))
            "default BACKEND-COPY-STATE: add-rules, base facts, then the new facts")
        (ok (equal (sort-facts (second (second calls))) '((p 1) (p 2))))
        (ok (equal (third calls) '(:update ((p 3)) ()))))
      (update c :retract '((p 1)))
      (ok (equal (program-base-facts p) '((p 1) (p 2))) "writes to the copy stay there"))))

(deftest copy-program-checks-and-budget
  (let ((p (mock-program)))
    (ok (signals (copy-program p :facts '((p ?x))) 'logic-syntax-error))
    (ok (eq :gave-up
            (handler-bind ((logic-budget-exceeded
                             (lambda (c) (declare (ignore c)) (invoke-restart 'use-value :gave-up))))
              (copy-program p :facts '((p 1) (p 2) (p 3)) :budget 1)))
        "USE-VALUE returns the value instead of the copy")
    (ok (null (program-base-facts p)))))
