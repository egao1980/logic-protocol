(in-package #:logic-protocol/conformance)

;;; Real numbers (logic-protocol#18): comparisons across integers and
;;; rationals, floats read exactly, mixed order.

(deftest-parametrize real-comparisons
    ((a op b holds)
     (1/2 '< 1 t)
     (1 '< 1/2 nil)
     (1/2 '<= 1/2 t)
     (2 '> 3/2 t)
     (3/2 '>= 2 nil)
     (1/2 '= 1/2 t)
     (1/2 '= 1 nil)
     (2/4 '= 1/2 t)
     (1/2 '/= 1 t)
     (0.5d0 '= 1/2 t)
     (0.1d0 '= 1/10 nil)
     (0.1d0 '> 1/10 t)
     (0.9d0 '>= 9/10 t)
     (0.33d0 '< 33/100 nil)
     (1/2 '< "a" nil)
     (:a '> 1/2 nil))
  (let ((p (make-test-program :facts (list (list 'v a) (list 'w b))
                              :rules (list `(rule (yes) :- (v ?a) (w ?b) (,op ?a ?b))))))
    (ok (eq (holds-p p '(yes)) holds))
    (ok (eq (holds-p p (list op a b)) holds) "as a ground pattern")
    (ok (check-model p))))

(deftest real-threshold-table
  ;; deny at >= 9/10, ask at >= 1/3, else allow; the facts are doubles.
  (requiring (:stratified-negation)
    (let* ((rules '((rule (kind ?c :deny) :- (p ?c ?v) (>= ?v 0.9d0))
                    (rule (kind ?c :ask) :- (p ?c ?v) (>= ?v 0.33d0) (< ?v 0.9d0))
                    (rule (kind ?c :allow) :- (p ?c ?v) (< ?v 0.33d0))))
           (ps '(0d0 0.1d0 0.32999999999999996d0 0.33d0 0.5d0 0.8999999999999999d0
                 0.9d0 1d0))
           (p (make-test-program
               :rules rules
               :facts (loop for x in ps for i from 0 collect (list 'p i x)))))
      (ok (equal (mapcar (lambda (b) (cdr (assoc '?k b)))
                         (loop for i from 0 below (length ps)
                               append (query p `(kind ,i ?k))))
                 (mapcar (lambda (x) (cond ((>= x 0.9d0) :deny) ((>= x 0.33d0) :ask) (t :allow)))
                         ps))
          "the same answer as the double comparison, also at the edges")
      (ok (check-model p)))))

(deftest real-equality-binds
  (let ((p (make-test-program :facts '((v 1/2) (v 0.75d0) (v 1)))))
    (ok (equal (query p '(and (v ?x) (= ?y ?x) (< ?y 1)))
               '(((?x . 1/2) (?y . 1/2)) ((?x . 3/4) (?y . 3/4)))))
    (ok (equal (query p '(v 0.5d0)) '(nil)) "a float pattern finds its rational")
    (ok (check-model p))))

(deftest real-order-mixed
  (let ((p (make-test-program :facts '((item 1) (item "a") (item 1/2) (item -1/3)
                                       (item 2.5d0) (item :b) (item 2)))))
    (ok (equal (mapcar (lambda (b) (cdr (first b))) (query p '(item ?x)))
               '(-1/3 1/2 1 2 5/2 "a" :b))
        "rationals by value, then strings, then symbols")
    (ok (check-model p))))

(deftest real-update-and-explain
  (let ((p (make-test-program
            :rules '((rule (high ?c) :- (p ?c ?v) (> ?v 1/2)))
            :facts '((p :a 0.75d0) (p :b 0.25d0)))))
    (ok (equal (program-facts p :relation 'high) '((high :a))))
    (let ((proof (explain p '(high :a))))
      (ok (typep proof 'proof))
      (ok (equal (proof-builtins proof) '((> 3/4 1/2)))))
    (let ((d (checked p (update p :retract '((p :a 0.75d0)) :assert '((p :b 0.5000001d0))))))
      (ok (equal (delta-added d) (sort-facts (list '(high :b) (list 'p :b (rational 0.5000001d0))))))
      (ok (member '(high :a) (delta-removed d) :test #'equal)))
    (ok (check-model p))))
