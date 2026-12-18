(in-package #:logic-protocol/tests)

;;; Real numbers (logic-protocol#18): rationals are constants; a float is
;;; read exactly, as (RATIONAL X), by every front function.

(deftest-parametrize real-constants
    ((x constant)
     (1/2 t)
     (-7/3 t)
     (0.5d0 nil)
     (0.5f0 nil))
  (ok (eq (and (logic-constant-p x) t) constant))
  (ok (eq (and (ground-atom-p (list 'p x)) t) constant)))

(deftest-parametrize exact-form-reads-floats
    ((form expected)
     (0.5d0 1/2)
     (0.25f0 1/4)
     (-0.0d0 0)
     (2.0d0 2)
     (0.1d0 3602879701896397/36028797018963968)
     ('(p 0.9d0 "x" :k 3/4 5) '(p 8106479329266893/9007199254740992 "x" :k 3/4 5))
     ('(rule (hi ?x) :- (p ?x ?v) (>= ?v 0.5d0)) '(rule (hi ?x) :- (p ?x ?v) (>= ?v 1/2))))
  (let ((copy (copy-tree form)))
    (ok (equal (exact-form form) expected))
    (ok (equal form copy) "the argument is not modified")))

(deftest exact-form-round-trips-doubles
  (dolist (x '(0.1d0 0.33d0 0.9d0 1d-300 123456.789d0 -2.5d0))
    (multiple-value-bind (mantissa exponent sign) (integer-decode-float x)
      (let* ((exact (exact-form x))
             (scale (expt (float-radix x) exponent)))
        (ok (= exact (* sign mantissa scale)))
        ;; ABCL rounds tiny ratios in FLOAT. Convert the exact significand
        ;; first, then restore the exponent with SCALE-FLOAT.
        (ok (eql (scale-float (float (/ exact scale) x) exponent) x))))))

(deftest-parametrize real-order
    ((a b less)
     (1/2 1 t)
     (1 1/2 nil)
     (-1/2 0 t)
     (3/2 2 t)
     (7/2 3 nil)
     (1/3 1/2 t)
     (7/2 "a" t)
     ("a" 1/2 nil))
  (ok (eq (and (term< a b) t) less)))

(deftest real-builtin-literals
  (ok (builtin-literal-p '(< ?x 1/2)))
  (ok (builtin-literal-p '(>= 3/4 ?x)))
  (ok (not (builtin-literal-p '(< ?x 0.5d0))) "a float is read by the front functions first"))

(deftest front-functions-read-floats-exactly
  (let* ((mock (make-mock))
         (p (make-program :backend mock)))
    (assert-fact p '(p :a 0.5d0))
    (ok (equal (last-call mock :update) '(:update ((p :a 1/2)) ())))
    (retract-fact p '(p :a 0.5d0))
    (ok (equal (last-call mock :update) '(:update () ((p :a 1/2)))))
    (update p :assert '((p :b 0.25f0) (p :b 1/4)))
    (ok (equal (last-call mock :update) '(:update ((p :b 1/4)) ()))
        "a float and its rational are one fact")
    (query p '(and (p ?x ?v) (>= ?v 0.5d0)))
    (ok (equal (last-call mock :query) '(:query ((p ?x ?v) (>= ?v 1/2)))))
    (holds-p p '(p :b 0.25d0) :assume '((p :c 0.75d0)))
    (ok (equal (last-call mock :update) '(:update ((p :c 3/4)) ())) "the assumption, read exactly")
    (ok (equal (program-base-facts p) '((p :b 1/4))) "assume does not write")
    (explain p '(p :b 0.25d0))
    (ok (equal (last-call mock :explain) '(:explain (p :b 1/4))))
    (add-rule p '(rule (hi ?x) :- (p ?x ?v) (> ?v 0.5d0)))
    (ok (equal (last-call mock :add-rules) '(:add-rules ((rule (hi ?x) :- (p ?x ?v) (> ?v 1/2))))))))

(deftest parse-rule-reads-floats-exactly
  (let ((r (parse-rule '(rule (hi ?x) :- (p ?x ?v) (> ?v 0.75d0)))))
    (ok (equal (rule-form r) '(rule (hi ?x) :- (p ?x ?v) (> ?v 3/4))))
    (ok (equal (rule-body r) '((p ?x ?v) (> ?v 3/4))))))

(defun %infinity ()
  #+sbcl sb-ext:double-float-positive-infinity
  #-sbcl nil)

(deftest non-finite-floats-are-refused
  (let ((inf (%infinity)))
    (if (null inf)
        (skip "no portable infinity on this implementation")
        (let ((p (make-program :backend (make-mock))))
          (ok (not (logic-constant-p inf)))
          (ok (signals (assert-fact p (list 'p inf)) 'logic-syntax-error))
          (ok (handler-case (progn (assert-fact p (list 'p inf)) nil)
                (logic-syntax-error (c) (search "infinit" (logic-error-reason c)))))
          (ok (signals (parse-rule `(rule (hi ?x) :- (p ?x ?v) (> ?v ,inf)))
                       'logic-syntax-error))))))
