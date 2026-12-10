(in-package #:logic-protocol/tests)

;;; Aggregates (0.7.0, logic-protocol#7): syntax, variables, safety,
;;; stratification, the :AGGREGATES feature. Evaluation is in the
;;; conformance suite (aggregate-test there).

(defparameter *substitute-rule*
  '(rule (substitute ?h ?t) :- (arrive ?h) (aggregate :min ?t ?d (free ?d) (> ?d ?h))))

(defun aggregate-mock ()
  (make-mock :features '(:stratified-negation :time-step :aggregates)))

(deftest aggregate-literals-parse
  (let ((r (parse-rule *substitute-rule*)))
    (ok (eq (rule-kind r) :normal))
    (let ((agg (second (rule-body r))))
      (ok (aggregate-literal-p agg))
      (ok (eq (aggregate-operator agg) :min))
      (ok (eq (aggregate-result agg) '?t))
      (ok (eq (aggregate-term agg) '?d))
      (ok (equal (aggregate-body agg) '((free ?d) (> ?d ?h))))))
  (let ((agg '(aggregate :count ?n (p ?x) (not (q ?x)))))
    (ok (aggregate-literal-p agg))
    (ok (eq (aggregate-operator agg) :count))
    (ok (null (aggregate-term agg)))
    (ok (equal (aggregate-body agg) '((p ?x) (not (q ?x))))))
  (testing "operator and AGGREGATE by symbol name, any package"
    (ok (aggregate-literal-p (list (intern "AGGREGATE" :keyword) 'max '?m '?x '(p ?x))))
    (ok (eq (aggregate-operator '(aggregate sum ?s ?x (p ?x))) :sum)))
  (testing "constant result and term"
    (ok (aggregate-literal-p '(aggregate :count 0 (p ?x))))
    (ok (aggregate-literal-p '(aggregate :sum ?s 1 (p ?x))))))

(deftest-parametrize malformed-aggregates
    ((form expected)
     ('(rule (h ?n) :- (d ?y) (aggregate :avg ?n ?x (p ?x))) "aggregate operator")
     ('(rule (h ?n) :- (d ?y) (aggregate :count ?n)) "at least one literal")
     ('(rule (h ?n) :- (d ?y) (aggregate :min ?n ?x)) "at least one literal")
     ('(rule (h ?n) :- (d ?y) (aggregate :count ?n (p ?n))) "must not occur inside")
     ('(rule (h ?n) :- (d ?y) (aggregate :count ?n (aggregate :count ?m (p ?x)))) "do not nest")
     ('(rule (h ?y) :- (d ?y) (not (aggregate :count 0 (p ?y)))) "cannot be negated")
     ('(rule (h ?n) :- (d ?y) (aggregate :count ?n (p (f ?x)))) "not a literal")
     ('(rule (h ?n) :- (d ?y) (aggregate :min ?n (f ?x) (p ?x))) "not a term")
     ((quote (rule (h ?n) :- (d ?y) (aggregate :count ?n (p ?x) . 3))) "proper list"))
  (let ((reason (syntax-reason (lambda () (parse-rule form)))))
    (ok (and reason (search expected reason) t) reason)))

(deftest aggregate-is-reserved
  (ok (member "AGGREGATE" +reserved-relation-names+ :test #'string=))
  (ok (not (logic-atom-p '(aggregate 1 2))))
  (let ((p (make-program :backend (aggregate-mock))))
    (ok (signals (assert-fact p '(aggregate 1)) 'logic-syntax-error))))

(deftest aggregate-group-and-local-variables
  (let* ((r (parse-rule *substitute-rule*))
         (agg (second (rule-body r))))
    (ok (equal (aggregate-group-variables agg r) '(?h)))
    (ok (equal (aggregate-local-variables agg r) '(?d)))
    (ok (equal (rule-variables r) '(?h ?t))))
  (testing "a variable of the head is a group variable"
    (let* ((r (parse-rule '(rule (cnt ?c ?n) :- (class ?c) (aggregate :count ?n (in ?x ?c)))))
           (agg (second (rule-body r))))
      (ok (equal (aggregate-group-variables agg r) '(?c)))
      (ok (equal (aggregate-local-variables agg r) '(?x)))
      (ok (equal (rule-variables r) '(?c ?n)))))
  (testing "patterns"
    (let* ((body '((class ?c) (aggregate :count ?n (in ?x ?c))))
           (agg (second body)))
      (ok (equal (aggregate-local-variables agg body) '(?x)))
      (ok (equal (rule-variables body) '(?c ?n))))))

(deftest aggregate-safety
  (ok (null (rule-unsafe-variables (parse-rule *substitute-rule*))))
  (testing "the result binds, like ="
    (ok (null (rule-unsafe-variables
               (parse-rule '(rule (many) :- (aggregate :count ?n (p ?x)) (> ?n 3))))))
    (ok (null (rule-unsafe-variables
               (parse-rule '(rule (top ?x) :- (aggregate :max ?m ?y (score ?y)) (score ?x) (= ?x ?m)))))))
  (testing "a group variable must be bound outside (the result then is not)"
    (ok (equal (rule-unsafe-variables
                (parse-rule '(rule (cnt ?c ?n) :- (aggregate :count ?n (in ?x ?c)))))
               '(?c ?n))))
  (testing "a local must be bound inside"
    (ok (equal (rule-unsafe-variables
                (parse-rule '(rule (h ?n) :- (d ?y) (aggregate :count ?n (p ?y) (> ?z 1)))))
               '(?z))))
  (testing "two aggregates sharing a name share the variable"
    (ok (equal (rule-unsafe-variables
                (parse-rule '(rule (h ?a ?b) :- (aggregate :count ?a (p ?x))
                              (aggregate :count ?b (q ?x)))))
               '(?a ?b ?x))))
  (testing "unsafe patterns"
    (let ((p (make-program :backend (aggregate-mock))))
      (ok (signals (query p '(and (aggregate :count ?n (in ?x ?c)) (> ?c 1))) 'logic-unsafe-rule))
      (ok (null (query p '(aggregate :count ?n (in ?x 1))))))))

(deftest aggregate-stratification
  (testing "aggregated relations are in a strictly lower stratum"
    (ok (equal (stratify (rules '(rule (free ?d) :- (day ?d) (not (busy ?d)))
                                *substitute-rule*))
               '((arrive busy day) (free) (substitute)))))
  (testing "recursion through an outer atom is fine"
    (ok (stratify (rules '(rule (sub ?h ?t) :- (prev ?h ?p) (sub ?p ?q)
                           (aggregate :min ?t ?d (free ?d) (> ?d ?q)))))))
  (testing "aggregating through recursion"
    (let ((rs (rules '(rule (p ?x) :- (e ?x))
                     '(rule (n ?c) :- (aggregate :count ?c (p ?x)))
                     '(rule (p ?c) :- (n ?c)))))
      (ok (signals (stratify rs) 'logic-aggregate-cycle))
      (let ((c (handler-case (stratify rs) (logic-unstratifiable (c) c))))
        (ok (typep c 'logic-aggregate-cycle))
        (ok (equal (logic-error-cycle c) '(n p)))
        (ok (eq (logic-error-rule c) (second rs)))
        (ok (search "aggregates through recursion" (princ-to-string c))))))
  (testing "a negation cycle stays a plain LOGIC-UNSTRATIFIABLE"
    (let ((c (handler-case (stratify (rules '(rule (p ?x) :- (d ?x) (not (p ?x)))))
               (logic-unstratifiable (c) c))))
      (ok (not (typep c 'logic-aggregate-cycle))))))

(deftest aggregates-need-the-feature
  (let* ((mock (make-mock))
         (p (make-program :backend mock)))
    (let ((c (handler-case (progn (add-rule p *substitute-rule*) nil)
               (logic-unsupported-rule (c) c))))
      (ok c)
      (ok (eq (logic-error-feature c) :aggregates)))
    (ok (signals (query p '(aggregate :count ?n (p ?x))) 'logic-unsupported-rule)))
  (let* ((mock (aggregate-mock))
         (p (make-program :backend mock)))
    (ok (add-rule p *substitute-rule*))
    (ok (= 1 (length (program-rules p))))))

(deftest aggregate-cycle-in-add-rules
  (let* ((p (make-program :backend (aggregate-mock)))
         (seen nil))
    (handler-bind ((logic-aggregate-cycle (lambda (c)
                                            (setf seen (logic-error-cycle c))
                                            (drop-rule c))))
      (add-rules p '((rule (p ?x) :- (e ?x))
                     (rule (n ?c) :- (aggregate :count ?c (p ?x)))
                     (rule (p ?c) :- (n ?c)))))
    (ok (equal seen '(n p)))
    (ok (= 2 (length (program-rules p))))))

(deftest aggregate-query-answers-leave-locals-out
  (let* ((mock (make-mock :features '(:stratified-negation :aggregates)
                          :answers '(((?n . 2) (?x . :junk)))))
         (p (make-program :backend mock)))
    (ok (equal (query p '(aggregate :count ?n (p ?x))) '(((?n . 2)))))))

(deftest truncate-proof-keeps-aggregates
  (let* ((step (make-instance 'aggregate-step :literal '(aggregate :count 1 (p ?x))
                                              :value 1 :count 1 :witnesses '(((p 1)))))
         (leaf (make-instance 'proof :fact '(p 1)))
         (mid (make-instance 'proof :fact '(q 1) :rule (parse-rule '(rule (q ?x) :- (p ?x)))
                                    :premises (list leaf)))
         (root (make-instance 'proof :fact '(h) :rule (parse-rule '(rule (h) :- (q ?x)))
                                     :premises (list mid) :aggregates (list step)))
         (cut (truncate-proof root 1)))
    (ok (equal (proof-aggregates cut) (list step)))
    (ok (proof-truncated-p (first (proof-premises cut))))))
