(in-package #:logic-protocol/tests)

(defun base (fact) (make-instance 'proof :fact fact))

(deftest proof-model
  (let* ((r1 (parse-rule '(rule (path ?x ?y) :- (edge ?x ?y))))
         (r2 (parse-rule '(rule (path ?x ?z) :- (edge ?x ?y) (path ?y ?z))))
         (p23 (make-instance 'proof :fact '(path 2 3) :rule r1
                                    :premises (list (base '(edge 2 3)))
                                    :bindings '((?x . 2) (?y . 3))))
         (p13 (make-instance 'proof :fact '(path 1 3) :rule r2
                                    :premises (list (base '(edge 1 2)) p23)
                                    :bindings '((?x . 1) (?z . 3) (?y . 2)))))
    (ok (proof-base-p (base '(edge 1 2))))
    (ok (not (proof-base-p p13)))
    (ok (= (proof-height (base '(edge 1 2))) 0))
    (ok (= (proof-height p23) 1))
    (ok (= (proof-height p13) 2))
    (ok (equal (proof-base-facts p13) '((edge 1 2) (edge 2 3))))
    (ok (equal (proof-base-facts (base '(edge 1 2))) '((edge 1 2))))
    (let ((twice (make-instance 'proof :fact '(both 1) :rule r1
                                       :premises (list (base '(z 1)) (base '(a 1)) (base '(z 1))))))
      (ok (equal (proof-base-facts twice) '((a 1) (z 1)))))))

(deftest delta-model
  (let ((d (make-delta :added '((value :email "a") (valid :email))
                       :removed '((enabled :submit) (valid :phone)))))
    (ok (not (delta-empty-p d)))
    (ok (equal (delta-relations d) '(enabled valid value))))
  (ok (delta-empty-p (make-delta)))
  (ok (null (delta-relations (make-delta)))))

;;; Summaries and truncation (#8)

(defun chain-proof (n)
  "A proof of (path 0 N) through a chain of N edges, right-recursive, as
EXPLAIN gives it: height N."
  (let ((r1 (parse-rule '(rule (path ?x ?y) :- (edge ?x ?y))))
        (r2 (parse-rule '(rule (path ?x ?z) :- (edge ?x ?y) (path ?y ?z)))))
    (let ((proof (make-instance 'proof :fact (list 'path (1- n) n) :rule r1
                                       :premises (list (base (list 'edge (1- n) n))))))
      (loop for i from (- n 2) downto 0
            do (setf proof (make-instance 'proof :fact (list 'path i n) :rule r2
                                                 :premises (list (base (list 'edge i (1+ i)))
                                                                 proof))))
      (values proof r1 r2))))

(deftest proof-rules-and-height
  (multiple-value-bind (proof r1 r2) (chain-proof 300)
    (ok (= (proof-height proof) 300))
    (ok (equal (proof-rules proof) (list r2 r1)) "distinct rules, root's first")
    (ok (= (length (proof-base-facts proof)) 300))
    (ok (null (proof-rules (base '(edge 1 2)))))))

(deftest proof-summaries-share-nodes
  ;; A DAG with heavy sharing: node k uses node k-1 twice. A tree walk is
  ;; 2^40 steps; the summaries walk the 41 distinct nodes.
  (let* ((r (parse-rule '(rule (d ?x) :- (d ?y) (d ?y) (s ?y ?x))))
         (proof (base '(d 0))))
    (loop for k from 1 to 40
          do (setf proof (make-instance 'proof :fact (list 'd k) :rule r
                                               :premises (list proof proof))))
    (ok (= (proof-height proof) 40))
    (ok (equal (proof-base-facts proof) '((d 0))))
    (ok (equal (proof-rules proof) (list r)))))

(deftest truncate-proof-cuts-at-depth
  (let ((proof (chain-proof 300)))
    (let ((cut (truncate-proof proof 3)))
      (ok (= (proof-height cut) 4) "3 levels kept, then a truncated node of height 1")
      (ok (equal (proof-fact cut) '(path 0 300)))
      (let ((node (second (proof-premises (second (proof-premises
                                                     (second (proof-premises cut))))))))
        (ok (equal (proof-fact node) '(path 3 300)))
        (ok (proof-truncated-p node))
        (ok (null (proof-premises node)))
        (ok (proof-rule node) "the rule is kept"))
      (ok (not (proof-truncated-p cut)))
      (ok (equal (proof-rules cut) (list (first (proof-rules proof))))
          "the rules of the kept nodes, truncated ones included"))
    (ok (eq (truncate-proof proof 300) proof) "deep enough: the proof itself")
    (ok (proof-truncated-p (truncate-proof proof 0)))
    (ok (= (proof-height proof) 300) "the original is unchanged")
    (ok (signals (truncate-proof proof -1) 'type-error))))
