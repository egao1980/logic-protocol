(in-package #:logic-protocol/tests)

(deftest parse-normal-rule
  (let* ((form '(rule (path ?x ?z) :- (edge ?x ?y) (path ?y ?z)))
         (r (parse-rule form)))
    (ok (typep r 'rule))
    (ok (eq (rule-kind r) :normal))
    (ok (equal (rule-head r) '(path ?x ?z)))
    (ok (equal (rule-body r) '((edge ?x ?y) (path ?y ?z))))
    (ok (equal (rule-head-atoms r) '((path ?x ?z))))
    (ok (eq (rule-form r) form))
    (ok (null (rule-name r)))
    (ok (null (rule-properties r)))
    (ok (null (rule-choice-bounds r)))))

(deftest rule-macro-is-parse-rule
  (let ((r (rule (enabled :submit) :- (valid :email) (checked :terms))))
    (ok (typep r 'rule))
    (ok (equal (rule-form r) '(rule (enabled :submit) :- (valid :email) (checked :terms))))
    (ok (equal (rule-body r) '((valid :email) (checked :terms))))))

(deftest parse-name-and-properties
  (let ((r (parse-rule '(rule (permitted) :- (action "read"))
                       :name "r1" :properties '(:effect :permit))))
    (ok (equal (rule-name r) "r1"))
    (ok (equal (rule-properties r) '(:effect :permit)))))

(deftest parse-empty-body
  (dolist (form '((rule (enabled :help)) (rule (enabled :help) :-)))
    (let ((r (parse-rule form)))
      (ok (eq (rule-kind r) :normal))
      (ok (equal (rule-head r) '(enabled :help)))
      (ok (null (rule-body r))))))

(deftest parse-negation-and-builtins
  (let ((r (parse-rule '(rule (ok ?x) :- (item ?x) (not (bad ?x)) (< ?x 10)
                         (not (glob "tmp*" ?x)) (= ?y ?x) (prefix "a" ?x)))))
    (ok (eq (rule-kind r) :normal))
    (ok (= (length (rule-body r)) 6))))

(deftest parse-next-rule
  (let ((r (parse-rule '(rule (next (state ?s2)) :- (state ?s1) (event ?e) (step ?s1 ?e ?s2)))))
    (ok (eq (rule-kind r) :next))
    (ok (equal (rule-head r) '(state ?s2)))
    (ok (equal (rule-head-atoms r) '((state ?s2))))))

(deftest parse-constraint
  (let ((r (parse-rule '(rule :- (color ?n ?c) (color ?m ?c) (edge ?n ?m)))))
    (ok (eq (rule-kind r) :constraint))
    (ok (null (rule-head r)))
    (ok (null (rule-head-atoms r)))
    (ok (= (length (rule-body r)) 3))))

(deftest parse-choice
  (let ((r (parse-rule '(rule (choice 1 1 (color ?n :red) (color ?n :green)) :- (node ?n)))))
    (ok (eq (rule-kind r) :choice))
    (ok (equal (rule-head r) '((color ?n :red) (color ?n :green))))
    (ok (equal (rule-head-atoms r) '((color ?n :red) (color ?n :green))))
    (ok (equal (rule-choice-bounds r) '(1 . 1))))
  (let ((r (parse-rule '(rule (choice nil 2 (pick ?x)) :- (item ?x)))))
    (ok (equal (rule-choice-bounds r) '(nil . 2)))))

(deftest parse-choice-elements
  (let ((r (parse-rule '(rule (choice 1 1 (each (at ?t ?s) (slot ?s) (not (closed ?s)))
                                      (at ?t :later))
                         :- (task ?t)))))
    (ok (eq :choice (rule-kind r)))
    (ok (equal '((at ?t ?s) (at ?t :later)) (rule-head-atoms r)))
    (ok (equal '(((at ?t ?s) (slot ?s) (not (closed ?s))) ((at ?t :later)))
               (rule-choice-elements r)))
    (ok (null (rule-unsafe-variables r)) "an element binds its own variables")
    (ok (equal '((closed slot task) (at))
               (mapcar (lambda (stratum) (sort (copy-list stratum) #'string<))
                       (stratify (list r))))
        "a choice rests on the conditions of its elements"))
  (ok (equal '(?s) (rule-unsafe-variables
                    (parse-rule '(rule (choice 1 1 (each (at ?t ?s) (task ?t))) :- (task ?t))))))
  (ok (equal '(?s) (rule-unsafe-variables
                    (parse-rule '(rule (choice 1 1 (each (at ?t ?s) (slot ?s)) (by ?s)) :- (task ?t)))))
      "what one element binds another does not have")
  (ok (null (rule-choice-elements (parse-rule '(rule (p ?x) :- (q ?x)))))))

(deftest parse-by-symbol-name
  ;; Data read into another package (L1 loads settings): RULE, NOT, NEXT and
  ;; the built-ins are recognised by name.
  (let* ((rule-sym (intern "RULE" :keyword))
         (not-sym (intern "NOT" :keyword))
         (r (parse-rule (list rule-sym '(:p ?x) :- '(:q ?x) (list not-sym '(:r ?x))))))
    (ok (eq (rule-kind r) :normal))
    (ok (equal (rule-head r) '(:p ?x)))))

(deftest-parametrize parse-syntax-errors
    ((form)
     ('(rule))
     ('(rule 3))
     ('(rules (p 1)))
     ('(rule (p (f 1)) :- (q 1)))
     ('(rule (p 1) (q 1)))
     ('(rule (p 1) :- (q (f))))
     ('(rule (p 1) :- 3))
     ('(rule (p 1) :- (q 1) . 3))
     ('(rule (p ?x) :- (next (q ?x))))
     ('(rule (not (p 1)) :- (q 1)))
     ('(rule (glob "a" "b")))
     ('(rule (?r 1) :- (q 1)))
     ('(rule :-))
     ('(rule (choice 1 2) :- (q 1)))
     ('(rule (choice "x" 2 (p 1)) :- (q 1)))
     ('(rule (choice 1 1 (each (p 1))) :- (q 1)))
     ('(rule (choice 1 1 (each (p ?x) 3)) :- (q 1)))
     ('(rule (choice 1 1 (each (p ?x) (aggregate :count ?x (q ?y)))) :- (q 1)))
     ('(rule (p ?x) :- (not (not (q ?x)))))
     ('(rule (p 1) :- (< 1)))
     ('(rule (p 1) :- (choice 1 1 (q 1))))
     ('(rule (next (p 1) (q 1)) :- (r 1)))
     ("(rule (p 1))"))
  (ok (signals (parse-rule form) 'logic-syntax-error))
  (ok (handler-case (progn (parse-rule form) nil)
        (logic-syntax-error (c)
          (and (eq (logic-error-form c) form)
               (stringp (logic-error-reason c))
               (plusp (length (logic-error-reason c))))))))

;;; Reserved relation names (#9)

(defun syntax-reason (thunk)
  "The REASON of the LOGIC-SYNTAX-ERROR THUNK signals, or NIL."
  (handler-case (progn (funcall thunk) nil)
    (logic-syntax-error (c) (logic-error-reason c))))

(defun names-reserved-p (reason name)
  (and reason (search (format nil "~A is a reserved name" name) reason) t))

(deftest reserved-relation-names-are-listed
  (ok (subsetp '("NEXT" "CHOICE" "WEAK" "NOT" "AND" "RULE" "GLOB" "PREFIX" "=")
               +reserved-relation-names+ :test #'string=))
  (ok (every (lambda (name) (not (logic-atom-p (list (intern name :keyword) 1))))
             +reserved-relation-names+)))

(deftest reserved-name-in-body-is-named
  (let ((reason (syntax-reason
                 (lambda () (parse-rule '(rule (q-in ?p ?e) :- (q-out ?p ?d) (next ?d ?e)))))))
    (ok (names-reserved-p reason "NEXT"))
    (ok (search "time-step heads" reason))
    (ok (search "(NEXT ?D ?E) is not a body literal" reason) "the old message stays in front"))
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (p ?x) :- (q ?x) (not (choice ?x))))))
                        "CHOICE"))
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (p ?x) :- (q ?x) (weak ?x)))))
                        "WEAK"))
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (p ?x) :- (q ?x) (glob ?x)))))
                        "GLOB")))

(deftest reserved-name-in-head-is-named
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (next ?d ?e) :- (day ?d ?e)))))
                        "NEXT"))
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (choice ?x) :- (day ?x)))))
                        "CHOICE"))
  (ok (names-reserved-p (syntax-reason (lambda () (parse-rule '(rule (and ?x) :- (day ?x)))))
                        "AND")))

(defun %reserved-free-reason ()
  (let ((reason (syntax-reason (lambda () (parse-rule '(rule (p ?x) :- (q (f ?x))))))))
    (and reason (search "reserved" reason))))

(deftest reserved-name-in-fact-or-pattern-is-named
  (let ((p (mock-program)))
    (ok (names-reserved-p (syntax-reason (lambda () (update p :assert '((next 1 2))))) "NEXT"))
    (ok (names-reserved-p (syntax-reason (lambda () (query p '(next ?a ?b))))
                          "NEXT"))
    (ok (names-reserved-p (syntax-reason (lambda () (query p '(and (day ?a) (next ?a ?b)))))
                          "NEXT"))
    (ok (names-reserved-p (syntax-reason (lambda () (explain p '(next 1 2)))) "NEXT"))
    (ok (null (%reserved-free-reason)) "a reason without a reserved name has no hint")))
