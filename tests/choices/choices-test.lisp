(in-package #:logic-protocol/choices/tests)

(defun named-rule (name form)
  (parse-rule form :name name))

(defparameter *schedule*
  (list (named-rule "one-slot" '(rule (choice 1 1 (each (:at ?t ?s) (:slot ?s))) :- (:task ?t)))
        (named-rule "one-at-a-time" '(rule :- (:at ?a ?s) (:at ?b ?s) (:who ?a ?w) (:who ?b ?w)
                                      (< ?a ?b)))
        (named-rule "in-order" '(rule :- (:before ?a ?b) (:at ?a ?s) (:at ?b ?r) (>= ?s ?r)))))

(defun schedule-program (&key (slots 3) more)
  (make-program :facts (append '((:task "lint") (:task "test") (:task "ship")
                                 (:who "lint" "ann") (:who "test" "ann") (:who "ship" "bob")
                                 (:before "test" "ship"))
                               (loop for slot from 1 to slots collect (list :slot slot))
                               more)))

(defun names (answer)
  (mapcar (lambda (instance) (rule-name (instance-rule instance))) (answer-core answer)))

(deftest a-solution-breaks-no-rule
  (let* ((program (schedule-program))
         (answer (solve-choices program *schedule*))
         (facts (answer-facts answer)))
    (ok (eq :solution (answer-status answer)))
    (ok (equal '("lint" "ship" "test") (mapcar #'second facts)) "each task once, sorted")
    (flet ((slot (task) (third (find task facts :key #'second :test #'equal))))
      (ok (/= (slot "lint") (slot "test")))
      (ok (< (slot "test") (slot "ship"))))
    (ok (equal facts (answer-facts (solve-choices program *schedule*))) "and the same again")
    (ok (null (logic-protocol:program-facts program :relation :at)) "the program is not written")
    (multiple-value-bind (rule atoms) (answer-support answer (first facts))
      (ok (equal "one-slot" (rule-name rule)))
      (ok (equal (list '(:task "lint") (list :slot (third (first facts)))) atoms)))))

(deftest no-solution-names-the-instances-that-clash
  (let ((answer (solve-choices (schedule-program :slots 1) *schedule*)))
    (ok (eq :none (answer-status answer)))
    (ok (null (answer-facts answer)))
    (ok (or (equal '("one-slot" "one-slot" "one-at-a-time") (names answer))
            (equal '("one-slot" "one-slot" "in-order") (names answer)))
        "two tasks that need a slot, and a rule that keeps them apart")
    (let ((clash (third (answer-core answer))))
      (ok (every #'consp (instance-body clash)))
      (ok (null (instance-atoms clash))))
    (ok (equal '((:at "lint" 1))
               (instance-atoms (find '((:task "lint")) 
                                     (answer-core (solve-choices
                                                   (schedule-program :slots 1)
                                                   (butlast *schedule*)))
                                     :key #'instance-body :test #'equal)))))
  (testing "a task with no slot at all"
    (let ((answer (solve-choices (schedule-program :slots 0) *schedule*)))
      (ok (equal '("one-slot") (names answer))))))

(deftest-parametrize bounds-of-a-choice
    ((low high status count)
     (nil nil :solution nil)
     (2 nil :solution nil)
     (3 3 :solution 3)
     (0 0 :solution 0)
     (4 nil :none nil)
     (nil -1 :none nil)
     (2 1 :none nil))
  (let* ((program (make-program :facts '((:item 1) (:item 2) (:item 3))))
         (answer (solve-choices program
                                `((rule (choice ,low ,high (each (:pick ?i) (:item ?i))))))) )
    (ok (eq status (answer-status answer)))
    (when (eq status :solution)
      (ok (<= (or low 0) (length (answer-facts answer)) (or high 3))))
    (when count
      (ok (= count (length (answer-facts answer)))))))

(deftest a-constraint-may-ask-for-a-choice
  (let ((program (make-program :facts '((:item 1) (:item 2) (:item 3) (:wanted 2)))))
    (flet ((picked (&rest rules)
             (answer-facts (solve-choices program
                                          (cons '(rule (choice nil 1 (each (:pick ?i) (:item ?i))))
                                                rules)))))
      (ok (equal '((:pick 2)) (picked '(rule :- (:wanted ?i) (not (:pick ?i))))))
      (ok (equal '((:pick 3)) (picked '(rule :- (not (:pick 3)))))))))

(deftest a-fact-of-the-program-under-a-chosen-relation-is-true
  (let ((program (make-program :facts '((:item 1) (:item 2) (:pick 7))))
        (rules '((rule (choice 1 1 (each (:pick ?i) (:item ?i))))
                 (rule :- (:pick 7) (:pick 1)))))
    (ok (equal '((:pick 2) (:pick 7)) (answer-facts (solve-choices program rules))))))

(deftest fixed-atoms-are-checked
  (let ((program (schedule-program)))
    (flet ((check (&rest facts)
             (solve-choices program *schedule* :fixed (list (cons :at facts)))))
      (let ((good '((:at "lint" 1) (:at "ship" 3) (:at "test" 2))))
        (ok (eq :solution (answer-status (apply #'check good))))
        (ok (equal good (answer-facts (apply #'check good)))))
      (ok (equal '("in-order") (names (check '(:at "lint" 1) '(:at "ship" 2) '(:at "test" 3)))))
      (ok (equal '("one-slot") (names (check '(:at "lint" 1) '(:at "test" 2))))
          "ship has none")
      (let ((answer (check '(:at "lint" 1) '(:at "ship" 9) '(:at "test" 2))))
        (ok (eq :none (answer-status answer)))
        (ok (equal '((:at "ship" 9)) (answer-unsupported answer)))
        (ok (null (answer-core answer)))))
    (testing "what is not fixed is still chosen"
      (let ((rules '((rule (choice 1 1 (each (:a ?i) (:item ?i))))
                     (rule (choice 1 1 (each (:b ?i) (:item ?i))))
                     (rule :- (:a ?i) (:b ?i))))
            (program (make-program :facts '((:item 1) (:item 2)))))
        (ok (equal '((:a 2) (:b 1))
                   (answer-facts (solve-choices program rules :fixed '((:a (:a 2)))))))))
    (ok (signals (solve-choices program *schedule* :fixed '((:task (:task "x"))))
                 'logic-choice-error))
    (ok (signals (solve-choices program *schedule* :fixed '((:at (:slot 1))))
                 'logic-choice-error))))

(deftest-parametrize what-cannot-be-solved-is-refused
    ((program-rules rules type) :ids ("derives" "choice-reads" "after" "after-after" "aggregate" "kind" "unsafe" "syntax")
     ('((rule (:at ?t 1) :- (:task ?t))) '() 'logic-choice-error)
     ('() '((rule (choice 0 1 (:more ?t)) :- (:at ?t ?s))) 'logic-choice-error)
     ('((rule (:busy ?s) :- (:at ?t ?s))) '((rule :- (:busy ?s))) 'logic-choice-error)
     ('((rule (:busy ?s) :- (:at ?t ?s)) (rule (:free ?s) :- (:slot ?s) (not (:busy ?s))))
      '((rule :- (:free ?s))) 'logic-choice-error)
     ('() '((rule :- (:slot ?s) (aggregate :count 2 (:at ?t ?s)))) 'logic-choice-error)
     ('() '((rule (:p ?s) :- (:slot ?s))) 'logic-choice-error)
     ('() '((rule :- (:slot ?s) (not (:at ?t ?s)))) 'logic-protocol:logic-unsafe-rule)
     ('() '((rule :- 3)) 'logic-protocol:logic-syntax-error))
  (let ((program (make-program :rules program-rules)))
    (ok (signals (check-choices program (append *schedule* rules)) type))
    (ok (signals (solve-choices program (append *schedule* rules)) type))))

(deftest rules-of-the-program-may-read-the-choice-when-nothing-else-does
  (let ((program (make-program :facts '((:task "a") (:slot 1))
                               :rules '((rule (:busy ?s) :- (:at ?t ?s))))))
    (ok (equal '((:at "a" 1)) (answer-facts (solve-choices program *schedule*))))))

;;; Against brute force: colourings of small graphs, some nodes barred from a colour.

(defun colour-rules ()
  (list (named-rule "one-colour" '(rule (choice 1 1 (each (:has ?n ?c) (:colour ?c) (not (:barred ?n ?c))))
                                   :- (:node ?n)))
        (named-rule "edge" '(rule :- (:edge ?a ?b) (:has ?a ?c) (:has ?b ?c)))))

(defun colouring-p (colours edges barred)
  "COLOURS, a list, gives the colour of node 1, 2, ..."
  (and (loop for (nil a b) in edges
             never (= (nth (1- a) colours) (nth (1- b) colours)))
       (loop for (nil node colour) in barred
             never (= colour (nth (1- node) colours)))))

(defun some-colouring-p (nodes colours edges barred)
  (labels ((try (chosen)
             (if (= nodes (length chosen))
                 (colouring-p chosen edges barred)
                 (loop for colour from 1 to colours
                       thereis (try (cons colour chosen))))))
    (try '())))

(deftest random-colourings-agree-with-brute-force
  (let ((state (stable-random 7)) (solved 0) (refuted 0))
    (flet ((chance (percent) (< (funcall state 100) percent)))
      (dotimes (i 60)
        (let* ((nodes 5)
               (colours (+ 2 (funcall state 2)))
               (edges (loop for a from 1 to nodes
                            append (loop for b from (1+ a) to nodes
                                         when (chance 50) collect (list :edge a b))))
               (barred (loop for node from 1 to nodes
                             append (loop for colour from 1 to colours
                                          when (chance 15) collect (list :barred node colour))))
               (facts (append edges barred
                              (loop for node from 1 to nodes collect (list :node node))
                              (loop for colour from 1 to colours collect (list :colour colour))))
               (answer (solve-choices (make-program :facts facts) (colour-rules))))
          (if (some-colouring-p nodes colours edges barred)
              (let ((found (mapcar #'third (answer-facts answer))))
                (incf solved)
                (unless (and (eq :solution (answer-status answer))
                             (= nodes (length found))
                             (colouring-p found edges barred))
                  (fail (format nil "instance ~d: ~s" i answer))))
              (progn
                (incf refuted)
                ;; the core is enough: nothing else is needed for a contradiction
                (unless (and (eq :none (answer-status answer)) (answer-core answer))
                  (fail (format nil "instance ~d: ~s" i answer))))))))
    (ok (< 5 solved))
    (ok (< 5 refuted))))

(defun stable-random (seed)
  "A function of a limit: the same numbers on every Lisp."
  (let ((state seed))
    (lambda (limit)
      (setf state (mod (+ (* state 1103515245) 12345) 2147483648))
      (mod (floor state 65536) limit))))

(deftest a-budget-ends-the-search
  ;; more tasks than slots: a pigeonhole, which takes decisions
  (let ((program (make-program :facts (append (loop for i from 1 to 6 collect (list :task i))
                                              (loop for i from 1 to 5 collect (list :slot i)))))
        (rules '((rule (choice 1 1 (each (:at ?t ?s) (:slot ?s))) :- (:task ?t))
                 (rule :- (:at ?a ?s) (:at ?b ?s) (< ?a ?b)))))
    (ok (eq :budget (answer-status (solve-choices program rules :budget 1))))
    (let ((answer (solve-choices program rules :budget 1000000)))
      (ok (eq :none (answer-status answer)))
      (ok (= (+ 6 (* 5 15)) (length (answer-core answer))) "all of it is needed"))))
