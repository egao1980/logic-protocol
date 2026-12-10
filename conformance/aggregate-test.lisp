(in-package #:logic-protocol/conformance)

;;; Aggregates (0.7.0, logic-protocol#7). Backends without :AGGREGATES skip
;;; everything here but the first test, which checks that the protocol
;;; refuses aggregates for them.

(deftest aggregate-unsupported-without-feature
  (if (member :aggregates (backend-features *logic-backend*))
      (skip "backend has :aggregates")
      (let ((p (make-test-program)))
        (ok (signals (add-rule p '(rule (n ?c) :- (aggregate :count ?c (p ?x))))
                     'logic-unsupported-rule))
        (ok (signals (query p '(aggregate :count ?c (p ?x))) 'logic-unsupported-rule)))))

;;; Calendar-shaped programs. Days are integers; (mod D 7) is the weekday,
;;; 5 and 6 (Saturday, Sunday) the weekend.

(defun weekend-day-p (d) (member (mod d 7) '(5 6)))

(defun calendar-facts (start count &key nominal occupied)
  "(day D) and, on weekends, (weekend D) for COUNT days from START, plus
(nominal D) for NOMINAL and (occupied D) for OCCUPIED."
  (append (loop for d from start below (+ start count)
                collect (list 'day d)
                when (weekend-day-p d) collect (list 'weekend d))
          (mapcar (lambda (d) (list 'nominal d)) nominal)
          (mapcar (lambda (d) (list 'occupied d)) occupied)))

(defparameter *free-rules*
  '((rule (occupied ?d) :- (nominal ?d))
    (rule (free ?d) :- (day ?d) (not (weekend ?d)) (not (occupied ?d)))
    (rule (arrive ?h) :- (nominal ?h) (weekend ?h))))

(defparameter *first-free-rule*
  '(rule (substitute ?h ?t) :- (arrive ?h) (aggregate :min ?t ?d (free ?d) (> ?d ?h)))
  "Non-exclusive: each weekend holiday takes the first free day after it.")

(defparameter *fifo-rules*
  '((rule (prev ?h ?p) :- (arrive ?h) (aggregate :max ?p ?x (arrive ?x) (< ?x ?h)))
    (rule (substitute ?h ?t) :- (arrive ?h) (aggregate :count 0 (arrive ?x) (< ?x ?h))
          (aggregate :min ?t ?d (free ?d) (> ?d ?h)))
    (rule (substitute ?h ?t) :- (prev ?h ?p) (substitute ?p ?q)
          (aggregate :min ?t ?d (free ?d) (> ?d ?h) (> ?d ?q))))
  "Exclusive, first in first out: the k-th weekend holiday (date order)
takes the first free day after it and after the (k-1)-th one's substitute.")

(defun oracle-substitutes (start count nominal occupied &key exclusive)
  "The (substitute H T) facts, computed directly."
  (let* ((end (+ start count))
         (blocked (append nominal occupied))
         (free (loop for d from start below end
                     unless (or (weekend-day-p d) (member d blocked)) collect d))
         (arrivals (sort (remove-if-not (lambda (d) (and (weekend-day-p d) (< -1 (- d start) count)))
                                        (remove-duplicates nominal))
                         #'<))
         (last nil)
         (out '()))
    (dolist (h arrivals (sort-facts out))
      (let* ((after (if (and exclusive last) (max h last) h))
             (tt (find-if (lambda (d) (> d after)) free)))
        (cond (tt (push (list 'substitute h tt) out)
                  (setf last tt))
              (exclusive (return (sort-facts out))))))))

(deftest aggregate-first-free-day
  (requiring (:aggregates :stratified-negation)
    ;; Day 5 is a Saturday, 6 a Sunday; 7 (Monday) is occupied.
    (let* ((facts (calendar-facts 0 21 :nominal '(5 6 12) :occupied '(7)))
           (p (make-test-program :rules (append *free-rules* (list *first-free-rule*))
                                 :facts facts)))
      (ok (equal (program-facts p :relation 'substitute)
                 '((substitute 5 8) (substitute 6 8) (substitute 12 14))))
      (ok (equal (program-facts p :relation 'substitute)
                 (oracle-substitutes 0 21 '(5 6 12) '(7))))
      (let ((proof (explain p '(substitute 6 8))))
        (ok (typep proof 'proof))
        (ok (equal (rule-form (proof-rule proof)) *first-free-rule*))
        (ok (equal (proof-bindings proof) '((?h . 6) (?t . 8))) "locals are not bindings")
        (ok (equal (mapcar #'proof-fact (proof-premises proof)) '((arrive 6))))
        (ok (= 1 (length (proof-aggregates proof))))
        (let ((step (first (proof-aggregates proof))))
          (ok (equal (aggregate-step-literal step)
                     '(aggregate :min 8 ?d (free ?d) (> ?d 6))))
          (ok (eql (aggregate-step-value step) 8))
          (ok (eql (aggregate-step-count step) 9) "free days 8..11 and 14..18")
          (ok (equal (aggregate-step-witnesses step) '(((free 8)))))))
      (ok (check-model p)))))

(deftest aggregate-fifo-across-year-end
  (requiring (:aggregates :stratified-negation)
    ;; A 427-day window (1 December to 31 January a year later). Day 390 is
    ;; a Saturday ("25 December"), 391 Sunday ("26 December"); 392..396
    ;; are occupied; 397 is Saturday "1 January", 398 Sunday. Three
    ;; holidays compete for the free days from 399 (Monday) on.
    (let* ((start 0) (count 427)
           (nominal '(54 55 152 236 390 391 397))
           (occupied '(392 393 394 395 396))
           (p (make-test-program :rules (append *free-rules* *fifo-rules*)
                                 :facts (calendar-facts start count :nominal nominal
                                                                    :occupied occupied))))
      (ok (equal (program-facts p :relation 'substitute)
                 '((substitute 54 56) (substitute 55 57) (substitute 152 154)
                   (substitute 236 238) (substitute 390 399) (substitute 391 400)
                   (substitute 397 401))))
      (ok (equal (program-facts p :relation 'substitute)
                 (oracle-substitutes start count nominal occupied :exclusive t)))
      (let ((proof (explain p '(substitute 397 401))))
        (ok (<= (proof-height proof) 12) "a short proof: one step per competing holiday")
        (let ((step (car (last (proof-aggregates proof)))))
          (ok (equal (aggregate-step-witnesses step) '(((free 401)))))))
      (ok (check-model p)))))

(deftest aggregate-fifo-random-calendars
  (requiring (:aggregates :stratified-negation)
    (dolist (seed '(1 2 3 4))
      (let* ((rng (make-rng seed))
             (count 120)
             (nominal (remove-duplicates (loop repeat 14 collect (funcall rng count))))
             (occupied (remove-duplicates (loop repeat 20 collect (funcall rng count))))
             (facts (calendar-facts 0 count :nominal nominal :occupied occupied)))
        (let ((p (make-test-program :rules (append *free-rules* *fifo-rules*) :facts facts)))
          (ok (equal (program-facts p :relation 'substitute)
                     (oracle-substitutes 0 count nominal occupied :exclusive t))
              (format nil "exclusive, seed ~D" seed))
          (ok (check-model p :why-not nil)))
        (let ((p (make-test-program :rules (append *free-rules* (list *first-free-rule*))
                                    :facts facts)))
          (ok (equal (program-facts p :relation 'substitute)
                     (oracle-substitutes 0 count nominal occupied))
              (format nil "first free, seed ~D" seed)))))))

(defparameter *group-rules*
  '((rule (size ?c ?n) :- (class ?c) (aggregate :count ?n (in ?x ?c)))
    (rule (total ?c ?s) :- (class ?c) (aggregate :sum ?s ?v (in ?x ?c) (cost ?x ?v)))
    (rule (cheapest ?c ?v) :- (class ?c) (aggregate :min ?v ?w (in ?x ?c) (cost ?x ?w)))
    (rule (dearest ?c ?v) :- (class ?c) (aggregate :max ?v ?w (in ?x ?c) (cost ?x ?w)))))

(deftest aggregate-group-by-and-empty-groups
  (requiring (:aggregates)
    (let ((p (make-test-program
              :rules *group-rules*
              :facts '((class :a) (class :b) (class :empty)
                       (in 1 :a) (in 2 :a) (in 3 :a) (in 4 :b)
                       (cost 1 5) (cost 2 5) (cost 3 1/2) (cost 4 "n/a")))))
      (testing "count: distinct solutions; an empty group counts 0"
        (ok (equal (program-facts p :relation 'size)
                   '((size :a 3) (size :b 1) (size :empty 0)))))
      (testing "sum: over distinct solutions, so two equal costs both count; non-rationals skipped"
        (ok (equal (program-facts p :relation 'total)
                   '((total :a 21/2) (total :b 0) (total :empty 0)))))
      (testing "min / max by TERM<; an empty group derives nothing"
        (ok (equal (program-facts p :relation 'cheapest)
                   '((cheapest :a 1/2) (cheapest :b "n/a"))))
        (ok (equal (program-facts p :relation 'dearest)
                   '((dearest :a 5) (dearest :b "n/a")))))
      (let ((step (first (proof-aggregates (explain p '(total :a 21/2))))))
        (ok (eql (aggregate-step-count step) 3))
        (ok (equal (aggregate-step-witnesses step)
                   '(((in 1 :a) (cost 1 5)) ((in 2 :a) (cost 2 5)) ((in 3 :a) (cost 3 1/2))))))
      (let ((step (first (proof-aggregates (explain p '(dearest :a 5))))))
        (ok (equal (aggregate-step-witnesses step)
                   '(((in 1 :a) (cost 1 5)) ((in 2 :a) (cost 2 5))))
            "every solution at the maximum"))
      (ok (check-model p)))))

(deftest aggregate-witnesses-are-bounded
  (requiring (:aggregates)
    (let* ((n 50)
           (p (make-test-program
               :rules '((rule (many ?n) :- (aggregate :count ?n (item ?x))))
               :facts (loop for i from 1 to n collect (list 'item i)))))
      (ok (equal (program-facts p :relation 'many) `((many ,n))))
      (let ((step (first (proof-aggregates (explain p `(many ,n))))))
        (ok (eql (aggregate-step-count step) n))
        (ok (= (length (aggregate-step-witnesses step)) +aggregate-witness-limit+))
        (ok (equal (first (aggregate-step-witnesses step)) '((item 1)))))
      (ok (check-model p)))))

(deftest aggregate-result-bound-or-constant
  (requiring (:aggregates :stratified-negation)
    (let ((p (make-test-program
              :rules '((rule (lonely ?x) :- (node ?x) (aggregate :count 0 (edge ?x ?y)))
                       (rule (hub ?x) :- (node ?x) (degree ?x ?n)
                             (aggregate :max ?n ?m (degree ?y ?m))))
              :facts '((node 1) (node 2) (node 3) (edge 1 2) (edge 1 3) (edge 2 3)
                       (degree 1 2) (degree 2 1) (degree 3 0)))))
      (ok (equal (program-facts p :relation 'lonely) '((lonely 3))))
      (ok (equal (program-facts p :relation 'hub) '((hub 1))))
      (ok (check-model p)))))

(deftest aggregate-query-patterns
  (requiring (:aggregates :stratified-negation)
    (let ((p (make-test-program
              :rules *free-rules*
              :facts (calendar-facts 0 14 :nominal '(5) :occupied '(7)))))
      (ok (equal (query p '(aggregate :count ?n (free ?d))) (quote (((?n . 9))))))
      (ok (equal (query p '(and (arrive ?h) (aggregate :min ?t ?d (free ?d) (> ?d ?h))))
                 '(((?h . 5) (?t . 8)))))
      (ok (holds-p p '(aggregate :count 0 (free 7))))
      (ok (not (holds-p p '(aggregate :min ?t ?d (free ?d) (> ?d 100))))))))

(deftest aggregate-incremental-updates
  (requiring (:aggregates :stratified-negation)
    (let ((p (make-test-program
              :rules (append *free-rules* *fifo-rules*)
              :facts (calendar-facts 0 60 :nominal '(5 6 12) :occupied '(7)))))
      (ok (equal (program-facts p :relation 'substitute)
                 '((substitute 5 8) (substitute 6 9) (substitute 12 14))))
      (testing "occupying the substitute day moves every later one"
        (checked p (assert-fact p '(occupied 8)))
        (ok (equal (program-facts p :relation 'substitute)
                   '((substitute 5 9) (substitute 6 10) (substitute 12 14)))))
      (testing "a new arrival before the others reorders the queue"
        (checked p (update p :assert (quote ((day -1) (weekend -1) (nominal -1)))
                             :retract (quote ((occupied 8)))))
        (ok (equal (program-facts p :relation 'substitute)
                   (oracle-substitutes -1 61 '(-1 5 6 12) '(7) :exclusive t))))
      (testing "retracting a holiday"
        (checked p (retract-fact p '(nominal 5)))
        (ok (equal (program-facts p :relation 'substitute)
                   (oracle-substitutes -1 61 '(-1 6 12) '(7) :exclusive t))))
      (testing "the empty group: no free day left after the last holiday"
        (checked p (update p :assert (loop for d from 13 below 60 collect (list 'occupied d))))
        (ok (null (remove-if-not (lambda (f) (eql (second f) 12))
                                 (program-facts p :relation 'substitute)))))
      (ok (equal (model p) (scratch-model p))))))

(deftest aggregate-assume
  (requiring (:aggregates :stratified-negation)
    (let ((p (make-test-program
              :rules (append *free-rules* (list *first-free-rule*))
              :facts (calendar-facts 0 21 :nominal '(5)))))
      (ok (holds-p p '(substitute 5 7)))
      (ok (holds-p p '(substitute 5 8) :assume '((occupied 7))))
      (ok (not (holds-p p '(substitute 5 7) :assume '((occupied 7)))))
      (ok (holds-p p '(substitute 5 7)) "the program is unchanged"))))

(deftest aggregate-why-not
  (requiring (:aggregates :stratified-negation)
    (let* ((p (make-test-program
               :rules (append *free-rules* (list *first-free-rule*))
               :facts (calendar-facts 0 7 :nominal '(5))))
           (w (explain p '(substitute 5 7))))
      (ok (typep w 'why-not))
      (let ((reason (first (why-not-reasons w))))
        (ok (eql (reason-index reason) 1) "no free day after the holiday")
        (ok (equal (reason-literal reason) '(aggregate :min 7 ?d (free ?d) (> ?d 5)))))
      (ok (check-model p :why-not '((substitute 5 7) (substitute 5 6)))))))

(deftest aggregate-through-recursion-is-refused
  (requiring (:aggregates)
    (let ((p (make-test-program)))
      (let ((c (handler-case
                   (progn (add-rules p '((rule (p ?x) :- (e ?x))
                                         (rule (n ?c) :- (aggregate :count ?c (p ?x)))
                                         (rule (p ?c) :- (n ?c))))
                          nil)
                 (logic-unstratifiable (c) c))))
        (ok (typep c 'logic-aggregate-cycle))
        (ok (equal (logic-error-cycle c) '(n p))))
      (ok (null (program-rules p))))))
