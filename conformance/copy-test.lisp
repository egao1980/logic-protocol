(in-package #:logic-protocol/conformance)

;;; COPY-PROGRAM (0.8.0): one rule set, many independent fact sets. The copy
;;; has the original's model; writes to one never reach the other; copying
;;; is a read, so many threads may copy one program at once.

(defparameter *copy-rules*
  '((rule (path ?x ?y) :- (edge ?x ?y))
    (rule (path ?x ?z) :- (path ?x ?y) (edge ?y ?z))
    (rule (has-out ?x) :- (edge ?x ?y))
    (rule (lonely ?x) :- (node ?x) (not (has-out ?x)))))

(deftest copy-program-is-independent
  (requiring (:stratified-negation)
    (let* ((p (make-test-program :rules *copy-rules* :facts '((node 1) (node 2) (edge 1 2))))
           (model (model p))
           (c (copy-program p)))
      (ok (equal (model c) model) "the same model")
      (ok (equal (program-base-facts c) (program-base-facts p)))
      (ok (checked c (update c :assert '((edge 2 3)) :budget :unlimited)))
      (ok (equal (model p) model) "the original is unchanged")
      (ok (checked p (update p :retract '((edge 1 2)) :budget :unlimited)))
      (ok (holds-p c '(path 1 3)) "the copy is unchanged")
      (ok (typep (explain c '(path 1 3)) 'proof))
      (ok (check-model c))
      (ok (check-model p)))))

(deftest copy-program-with-facts
  (requiring (:stratified-negation)
    (let* ((rules-only (make-test-program :rules *copy-rules*))
           (sets (loop for k from 1 to 5
                       collect (append (loop for i from 1 to (+ 3 k) collect (list 'node i))
                                       (loop for i from 1 below (+ 3 k) by 2
                                             collect (list 'edge i (1+ i)))))))
      (dolist (facts sets)
        (let ((c (copy-program rules-only :facts facts :budget :unlimited)))
          (ok (equal (model c) (scratch-model c)) "as a program built with the facts")
          (ok (equal (query c '(lonely ?x)) (query rules-only '(lonely ?x) :assume facts))
              "as :assume")
          (ok (check-model c))))
      (ok (null (model rules-only)) "the rules-only program is unchanged"))))

(deftest concurrent-copy-program
  (requiring (:stratified-negation)
    (let* ((rules-only (make-test-program :rules *copy-rules*))
           (results
             (run-threads
              *threads*
              (lambda (i)
                (loop for j below 25
                      for n = (+ 2 (mod (+ i j) 7))
                      for facts = (append (loop for k from 1 to n collect (list 'node k))
                                          (loop for k from 1 below n collect (list 'edge k (1+ k))))
                      count (let ((c (copy-program rules-only :facts facts :budget :unlimited)))
                              (not (and (equal (query c '(lonely ?x)) (list (list (cons '?x n))))
                                        (holds-p c (list 'path 1 n))
                                        (progn (update c :retract (list (list 'edge 1 2))
                                                         :budget :unlimited)
                                               (not (holds-p c (list 'path 1 n))))))))))))
      (ok (all-zero-p results)
          (format nil "~D threads x 25 copies, wrong per thread: ~S" *threads* results))
      (ok (null (model rules-only)) "the shared program is unchanged"))))
