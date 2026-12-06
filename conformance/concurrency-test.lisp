(in-package #:logic-protocol/conformance)

;;; Reads from many threads at once (program.lisp, "Threads"): one program
;;; built once, then only read. Each thread queries with its own :ASSUME
;;; facts and must see only those (policy-protocol#2: a cached policy
;;; evaluated from every request thread).

(defparameter *threads* 8)
(defparameter *calls-per-thread* 200)

(defparameter *requests*
  '(("bash" "git status" () :permit)
    ("bash" "git push origin main" () :forbid)
    ("bash" "rm -rf /" () :no-decision)
    ("read" "src/a.lisp" () :permit)
    ("read" ".env" () :forbid)
    ("write" "x" () :no-decision)
    ("bash" "git status" ((mode :plan)) :forbid)
    ("bash" "git status" ((mode :plan) (sandbox :confined)) :permit)))

(defun run-threads (n fn)
  "Call FN with 0..N-1, each in its own thread; a list of what each returned,
or of the error it signalled."
  (let* ((results (make-array n :initial-element nil))
         (threads (loop for i below n
                        collect (let ((i i))
                                  (bt:make-thread
                                   (lambda ()
                                     (setf (aref results i)
                                           (handler-case (funcall fn i)
                                             (error (e) e))))
                                   :name (format nil "logic-conformance-~D" i))))))
    (mapc #'bt:join-thread threads)
    (coerce results 'list)))

(defun all-zero-p (results)
  (every (lambda (r) (eql r 0)) results))

(deftest concurrent-assume-policy
  (requiring (:stratified-negation)
    (let* ((p (policy))
           (model (model p))
           (results
             (run-threads
              *threads*
              (lambda (i)
                (loop for j below *calls-per-thread*
                      for (action resource context effect)
                        = (nth (mod (+ i j) (length *requests*)) *requests*)
                      count (not (and (eq (decide p action resource context) effect)
                                      (typep (explain p (list 'decision effect)
                                                      :assume (request-facts action resource
                                                                             context))
                                             'proof)
                                      (holds-p p '(decision :no-decision))
                                      (not (holds-p p '(action ?a))))))))))
      (ok (all-zero-p results)
          (format nil "~D threads x ~D requests, wrong answers per thread: ~S"
                  *threads* *calls-per-thread* results))
      (ok (equal (model p) model) "the program is unchanged")
      (ok (equal (program-base-facts p) (sort-facts *policy-data*))))))

(deftest concurrent-assume-recursion
  ;; Each thread assumes a different edge; the closure under it differs per
  ;; thread, and the shared program's closure never changes.
  (let* ((p (make-test-program :rules (getf *closure-rules* :right)
                               :facts '((edge 1 2) (edge 2 3) (edge 3 4))))
         (model (model p))
         (results
           (run-threads
            *threads*
            (lambda (i)
              (let* ((node (+ 100 i))
                     (assume (list (list 'edge 4 node)))
                     (expected (list (list (cons '?y 2)) (list (cons '?y 3))
                                     (list (cons '?y 4)) (list (cons '?y node)))))
                (loop repeat *calls-per-thread*
                      count (not (and (equal (query p '(path 1 ?y) :assume assume) expected)
                                      (= 4 (proof-height (explain p (list 'path 1 node)
                                                                  :assume assume)))
                                      (equal (query p '(path 1 ?y))
                                             (butlast expected))))))))))
    (ok (all-zero-p results)
        (format nil "~D threads x ~D queries, wrong answers per thread: ~S"
                *threads* *calls-per-thread* results))
    (ok (equal (model p) model) "the program is unchanged")))
