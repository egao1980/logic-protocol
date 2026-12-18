(in-package #:logic-protocol/tests)

;;; Reads from many threads at once (policy-protocol#2): QUERY, HOLDS-P and
;;; EXPLAIN with :ASSUME never write the program, so threads that assume
;;; different facts on one program do not see each other's.

(defparameter *threads* 8)
(defparameter *calls-per-thread* 200)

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
                                   :name (format nil "logic-test-~D" i))))))
    (mapc #'bt:join-thread threads)
    (coerce results 'list)))

(deftest assume-is-thread-safe
  (let* ((p (eval-mock-program :facts '((base 1) (base 2))))
         (results
           (run-threads
            *threads*
            (lambda (i)
              (loop for j below *calls-per-thread*
                    count (not (and (equal (query p '(a ?x ?y) :assume (list (list 'a i j)))
                                           (list (list (cons '?x i) (cons '?y j))))
                                    (typep (explain p (list 'a i j)
                                                    :assume (list (list 'a i j)))
                                           'proof)
                                    (not (holds-p p (list 'a i j))))))))))
    (ok (every (lambda (r) (eql r 0)) results)
        (format nil "~D threads x ~D calls, each sees only its own assumption: ~S"
                *threads* *calls-per-thread* results))
    (ok (equal (program-base-facts p) '((base 1) (base 2))) "the program is unchanged")))

(deftest concurrent-delta-readers
  (let* ((program (mock-program))
         (before '((p 3) (p 1) (p 2)))
         (after '((q 2) (q 3) (q 1)))
         (deltas (loop repeat 32
                       do (update program :retract after :assert before)
                       collect (update program :retract before :assert after)))
         (results
           (run-threads *threads*
                        (lambda (i)
                          (declare (ignore i))
                          (loop for delta in deltas
                                always (and (equal (delta-added delta) '((q 1) (q 2) (q 3)))
                                            (equal (delta-removed delta) '((p 1) (p 2) (p 3)))))))))
    (ok (every (lambda (result) (eq result t)) results)
        (format nil "All readers see both lists sorted: ~S" results))))
