(in-package #:logic-protocol/conformance)

;;; CHECK-MODEL (logic-protocol#13): an independent check of a program's
;;; model, its proofs and its why-not traces. It shares no code with any
;;; backend: it reads the program only through the front functions
;;; (PROGRAM-RULES, PROGRAM-FACTS, PROGRAM-BASE-FACTS, EXPLAIN) and uses the
;;; protocol's term functions (SUBSTITUTE-BINDINGS, LOGIC-VARIABLE-P, …) and
;;; STRATIFY. Everything else, rule bodies and built-ins included, is
;;; evaluated here by a naive nested loop: slow, short, plainly right.
;;;
;;; For a stratified program, M is the model when, stratum by stratum (the
;;; order STRATIFY gives):
;;;
;;;   1. Closed: no instance of a :NORMAL rule has a true body and a head
;;;      outside M. (No :CONSTRAINT instance has a true body.)
;;;   2. Supported: every fact of M has a proof from EXPLAIN that is valid:
;;;      a base fact gets the base proof; a derived node is an instance of
;;;      one of the program's :NORMAL rules (head = the fact, premises = the
;;;      positive body atoms, each in M, negated atoms not in M, built-ins
;;;      true, bindings = every rule variable in first-occurrence order); the
;;;      tree is finite and no fact lies below itself.
;;;   3. Negative literals are read against M: a negated relation is in a
;;;      lower stratum than the head (checked too), so that is the finished
;;;      lower stratum. The same holds for the relations read inside an
;;;      aggregate (0.7.0): each aggregate is evaluated here over M, and a
;;;      proof step's AGGREGATE-STEPs (value, count, witnesses) are
;;;      recomputed and compared.
;;;
;;; Closed + supported gives the least model of each stratum, so the
;;; perfect model.
;;;
;;; Cost: the protocol fixes one proof per fact (model.lisp, "Which proof"),
;;; so a node for a fact that was already checked must repeat that fact's
;;; step (same rule, bindings, premise facts) and is not walked again. The
;;; well-foundedness of all steps together is checked once, as "the graph
;;; fact -> premise fact has no cycle".
;;;
;;; Why-not: for absent facts (given, or a sample of head-relation tuples
;;; over the constants of M), EXPLAIN must return a WHY-NOT with one reason
;;; per :NORMAL rule whose head matches, in rule order, each naming the
;;; first literal K whose body prefix has no solution in M (model.lisp).
;;;
;;; Not checked here (later, logic-protocol#13 follow-up): ASP stable models
;;; (:CHOICE rules are ignored), the logic-protocol/sat grounding.
;;;
;;; Every check returns T or signals MODEL-CHECK-FAILURE with the list of
;;; problems found. Each problem is a list (KIND . PLIST).

(define-condition model-check-failure (error)
  ((program :initarg :program :initform nil :reader model-check-program)
   (problems :initarg :problems :reader model-check-problems))
  (:report (lambda (c s)
             (let ((problems (model-check-problems c)))
               (format s "Model check failed: ~D problem~:P~{~%  ~S~}~@[~%  …~]"
                       (length problems)
                       (subseq problems 0 (min 10 (length problems)))
                       (> (length problems) 10))))))

(defvar *problems*)

(defun problem (kind &rest plist)
  (push (cons kind plist) *problems*))

(defmacro collecting-problems ((program) &body body)
  "Run BODY with PROBLEM collecting; T when none, else signal MODEL-CHECK-FAILURE."
  `(let ((*problems* '()))
     ,@body
     (if *problems*
         (error 'model-check-failure :program ,program :problems (reverse *problems*))
         t)))

;;; Literals and built-ins, read here (rules.lisp, terms.lisp give the
;;; semantics).

(defun %named (x name)
  (and (symbolp x) x (string= (symbol-name x) name)))

(defun %negation-p (lit)
  (and (consp lit) (%named (car lit) "NOT")))

(defun %ground-p (lit)
  (notany #'logic-variable-p (cdr lit)))

(defun %glob-match-p (pattern string &optional (i 0) (j 0))
  "Does PATTERN match the whole of STRING from I, J? * any run, ? one character."
  (cond ((= i (length pattern)) (= j (length string)))
        ((char= (char pattern i) #\*)
         (loop for k from j to (length string)
               thereis (%glob-match-p pattern string (1+ i) k)))
        ((= j (length string)) nil)
        ((or (char= (char pattern i) #\?) (char= (char pattern i) (char string j)))
         (%glob-match-p pattern string (1+ i) (1+ j)))
        (t nil)))

(defun %builtin-holds-p (lit)
  "Does the ground built-in LIT hold?"
  (destructuring-bind (op a b) lit
    (let ((name (symbol-name op)))
      (flet ((ordered (int-fn string-fn)
               (cond ((and (rationalp a) (rationalp b)) (funcall int-fn a b))
                     ((and (stringp a) (stringp b)) (and (funcall string-fn a b) t))
                     (t nil))))
        (cond ((string= name "=") (equal a b))
              ((string= name "/=") (not (equal a b)))
              ((string= name "<") (ordered #'< #'string<))
              ((string= name "<=") (ordered #'<= #'string<=))
              ((string= name ">") (ordered #'> #'string>))
              ((string= name ">=") (ordered #'>= #'string>=))
              ((string= name "GLOB") (and (stringp a) (stringp b) (%glob-match-p a b)))
              ((string= name "PREFIX") (and (stringp a) (stringp b)
                                            (<= (length a) (length b))
                                            (string= a b :end2 (length a))))
              (t (error "not a built-in: ~S" lit)))))))

;;; The model, indexed by relation and arity, and by (relation arity
;;; position value).

(defstruct (checker (:constructor %make-checker))
  (facts (make-hash-table :test 'equal))
  (index (make-hash-table :test 'equal))
  (base (make-hash-table :test 'equal)))

(defun make-checker (model base)
  (let ((c (%make-checker)))
    (dolist (f model)
      (unless (gethash f (checker-facts c))
        (setf (gethash f (checker-facts c)) t)
        (let ((n (length (cdr f))))
          (push f (gethash (list (car f) n) (checker-index c)))
          (loop for arg in (cdr f) for i from 0
                do (push f (gethash (list (car f) n i arg) (checker-index c)))))))
    (dolist (f base) (setf (gethash f (checker-base c)) t))
    c))

(defun in-model-p (checker fact) (gethash fact (checker-facts checker)))
(defun base-p (checker fact) (gethash fact (checker-base checker)))

(defun %candidates (checker atom)
  "The facts of M that might match ATOM (instantiated as far as it is)."
  (let* ((n (length (cdr atom)))
         (pos (position-if-not #'logic-variable-p (cdr atom))))
    (gethash (if pos
                 (list (car atom) n pos (nth pos (cdr atom)))
                 (list (car atom) n))
             (checker-index checker))))

(defun %match (atom fact bindings)
  "BINDINGS extended so that ATOM equals FACT, or :FAIL."
  (if (or (not (eq (car atom) (car fact)))
          (/= (length atom) (length fact)))
      :fail
      (loop for a in (cdr atom)
            for v in (cdr fact)
            do (cond ((logic-variable-p a)
                      (let ((b (assoc a bindings)))
                        (cond ((null b) (push (cons a v) bindings))
                              ((not (equal (cdr b) v)) (return :fail)))))
                     ((not (equal a v)) (return :fail)))
            finally (return bindings))))

(defun %aggregate-p (lit)
  (and (consp lit) (%named (car lit) "AGGREGATE")))

(defun %aggregate-ready-p (lit others bindings)
  "Is the aggregate LIT ready: every variable of its TERM and LITs (RESULT
left out) that occurs in OTHERS, the other literals still to run, bound?
The unbound ones that occur nowhere else are its locals."
  (let ((result (aggregate-result lit)))
    (every (lambda (v)
             (or (eq v result)
                 (assoc v bindings)
                 (not (member v (atom-variables others)))))
           (atom-variables (cons (aggregate-term lit) (aggregate-body lit))))))

(defun %ready-p (lit bindings &optional others)
  "Can LIT be evaluated under BINDINGS (OTHERS: the other literals left)? A
positive atom always; = when one side is known; an aggregate when its group
is bound; anything else when ground."
  (let ((inst (substitute-bindings lit bindings)))
    (cond ((logic-atom-p inst) t)
          ((%aggregate-p lit) (%aggregate-ready-p lit others bindings))
          ((%negation-p inst) (%ground-p (second inst)))
          ((%named (car inst) "=")
           (or (not (logic-variable-p (second inst))) (not (logic-variable-p (third inst)))))
          (t (%ground-p inst)))))

(defun %solve (checker literals bindings fn)
  "Call FN on each extension of BINDINGS under which every literal of
LITERALS holds in the model. Literals run in body order, each as soon as it
can (a negation or built-in waits for its variables)."
  (if (null literals)
      (funcall fn bindings)
      (let ((lit (find-if (lambda (l) (%ready-p l bindings (remove l literals :count 1 :test #'eq)))
                          literals)))
        (unless lit
          (error "unsafe literals ~S under ~S" literals bindings))
        (let ((rest (remove lit literals :count 1 :test #'eq))
              (inst (substitute-bindings lit bindings)))
          (flet ((next (b) (%solve checker rest b fn)))
            (cond ((%aggregate-p lit)
                   (multiple-value-bind (value found) (%aggregate-value checker lit bindings)
                     (when found
                       (let ((r (substitute-bindings (aggregate-result lit) bindings)))
                         (cond ((logic-variable-p r) (next (acons r value bindings)))
                               ((equal r value) (next bindings)))))))
                  ((logic-atom-p inst)
                   (dolist (f (%candidates checker inst))
                     (let ((b (%match inst f bindings)))
                       (unless (eq b :fail) (next b)))))
                  ((%negation-p inst)
                   (let ((x (second inst)))
                     (unless (if (logic-atom-p x)
                                 (in-model-p checker x)
                                 (%builtin-holds-p x))
                       (next bindings))))
                  ((and (%named (car inst) "=") (logic-variable-p (second inst)))
                   (next (acons (second inst) (third inst) bindings)))
                  ((and (%named (car inst) "=") (logic-variable-p (third inst)))
                   (next (acons (third inst) (second inst) bindings)))
                  ((%builtin-holds-p inst) (next bindings))))))))

(defun %aggregate-solutions (checker lit bindings)
  "The solutions of the aggregate LIT under BINDINGS (its group bound): a
list of (VALUE . FACTS), one per distinct binding of the locals, VALUE the
TERM under it and FACTS its positive LITs instantiated."
  (let ((seen (make-hash-table :test 'equal))
        (out '())
        (locals (remove-if (lambda (v) (or (assoc v bindings) (eq v (aggregate-result lit))))
                           (atom-variables (cons (aggregate-term lit) (aggregate-body lit))))))
    (%solve checker (aggregate-body lit) bindings
            (lambda (b)
              (let ((key (mapcar (lambda (v) (cdr (assoc v b))) locals)))
                (unless (gethash key seen)
                  (setf (gethash key seen) t)
                  (push (cons (substitute-bindings (aggregate-term lit) b)
                              (mapcar (lambda (a) (substitute-bindings a b))
                                      (remove-if-not #'logic-atom-p (aggregate-body lit))))
                        out)))))
    out))

(defun %fold (op values)
  "(values VALUE FOUND) of the aggregate OP over VALUES."
  (ecase op
    (:count (values (length values) t))
    (:sum (values (reduce #'+ (remove-if-not #'rationalp values)) t))
    (:min (if values (values (reduce (lambda (a b) (if (term< b a) b a)) values) t) (values nil nil)))
    (:max (if values (values (reduce (lambda (a b) (if (term< a b) b a)) values) t) (values nil nil)))))

(defun %aggregate-value (checker lit bindings)
  "(values VALUE FOUND): the aggregate LIT under BINDINGS over the model."
  (%fold (aggregate-operator lit) (mapcar #'car (%aggregate-solutions checker lit bindings))))

(defun %lists< (a b)
  "Lexicographic FACT< on two lists of facts; a proper prefix is smaller."
  (loop
    (cond ((null b) (return nil))
          ((null a) (return t))
          ((fact< (car a) (car b)) (return t))
          ((fact< (car b) (car a)) (return nil))
          (t (pop a) (pop b)))))

(defun %expected-aggregate-step (checker lit bindings)
  "(values LITERAL VALUE COUNT WITNESSES) an AGGREGATE-STEP of LIT under the
step's BINDINGS must show (model.lisp)."
  (let* ((solutions (%aggregate-solutions checker lit bindings))
         (op (aggregate-operator lit))
         (value (%fold op (mapcar #'car solutions)))
         (shown (if (member op '(:min :max))
                    (remove-if-not (lambda (s) (equal (car s) value)) solutions)
                    solutions))
         (witnesses (sort (remove-duplicates (mapcar #'cdr shown) :test #'equal) #'%lists<)))
    (values (substitute-bindings lit bindings) value (length solutions)
            (subseq witnesses 0 (min +aggregate-witness-limit+ (length witnesses))))))

(defun %solvable-p (checker literals)
  (%solve checker literals '() (lambda (b) (declare (ignore b)) (return-from %solvable-p t)))
  nil)

;;; Closed

(defun %relation-strata (rules)
  "Relation -> stratum index, from STRATIFY."
  (let ((table (make-hash-table :test 'eq)))
    (loop for stratum in (stratify rules) for i from 0
          do (dolist (r stratum) (setf (gethash r table) i)))
    table))

(defun %check-closed (checker rules)
  (let ((strata (%relation-strata rules))
        (normal (remove :normal rules :key #'rule-kind :test-not #'eq)))
    ;; Negation reads finished lower strata.
    (dolist (rule normal)
      (let ((h (gethash (car (rule-head rule)) strata)))
        (dolist (lit (rule-body rule))
          (when (and (%negation-p lit) (logic-atom-p (second lit))
                     (not (< (gethash (car (second lit)) strata) h)))
            (problem :negation-not-lower :rule (rule-form rule) :literal lit))
          (when (%aggregate-p lit)
            (dolist (inner (aggregate-body lit))
              (let ((atom (cond ((logic-atom-p inner) inner)
                                ((and (%negation-p inner) (logic-atom-p (second inner)))
                                 (second inner)))))
                (when (and atom (not (< (gethash (car atom) strata) h)))
                  (problem :aggregate-not-lower :rule (rule-form rule) :literal lit))))))))
    (let ((count (1+ (reduce #'max (loop for v being the hash-values of strata collect v)
                             :initial-value -1))))
      (dotimes (s count)
        (dolist (rule normal)
          (when (= s (gethash (car (rule-head rule)) strata))
            (%solve checker (rule-body rule) '()
                    (lambda (b)
                      (let ((head (substitute-bindings (rule-head rule) b)))
                        (unless (in-model-p checker head)
                          (problem :not-closed :stratum s :fact head
                                               :rule (rule-form rule) :bindings b)))))))))
    (dolist (rule rules)
      (when (eq (rule-kind rule) :constraint)
        (%solve checker (rule-body rule) '()
                (lambda (b) (problem :constraint-violated :rule (rule-form rule) :bindings b)))))))

;;; Supported: proofs

(defun %rule-variables (rule)
  (rule-variables rule))

(defun %step-problems (checker rules proof)
  "The problems of PROOF's own step (not its premises' steps)."
  (let ((fact (proof-fact proof))
        (rule (proof-rule proof))
        (out '()))
    (flet ((bad (kind &rest plist) (push (list* kind :fact fact plist) out)))
      (cond ((not (ground-atom-p fact)) (bad :not-a-fact))
            ((not (in-model-p checker fact)) (bad :proof-fact-not-in-model))
            ((null rule)
             (unless (base-p checker fact) (bad :base-proof-of-derived-fact))
             (when (or (proof-premises proof) (proof-negated proof) (proof-builtins proof)
                       (proof-bindings proof))
               (bad :base-proof-with-premises)))
            ((not (member rule rules :test #'eq)) (bad :rule-not-in-program :rule rule))
            ((not (eq (rule-kind rule) :normal)) (bad :not-a-normal-rule :rule (rule-form rule)))
            ((proof-truncated-p proof) (bad :truncated))
            (t
             (let* ((b (proof-bindings proof))
                    (body (rule-body rule))
                    (positive (remove-if-not #'logic-atom-p body))
                    (negated (mapcar #'second (remove-if-not (lambda (l) (and (%negation-p l)
                                                                               (logic-atom-p (second l))))
                                                             body)))
                    (builtins (remove-if-not (lambda (l) (or (builtin-literal-p l)
                                                             (and (%negation-p l)
                                                                  (builtin-literal-p (second l)))))
                                             body)))
               (flet ((inst (x) (substitute-bindings x b)))
                 (unless (and (equal (mapcar #'car b) (%rule-variables rule))
                              (every (lambda (e) (logic-constant-p (cdr e))) b))
                   (bad :bad-bindings :rule (rule-form rule) :bindings b))
                 (unless (equal (inst (rule-head rule)) fact)
                   (bad :head-mismatch :rule (rule-form rule) :bindings b))
                 (when (base-p checker fact) (bad :base-fact-derived :rule (rule-form rule)))
                 (unless (equal (mapcar #'proof-fact (proof-premises proof)) (mapcar #'inst positive))
                   (bad :premises-mismatch :rule (rule-form rule)
                        :premises (mapcar #'proof-fact (proof-premises proof))))
                 (unless (equal (proof-negated proof) (mapcar #'inst negated))
                   (bad :negated-mismatch :negated (proof-negated proof)))
                 (dolist (a (mapcar #'inst negated))
                   (when (in-model-p checker a) (bad :negated-atom-holds :atom a)))
                 (unless (equal (proof-builtins proof) (mapcar #'inst builtins))
                   (bad :builtins-mismatch :builtins (proof-builtins proof)))
                 (dolist (l (mapcar #'inst builtins))
                   (unless (and (%ground-p (if (%negation-p l) (second l) l))
                                (if (%negation-p l)
                                    (not (%builtin-holds-p (second l)))
                                    (%builtin-holds-p l)))
                     (bad :builtin-fails :literal l)))
                 (let ((aggregates (remove-if-not #'%aggregate-p body))
                       (steps (proof-aggregates proof)))
                   (if (/= (length aggregates) (length steps))
                       (bad :aggregates-mismatch :want (length aggregates) :got (length steps))
                       (loop for lit in aggregates
                             for step in steps
                             do (multiple-value-bind (literal value count witnesses)
                                    (%expected-aggregate-step checker lit b)
                                  (unless (and (typep step 'aggregate-step)
                                               (equal (aggregate-step-literal step) literal)
                                               (equal (aggregate-step-value step) value)
                                               (eql (aggregate-step-count step) count)
                                               (equal (aggregate-step-witnesses step) witnesses))
                                    (bad :aggregate-step-mismatch :literal literal :value value
                                                                  :count count :witnesses witnesses
                                                                  :got step))
                                  (let ((r (aggregate-result literal)))
                                    (unless (and (or (member (aggregate-operator lit) '(:count :sum))
                                                     (plusp count))
                                                 (equal r value))
                                      (bad :aggregate-fails :literal literal :value value))))))))))))
    (nreverse out)))

(defun %step-key (proof)
  (list (proof-rule proof) (proof-bindings proof) (mapcar #'proof-fact (proof-premises proof))))

(defun %check-proof-tree (checker rules proof steps edges)
  "Check every node of PROOF. STEPS (fact -> step key) and EDGES (fact ->
premise facts) are shared across the proofs of one check."
  (let ((on-path (make-hash-table :test 'eq))
        (ancestors (make-hash-table :test 'equal)))
    (labels ((walk (p)
               (cond ((not (typep p 'proof)) (problem :not-a-proof :node p))
                     ((gethash p on-path)
                      (problem :cyclic-proof :fact (proof-fact p) :why "a node lies below itself"))
                     ((gethash (proof-fact p) ancestors)
                      (problem :cyclic-proof :fact (proof-fact p) :why "the fact lies below itself"))
                     (t
                      (let* ((fact (proof-fact p))
                             (known (gethash fact steps)))
                        (cond ((null known)
                               (let ((bad (%step-problems checker rules p)))
                                 (if bad
                                     (dolist (x bad) (push x *problems*))
                                     (progn
                                       (setf (gethash fact steps) (%step-key p)
                                             (gethash fact edges) (mapcar #'proof-fact
                                                                          (proof-premises p)))
                                       (setf (gethash p on-path) t
                                             (gethash fact ancestors) t)
                                       (mapc #'walk (proof-premises p))
                                       (remhash p on-path)
                                       (remhash fact ancestors)))))
                              ((not (equal known (%step-key p)))
                               (problem :two-proofs-of-one-fact :fact fact))))))))
      (walk proof))))

(defun %fact-cycle (edges)
  "A list of facts on a cycle of EDGES, or NIL."
  (let ((state (make-hash-table :test 'equal)) (path '()))
    (labels ((visit (f)
               (case (gethash f state)
                 (:done nil)
                 (:open (return-from %fact-cycle
                          (reverse (cons f (ldiff path (cdr (member f path :test #'equal)))))))
                 (t (setf (gethash f state) :open)
                    (push f path)
                    (mapc #'visit (gethash f edges))
                    (pop path)
                    (setf (gethash f state) :done)))))
      (loop for f being the hash-keys of edges do (visit f)))
    nil))

(defun check-proof (proof &key model base rules)
  "Check one PROOF against MODEL and BASE (lists of facts) and RULES (RULE
objects): every node valid, finite, no fact below itself. T, or signal
MODEL-CHECK-FAILURE."
  (collecting-problems (nil)
    (let ((checker (make-checker model base))
          (edges (make-hash-table :test 'equal)))
      (%check-proof-tree checker rules proof (make-hash-table :test 'equal) edges)
      (let ((cycle (%fact-cycle edges)))
        (when cycle (problem :cyclic-proof :facts cycle))))))

(defun %check-supported (checker program model rules)
  (let ((steps (make-hash-table :test 'equal))
        (edges (make-hash-table :test 'equal)))
    (dolist (fact model)
      (unless (gethash fact steps)
        (let ((proof (explain program fact)))
          (cond ((not (typep proof 'proof))
                 (problem :unsupported :fact fact :explain proof))
                ((not (equal (proof-fact proof) fact))
                 (problem :proof-of-another-fact :fact fact :proof-fact (proof-fact proof)))
                (t (%check-proof-tree checker rules proof steps edges))))))
    (let ((cycle (%fact-cycle edges)))
      (when cycle (problem :cyclic-proof :facts cycle)))))

;;; Why-not

(defun %reason-prefix (body k)
  "Literals 0..K-1 of BODY, without the negations and built-ins whose
variables the prefix does not bind (model.lisp, WHY-NOT)."
  (let* ((prefix (subseq body 0 k))
         (bound (atom-variables (remove-if-not #'logic-atom-p prefix))))
    ;; = binds one side once the other is known, and an aggregate binds its
    ;; result once its group (in the whole BODY) is, to a fixpoint.
    (loop with changed = t
          while changed
          do (setf changed nil)
             (dolist (l prefix)
               (when (and (%aggregate-p l)
                          (logic-variable-p (aggregate-result l))
                          (not (member (aggregate-result l) bound))
                          (every (lambda (v) (member v bound))
                                 (aggregate-group-variables l body)))
                 (push (aggregate-result l) bound)
                 (setf changed t))
               (when (%named (car l) "=")
                 (destructuring-bind (a b) (cdr l)
                   (flet ((known (x) (or (not (logic-variable-p x)) (member x bound))))
                     (cond ((and (logic-variable-p a) (not (known a)) (known b))
                            (push a bound) (setf changed t))
                           ((and (logic-variable-p b) (not (known b)) (known a))
                            (push b bound) (setf changed t))))))))
    (remove-if-not (lambda (l)
                     (or (logic-atom-p l)
                         (every (lambda (v) (member v bound))
                                (if (%aggregate-p l)
                                    (remove-if-not #'logic-variable-p
                                            (cons (aggregate-result l)
                                                  (aggregate-group-variables l body)))
                                    (atom-variables l)))))
                   prefix)))

(defun %check-why-not (checker rules fact w)
  "Collect the problems of W, what EXPLAIN gave for FACT (absent from the model)."
  (progn
    (cond ((not (typep w 'why-not))
           (problem :why-not-expected :fact fact :explain w))
          ((not (equal (why-not-fact w) fact))
           (problem :why-not-of-another-fact :fact fact :why-not-fact (why-not-fact w)))
          (t
           (let ((candidates (remove-if-not (lambda (r)
                                              (and (eq (rule-kind r) :normal)
                                                   (not (eq (%match (rule-head r) fact '()) :fail))))
                                            rules))
                 (reasons (why-not-reasons w)))
             (unless (and (= (length candidates) (length reasons))
                          (every #'eq candidates (mapcar #'reason-rule reasons)))
               (problem :why-not-candidates :fact fact
                                            :want (mapcar #'rule-form candidates)
                                            :got (mapcar (lambda (r) (rule-form (reason-rule r))) reasons)))
             (dolist (reason reasons)
               (let* ((rule (reason-rule reason))
                      (head-b (%match (rule-head rule) fact '()))
                      (k (reason-index reason)))
                 (if (eq head-b :fail)
                     (problem :why-not-head-does-not-match :fact fact :rule (rule-form rule))
                     (let ((body (substitute-bindings (rule-body rule) head-b)))
                       (cond ((not (and (integerp k) (< -1 k (length body))))
                              (problem :why-not-bad-index :fact fact :index k))
                             ((not (equal (reason-literal reason) (nth k body)))
                              (problem :why-not-wrong-literal :fact fact :index k
                                                              :literal (reason-literal reason)
                                                              :want (nth k body)))
                             ((%solvable-p checker (%reason-prefix body (1+ k)))
                              (problem :why-not-literal-holds :fact fact :index k
                                                              :literal (reason-literal reason)))
                             ((not (%solvable-p checker (%reason-prefix body k)))
                              (problem :why-not-earlier-literal-fails :fact fact :index k))))))))))))

(defun check-why-not (why-not &key model rules)
  "Check WHY-NOT (an EXPLAIN result for a fact outside MODEL) against MODEL
and RULES: one reason per :NORMAL rule whose head matches, in order, each
naming the first literal whose body prefix has no solution. T, or signal
MODEL-CHECK-FAILURE."
  (collecting-problems (nil)
    (let ((checker (make-checker model '()))
          (fact (if (typep why-not 'why-not) (why-not-fact why-not) why-not)))
      (if (in-model-p checker fact)
          (problem :why-not-of-a-model-fact :fact fact)
          (%check-why-not checker rules fact why-not)))))

(defparameter *why-not-sample* 6
  "How many absent facts per head relation CHECK-MODEL explains by default.")

(defun %absent-sample (checker model rules)
  "Up to *WHY-NOT-SAMPLE* facts per (relation arity) of the :NORMAL rule
heads, built from the constants of MODEL in TERM< order, not in MODEL."
  (let ((domain (sort (remove-duplicates (loop for f in model append (copy-list (cdr f)))
                                         :test #'equal)
                      #'term<))
        (heads (remove-duplicates (loop for r in rules
                                        when (eq (rule-kind r) :normal)
                                          collect (list (car (rule-head r))
                                                        (length (cdr (rule-head r)))))
                                  :test #'equal))
        (out '()))
    (dolist (h heads (nreverse out))
      (destructuring-bind (relation arity) h
        (let ((found 0) (tried 0))
          (labels ((tuples (prefix n)
                     (when (or (>= found *why-not-sample*) (> tried 2000))
                       (return-from tuples))
                     (if (zerop n)
                         (let ((f (cons relation (reverse prefix))))
                           (incf tried)
                           (unless (in-model-p checker f)
                             (incf found)
                             (push f out)))
                         (dolist (d domain) (tuples (cons d prefix) (1- n))))))
            (tuples '() arity)))))))

;;; The entry point

(defun check-model (program &key (model (program-facts program))
                                 (base (program-base-facts program))
                                 (rules (program-rules program))
                                 (proofs t) (why-not t))
  "Check that MODEL (default: PROGRAM's) is the model of RULES and BASE:
closed and supported stratum by stratum, every proof EXPLAIN gives valid,
and, for WHY-NOT (T: a sample of absent facts, or a list of facts), every
why-not reason true. PROOFS NIL skips the proof check. T, or signal
MODEL-CHECK-FAILURE."
  (collecting-problems (program)
    (let ((checker (make-checker model base)))
      (dolist (f base)
        (unless (in-model-p checker f) (problem :base-fact-missing :fact f)))
      (%check-closed checker rules)
      (when proofs
        (%check-supported checker program (sort-facts model) rules))
      (when why-not
        (dolist (fact (if (eq why-not t) (%absent-sample checker model rules) why-not))
          (if (in-model-p checker fact)
              (problem :why-not-of-a-model-fact :fact fact)
              (%check-why-not checker rules fact (explain program fact))))))))

;;; Deltas and time steps

(defun check-delta (delta before after)
  "DELTA is AFTER − BEFORE added and BEFORE − AFTER removed, sorted."
  (collecting-problems (nil)
    (let ((added (fact-difference after before))
          (removed (fact-difference before after)))
      (unless (equal (delta-added delta) added)
        (problem :delta-added :got (delta-added delta) :want added))
      (unless (equal (delta-removed delta) removed)
        (problem :delta-removed :got (delta-removed delta) :want removed)))))

(defun check-tick (before-model after-base rules)
  "The base facts after a TICK are exactly the heads of the :NEXT rules
whose bodies hold in BEFORE-MODEL."
  (collecting-problems (nil)
    (let ((checker (make-checker before-model '()))
          (want '()))
      (dolist (rule rules)
        (when (eq (rule-kind rule) :next)
          (%solve checker (rule-body rule) '()
                  (lambda (b) (push (substitute-bindings (rule-head rule) b) want)))))
      (let ((want (sort-facts want)) (got (sort-facts after-base)))
        (unless (equal want got)
          (problem :tick-base :missing (fact-difference want got)
                              :extra (fact-difference got want)))))))

(defmacro checked (program form)
  "Run FORM, a write on PROGRAM (ADD-RULE(S), UPDATE, ASSERT-FACT,
RETRACT-FACT, TICK) that returns a DELTA, and return that delta after
checking it is the change of the model, the new model with CHECK-MODEL,
and after a TICK the new base facts with CHECK-TICK. A FORM that returns
something else (a USE-VALUE) is returned as it is, after checking that the
model did not change."
  (let ((p (gensym "P")) (before (gensym)) (time (gensym)) (result (gensym)))
    `(let* ((,p ,program)
            (,before (model ,p))
            (,time (program-time ,p))
            (,result ,form))
       (if (typep ,result 'delta)
           (progn
             (check-delta ,result ,before (model ,p))
             (when (/= ,time (program-time ,p))
               (check-tick ,before (program-base-facts ,p) (program-rules ,p))))
           (check-delta (make-delta) ,before (model ,p)))
       (check-model ,p)
       ,result)))

;;; Weak constraints

(defun check-weak (program rules instances &key groundings (model (model program)))
  "INSTANCES (and GROUNDINGS, when given) are what WEAK-INSTANCES must
return for the weak RULES over MODEL, recomputed here, and WEAK-COST of
them is the sum per level recomputed here."
  (collecting-problems (program)
    (let ((checker (make-checker model '()))
          (want (make-hash-table :test 'equal))
          (order '()))
      (dolist (item rules)
        (let ((rule (if (typep item 'rule) item (parse-rule item))))
          (%solve checker (rule-body rule) '()
                  (lambda (b)
                    (let ((instance (list* (substitute-bindings (rule-weight rule) b)
                                           (rule-level rule)
                                           (substitute-bindings (rule-terms rule) b))))
                      (when (integerp (first instance))
                        (unless (nth-value 1 (gethash instance want)) (push instance order))
                        (pushnew (substitute-bindings (rule-body rule) b)
                                 (gethash instance want) :test #'equal)))))))
      (let ((sorted (sort-facts order)))
        (unless (equal instances sorted)
          (problem :weak-instances :got instances :want sorted))
        (when groundings
          (loop for i in instances for g in groundings
                unless (and (= (length g) (length (gethash i want)))
                            (null (set-exclusive-or g (gethash i want) :test #'equal)))
                  do (problem :weak-groundings :instance i :got g :want (gethash i want))))
        (let ((sums '()))
          (dolist (i sorted)
            (let ((e (assoc (second i) sums)))
              (if e (incf (cdr e) (first i)) (push (cons (second i) (first i)) sums))))
          (setf sums (sort sums #'> :key #'car))
          (unless (equal (weak-cost instances) sums)
            (problem :weak-cost :got (weak-cost instances) :want sums)))))))
