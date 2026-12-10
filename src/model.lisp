(in-package #:logic-protocol)

;;; Results: deltas, proofs, why-not traces.
;;;
;;; THE MODEL of a program is the set of facts that hold: its base facts plus
;;; everything its rules derive (stratified semantics, :NEXT rules excluded).
;;; A base fact is the zero-step derivation of itself, so "derived facts" in
;;; the brief's sense are the whole model.
;;;
;;; DELTA: what one operation (ADD-RULE(S), UPDATE, ASSERT-FACT, RETRACT-FACT,
;;; TICK) changed in the model. ADDED = facts in the model after and not
;;; before, REMOVED = before and not after; both sorted by FACT<, no
;;; duplicates, disjoint. A fact that left and came back within one operation
;;; is in neither. This is exactly the difference of two from-scratch
;;; evaluations, which the conformance suite checks.
;;;
;;; PROOF (EXPLAIN on a fact that holds). Base fact: RULE NIL, no premises.
;;; Derived fact: RULE is the rule instance used; PREMISES one proof per
;;; positive body atom, in body order; NEGATED the instantiated atoms of the
;;; (not ATOM) literals, in body order; BUILTINS the instantiated built-in
;;; literals (including (not BUILTIN)), in body order; BINDINGS the alist
;;; of every rule variable to its value, first-occurrence order in the rule
;;; form (RULE-VARIABLES: aggregate locals left out). AGGREGATES one
;;; AGGREGATE-STEP per aggregate literal, in body order (0.7.0). TRUNCATED is
;;; T only on a node EXPLAIN :DEPTH (TRUNCATE-PROOF) cut: a derived fact
;;; shown without its premises.
;;;
;;; AGGREGATE-STEP: one aggregate literal of a proof step, shown as one node
;;; however many facts it read. LITERAL is the literal with the step's
;;; bindings applied (group variables and RESULT; the locals stay
;;; variables). VALUE is the aggregate's value, COUNT the number of
;;; solutions. WITNESSES lists solutions, each as the list of its positive
;;; LITs instantiated (inner body order): for :MIN and :MAX the solutions
;;; whose TERM is the value, for :COUNT and :SUM all of them; distinct,
;;; sorted (lexicographic FACT<), at most +AGGREGATE-WITNESS-LIMIT+ of them.
;;; The witness facts are in lower strata; EXPLAIN them for their proofs.
;;; They are not premises: PROOF-HEIGHT and PROOF-BASE-FACTS do not follow
;;; them.
;;;
;;; A backend may share subproofs (EQ: one node per fact, however often it is
;;; used; logic-backend-datalog does). PROOF-HEIGHT, PROOF-BASE-FACTS and
;;; PROOF-RULES walk the distinct nodes, so a proof as deep as a long recursion is cheap to
;;; summarize (logic-protocol#8).
;;;
;;; Which proof: a base fact always gets the base proof. Otherwise the proof
;;; of least height (base 0; derived 1 + the largest premise height, 1 when
;;; there are no premises), each premise again explained this way. Ties go to
;;; the rule that comes first in PROGRAM-RULES, then to the instance whose
;;; list of premise facts (body order) is smallest, comparing element by
;;; element with FACT<.
;;;
;;; WHY-NOT (EXPLAIN on a fact that does not hold). REASONS has one entry per
;;; candidate: each :NORMAL rule, in PROGRAM-RULES order, whose head unifies
;;; with the fact. For a candidate, let B be its body with the head
;;; unification applied. The failing literal is literal K of B for the
;;; smallest K such that the prefix B[0..K] has no solution, where literals
;;; of the prefix whose variables the prefix does not bind (negations and
;;; built-ins waiting for a later atom) are left out. REASON-LITERAL is B[K]
;;; (head bindings applied, nothing else), REASON-INDEX is K (0-based). A
;;; rule with an empty body never fails, so it is never a candidate of a fact
;;; that does not hold.

(defclass delta ()
  ((added :initarg :added :initform '())
   (removed :initarg :removed :initform '())
   (sorted :initarg :sorted :initform t
           :documentation "NIL: ADDED and REMOVED are to be sorted and
deduplicated (SORT-FACTS) on the first read (0.8.0, logic-protocol#21).")))

(defun make-delta (&key added removed)
  "A DELTA with the lists given as they are (backends return these; the
protocol sorts them before handing a delta to the caller)."
  (make-instance 'delta :added added :removed removed))

(defun %lazy-sorted-delta (added removed)
  "A DELTA whose lists are ADDED and REMOVED sorted by FACT< without
duplicates, sorted only when first read: most callers of UPDATE never read
the delta (logic-protocol#21)."
  (make-instance 'delta :added added :removed removed :sorted nil))

(defun %ensure-sorted (delta)
  "Sort DELTA's lists once. Two threads reading a fresh delta at once may
both sort it; both write the same lists, and SORTED is set last."
  (unless (slot-value delta 'sorted)
    (let ((added (sort-facts (slot-value delta 'added)))
          (removed (sort-facts (slot-value delta 'removed))))
      (setf (slot-value delta 'added) added
            (slot-value delta 'removed) removed)
      #+sbcl (sb-thread:barrier (:write))
      (setf (slot-value delta 'sorted) t)))
  delta)

(defgeneric delta-added (delta)
  (:documentation "The facts DELTA adds to the model.")
  (:method ((delta delta))
    (slot-value (%ensure-sorted delta) 'added)))

(defgeneric delta-removed (delta)
  (:documentation "The facts DELTA removes from the model.")
  (:method ((delta delta))
    (slot-value (%ensure-sorted delta) 'removed)))

(defmethod print-object ((d delta) stream)
  (print-unreadable-object (d stream :type t)
    (format stream "+~D -~D" (length (delta-added d)) (length (delta-removed d)))))

(defun delta-empty-p (delta)
  "Does DELTA change nothing? (Never sorts it.)"
  (and (null (slot-value delta 'added)) (null (slot-value delta 'removed))))

(defun delta-relations (delta)
  "The relations of the facts in DELTA, each once, sorted by TERM<. L3 maps
them to the fragments it re-renders."
  (sort (%dedupe (mapcar #'atom-relation (append (delta-added delta) (delta-removed delta))))
        #'term<))

(defclass proof ()
  ((fact :initarg :fact :reader proof-fact)
   (rule :initarg :rule :initform nil :reader proof-rule)
   (premises :initarg :premises :initform '() :reader proof-premises)
   (negated :initarg :negated :initform '() :reader proof-negated)
   (builtins :initarg :builtins :initform '() :reader proof-builtins)
   (bindings :initarg :bindings :initform '() :reader proof-bindings)
   (aggregates :initarg :aggregates :initform '() :reader proof-aggregates
               :documentation "One AGGREGATE-STEP per aggregate literal of
the rule body, in body order (0.7.0).")
   (truncated :initarg :truncated :initform nil :reader proof-truncated-p
              :documentation "T on a node EXPLAIN :DEPTH cut: a derived fact
whose premises are left out (PREMISES NIL; the other slots as usual).")))

(defconstant +aggregate-witness-limit+ 8
  "The most witnesses an AGGREGATE-STEP lists.")

(defclass aggregate-step ()
  ((literal :initarg :literal :reader aggregate-step-literal)
   (value :initarg :value :reader aggregate-step-value)
   (count :initarg :count :reader aggregate-step-count)
   (witnesses :initarg :witnesses :initform '() :reader aggregate-step-witnesses))
  (:documentation "One aggregate literal of a proof step (see the file header)."))

(defmethod print-object ((a aggregate-step) stream)
  (print-unreadable-object (a stream :type t)
    (format stream "~S = ~S (~D solution~:P)"
            (aggregate-step-literal a) (aggregate-step-value a) (aggregate-step-count a))))

(defmethod print-object ((p proof) stream)
  (print-unreadable-object (p stream :type t)
    (format stream "~S~:[~; base~]" (proof-fact p) (proof-base-p p))))

(defun proof-base-p (proof)
  "Is PROOF a base fact's proof?"
  (null (proof-rule proof)))

(defun %walk-proof (proof fn)
  "Call FN on each distinct node of PROOF (EQ; shared subproofs once),
parents before premises, premises in order."
  (let ((seen (make-hash-table :test 'eq)))
    (labels ((walk (p)
               (unless (gethash p seen)
                 (setf (gethash p seen) t)
                 (funcall fn p)
                 (mapc #'walk (proof-premises p)))))
      (walk proof))))

(defun %proof-height (proof memo)
  "PROOF-HEIGHT, the heights kept in MEMO (an EQ table)."
  (or (gethash proof memo)
      (setf (gethash proof memo)
            (if (proof-base-p proof)
                0
                (1+ (reduce #'max (proof-premises proof)
                            :key (lambda (p) (%proof-height p memo))
                            :initial-value 0))))))

(defun proof-height (proof)
  "0 for a base proof; else 1 + the largest premise height (1 with none,
also for a truncated node). Linear in the distinct nodes."
  (%proof-height proof (make-hash-table :test 'eq)))

(defun proof-base-facts (proof)
  "The base facts at the leaves of PROOF, each once, sorted by FACT<. A
truncated node's base facts are not known, so not listed."
  (let ((out '()))
    (%walk-proof proof (lambda (p) (when (proof-base-p p) (push (proof-fact p) out))))
    (sort-facts out)))

(defun proof-rules (proof)
  "The distinct rules (EQ) PROOF applies, in the order a depth-first walk
first meets them (the root's rule first). Their RULE-PROPERTIES carry what a
caller cites (an :AUTHORITY, say). Linear in the distinct nodes."
  (let ((out '()))
    (%walk-proof proof (lambda (p)
                         (let ((rule (proof-rule p)))
                           (when (and rule (not (member rule out :test #'eq)))
                             (push rule out)))))
    (nreverse out)))

(defun truncate-proof (proof depth)
  "A copy of PROOF cut at DEPTH (a non-negative integer): nodes at depth
DEPTH (the root is depth 0) that are derived become truncated (no
premises, PROOF-TRUNCATED-P T). PROOF itself is unchanged; a proof no
deeper than DEPTH comes back as it is."
  (check-type depth (integer 0))
  (let ((memo (make-hash-table :test 'equal))
        (heights (make-hash-table :test 'eq)))
    (labels ((cut (p d)
               (cond ((or (proof-base-p p) (null (proof-premises p))) p)
                     ((<= (%proof-height p heights) (- depth d)) p)
                     (t (let ((key (cons p d)))
                          (or (gethash key memo)
                              (setf (gethash key memo)
                                    (make-instance
                                     'proof :fact (proof-fact p) :rule (proof-rule p)
                                            :premises (if (>= d depth)
                                                          '()
                                                          (mapcar (lambda (q) (cut q (1+ d)))
                                                                  (proof-premises p)))
                                            :negated (proof-negated p)
                                            :builtins (proof-builtins p)
                                            :bindings (proof-bindings p)
                                            :aggregates (proof-aggregates p)
                                            :truncated (>= d depth)))))))))
      (cut proof 0))))

(defclass why-not ()
  ((fact :initarg :fact :reader why-not-fact)
   (reasons :initarg :reasons :initform '() :reader why-not-reasons)))

(defmethod print-object ((w why-not) stream)
  (print-unreadable-object (w stream :type t)
    (format stream "~S (~D reason~:P)" (why-not-fact w) (length (why-not-reasons w)))))

(defclass why-not-reason ()
  ((rule :initarg :rule :reader reason-rule)
   (literal :initarg :literal :reader reason-literal)
   (index :initarg :index :reader reason-index)))
