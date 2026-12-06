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
;;; form. TRUNCATED is T only on a node EXPLAIN :DEPTH (TRUNCATE-PROOF) cut:
;;; a derived fact shown without its premises.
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
  ((added :initarg :added :initform '() :reader delta-added)
   (removed :initarg :removed :initform '() :reader delta-removed)))

(defun make-delta (&key added removed)
  "A DELTA with the lists given as they are (backends return these; the
protocol sorts them before handing a delta to the caller)."
  (make-instance 'delta :added added :removed removed))

(defmethod print-object ((d delta) stream)
  (print-unreadable-object (d stream :type t)
    (format stream "+~D -~D" (length (delta-added d)) (length (delta-removed d)))))

(defun delta-empty-p (delta)
  (and (null (delta-added delta)) (null (delta-removed delta))))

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
   (truncated :initarg :truncated :initform nil :reader proof-truncated-p
              :documentation "T on a node EXPLAIN :DEPTH cut: a derived fact
whose premises are left out (PREMISES NIL; the other slots as usual).")))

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
