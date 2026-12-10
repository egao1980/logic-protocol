(in-package #:logic-protocol)

;;; Terms (brief: "Terms", locked).
;;;
;;; - A CONSTANT is a string, a rational (an integer or a ratio such as 9/10),
;;;   or a non-NIL symbol that is not a variable. Keywords are constants.
;;;   Constants compare with EQUAL (strings case-sensitively; rationals are
;;;   canonical in CL, so EQUAL on two of them is numeric equality).
;;; - REALS (0.6.0): a finite float is read exactly, as (RATIONAL X): the
;;;   value CL itself uses when it compares a float with a rational (CLHS
;;;   12.1.4.1). Every front function (UPDATE, ASSERT-FACT, RETRACT-FACT,
;;;   :ASSUME, QUERY, HOLDS-P, EXPLAIN, PARSE-RULE, ADD-RULES) reads its
;;;   input with EXACT-FORM first, so 0.5d0 and 1/2 are one constant and a
;;;   comparison gives the answer the float comparison gives. Answers hold the
;;;   rational; (FLOAT R 1d0) gives back the same double. A float itself is
;;;   not a constant, and NaN and infinities are not terms at all.
;;; - A VARIABLE is a non-keyword symbol whose name starts with #\? and has at
;;;   least one more character: ?X, ?who. Variables are compared with EQ.
;;; - An ATOM is a proper list (RELATION ARG...) where RELATION is a non-NIL,
;;;   non-variable symbol and every ARG is a term. No function symbols: an
;;;   argument is never a list. Zero arguments are fine: (MOVED).
;;; - A FACT is a ground atom (no variables).
;;; - Relations are identified by the symbol (EQ). Atoms of one relation with
;;;   different argument counts never match each other.
;;; - Reserved names, by SYMBOL-NAME in any package: NOT, NEXT, CHOICE, WEAK,
;;;   AGGREGATE, AND, RULE, =, /=, <, <=, >, >=, GLOB, PREFIX. They are never
;;;   relations. (AGGREGATE since 0.7.0: (aggregate …) is an aggregate literal.)
;;;   (WEAK since 0.2.0: (weak …) is the head of a weak constraint, so a
;;;   relation named WEAK is no longer an atom, in rules, facts or patterns.)
;;;
;;; Defined order (TERM<, FACT<), used for every list the protocol returns:
;;; rationals < strings < symbols. Rationals by <, strings by STRING<, symbols
;;; by SYMBOL-NAME (STRING<), then by package name ("" for an uninterned
;;; symbol). FACT< compares the relation as a term, then the arguments left to
;;; right; when one argument list is a prefix of the other, the shorter one is
;;; smaller.

(defparameter +reserved-names+
  '("NOT" "NEXT" "CHOICE" "WEAK" "AGGREGATE" "AND" "RULE"
    "=" "/=" "<" "<=" ">" ">=" "GLOB" "PREFIX"))

(defparameter +reserved-relation-names+ (copy-list +reserved-names+)
  "The names no relation may have (by SYMBOL-NAME, any package): a list of
strings. A form such as (next ?d ?e) is never an atom; rules, facts and
patterns that use one as a relation signal LOGIC-SYNTAX-ERROR naming it.")

(defparameter +builtin-names+
  '("=" "/=" "<" "<=" ">" ">=" "GLOB" "PREFIX"))

(defun named-p (x name)
  (and (symbolp x) x (string= (symbol-name x) name)))

(defun reserved-name-p (x)
  (and (symbolp x) x (member (symbol-name x) +reserved-names+ :test #'string=) t))

(defun %reserved-use (name)
  "What the reserved NAME (a string) is for."
  (cond ((string= name "NEXT") "time-step heads: (rule (next ATOM) :- …)")
        ((string= name "CHOICE") "choice heads: (rule (choice LO HI ATOM…) :- …)")
        ((string= name "WEAK") "weak-constraint heads: (rule (weak COST TERM…) :- …)")
        ((string= name "NOT") "negation: (not ATOM)")
        ((string= name "AGGREGATE") "aggregates: (aggregate OP RESULT [TERM] LIT…)")
        ((string= name "AND") "patterns: (and LIT…)")
        ((string= name "RULE") "rule forms: (rule HEAD :- LIT…)")
        (t (format nil "the built-in (~A A B)" name))))

(defun %reserved-hint (x)
  "When X is a list whose first element has a reserved name, a sentence
naming it (for a LOGIC-SYNTAX-ERROR reason), else NIL."
  (when (and (consp x) (reserved-name-p (car x)))
    (let ((name (symbol-name (car x))))
      (format nil "~A is a reserved name, for ~A; a relation needs another name" name
              (%reserved-use name)))))

(defun %with-hint (reason x)
  "REASON, followed by X's reserved-name hint when it has one, or a note on
the first NaN or infinity in X."
  (let ((hint (or (%reserved-hint x)
                  (let ((bad (%non-finite-float x)))
                    (and bad (format nil "~S: NaN and infinities are not terms" bad))))))
    (if hint (format nil "~A (~A)" reason hint) reason)))

(defun proper-list-p (x)
  (loop for tail = x then (cdr tail)
        while (consp tail)
        finally (return (null tail))))

(defun logic-variable-p (x)
  "Is X a logic variable (a non-keyword symbol named ?…)?"
  (and (symbolp x)
       x
       (not (keywordp x))
       (let ((n (symbol-name x)))
         (and (> (length n) 1) (char= (char n 0) #\?)))))

(defun logic-constant-p (x)
  "Is X a constant: a string, a rational or a non-NIL non-variable symbol?
A float is not one: the front functions read it with EXACT-FORM first."
  (or (stringp x)
      (rationalp x)
      (and (symbolp x) x (not (logic-variable-p x)))))

(defun logic-term-p (x)
  (or (logic-variable-p x) (logic-constant-p x)))

(defun %finite-float-p (x)
  "Is the float X neither NaN nor an infinity?"
  #+sbcl (not (or (sb-ext:float-infinity-p x) (sb-ext:float-nan-p x)))
  #-sbcl (and (= x x) (<= (abs x) most-positive-long-float)))

(defun %finite-float-in-p (form)
  "Does FORM hold a finite float? Walks list spines in a loop."
  (loop
    (cond ((consp form)
           (when (%finite-float-in-p (car form)) (return t))
           (setf form (cdr form)))
          (t (return (and (floatp form) (%finite-float-p form)))))))

(defun %exact-form (form)
  (cond ((and (floatp form) (%finite-float-p form)) (rational form))
        ((consp form)
         (let ((a (%exact-form (car form)))
               (d (%exact-form (cdr form))))
           (if (and (eq a (car form)) (eq d (cdr form)))
               form
               (cons a d))))
        (t form)))

(defun exact-form (form)
  "FORM with every finite float read exactly, as (RATIONAL X); everything
else as it is. FORM is not modified; a form with no float comes back EQ.
The front functions call it on their input (see the file header)."
  (if (%finite-float-in-p form)
      (%exact-form form)
      form))

(defun %non-finite-float (form)
  "The first NaN or infinity in FORM, or NIL."
  (cond ((floatp form) (and (not (%finite-float-p form)) form))
        ((consp form) (or (%non-finite-float (car form)) (%non-finite-float (cdr form))))
        (t nil)))

(defun logic-atom-p (x)
  "Is X an atom (RELATION TERM...) with a non-reserved relation symbol?"
  (and (consp x)
       (symbolp (car x))
       (car x)
       (not (logic-variable-p (car x)))
       (not (reserved-name-p (car x)))
       (proper-list-p x)
       (every #'logic-term-p (cdr x))))

(defun ground-atom-p (x)
  "Is X a fact: an atom with no variables?"
  (and (logic-atom-p x) (notany #'logic-variable-p (cdr x))))

(defun atom-relation (atom) (car atom))
(defun atom-args (atom) (cdr atom))

(defun atom-variables (form)
  "The variables in FORM (an atom, literal or list of literals), first
occurrence first, each once."
  (let ((seen '()))
    (labels ((walk (x)
               (cond ((logic-variable-p x) (pushnew x seen))
                     ((consp x) (walk (car x)) (walk (cdr x))))))
      (walk form))
    (nreverse seen)))

(defun substitute-bindings (form bindings)
  "FORM with every variable bound in the alist BINDINGS replaced by its value."
  (cond ((logic-variable-p form)
         (let ((b (assoc form bindings)))
           (if b (cdr b) form)))
        ((consp form)
         (cons (substitute-bindings (car form) bindings)
               (substitute-bindings (cdr form) bindings)))
        (t form)))

(defun builtin-literal-p (x)
  "Is X a built-in literal: (= a b), (/= a b), (< a b), (<= a b), (> a b),
(>= a b), (glob PATTERN s) or (prefix PREFIX s)?

Semantics (all arguments bound when evaluated):
- = and /= compare with EQUAL. = may also bind: when one side is an unbound
  variable and the other is bound or a constant, the variable takes that value.
- <, <=, >, >= hold for two rationals (numerically: an integer and a ratio
  compare as numbers) or two strings (STRING< etc.); for any other pair they
  are false. A float in a rule or pattern was read with EXACT-FORM before it
  gets here.
- (glob P S): P and S are strings; P matches the whole of S; * matches any run
  of characters (including / and the empty run), ? exactly one character;
  every other character matches itself. False when either is not a string.
- (prefix P S): P and S are strings and S starts with P."
  (and (consp x)
       (symbolp (car x))
       (member (symbol-name (car x)) +builtin-names+ :test #'string=)
       (= (length x) 3)
       (every #'logic-term-p (cdr x))))

(defun %term-rank (x)
  (cond ((rationalp x) 0) ((stringp x) 1) (t 2)))

(defun %symbol-package-name (s)
  (let ((p (symbol-package s)))
    (if p (package-name p) "")))

(defun term< (a b)
  "The defined order on constants (see the file header)."
  (let ((ra (%term-rank a)) (rb (%term-rank b)))
    (cond ((/= ra rb) (< ra rb))
          ((= ra 0) (< a b))
          ((= ra 1) (and (string< a b) t))
          (t (let ((na (symbol-name a)) (nb (symbol-name b)))
               (cond ((string< na nb) t)
                     ((string< nb na) nil)
                     (t (and (string< (%symbol-package-name a) (%symbol-package-name b))
                             t))))))))

(defun %terms< (a b)
  "Lexicographic TERM< on two lists of terms; a proper prefix is smaller."
  (loop
    (cond ((null b) (return nil))
          ((null a) (return t))
          ((term< (car a) (car b)) (return t))
          ((term< (car b) (car a)) (return nil))
          (t (pop a) (pop b)))))

(defun fact< (a b)
  "The defined order on facts (see the file header)."
  (%terms< a b))

(defun %dedupe (list)
  "A fresh list of LIST without EQUAL duplicates, first occurrence kept."
  (let ((seen (make-hash-table :test 'equal :size (max 16 (length list)))) (out '()))
    (dolist (x list (nreverse out))
      (unless (gethash x seen)
        (setf (gethash x seen) t)
        (push x out)))))

(defun sort-facts (facts)
  "A fresh list of FACTS without EQUAL duplicates, sorted by FACT<."
  (stable-sort (%dedupe facts) #'fact<))
