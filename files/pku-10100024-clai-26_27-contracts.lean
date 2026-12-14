import Std.Internal.Do
import Std.Internal.ForIn.Lemmas
import Std.Tactic.BVDecide

/-! # Contracts — the Lean on the slides

Needs Lean 4 in the version v4.34.0-rc1 EXACTLY, and nothing else: no
Mathlib, no other library.  Contracts (`requires`, `ensures`,
`invariant`, `assert`) are new and experimental in that version, and
later versions changed them: from v4.35 the module is `Std.WP`, not
`Std.Internal.Do`, and some of the syntax is different.

How to run
* Locally: put this file in an empty folder next to a file named
  `lean-toolchain` that holds the one line
      leanprover/lean4:v4.34.0-rc1
  and open the folder in VS Code with the "Lean 4" extension, or run
  `lean contracts.lean` there.  Results of `#eval`/`#print` appear in the
  Infoview.
* The online editor https://live.lean-lang.org runs a newer Lean; this
  file does not check there.

The file has three parts.

1. The library.  `Clai.Sorting`: insertion sort with its two theorems.
   `Clai.Contracts`: the lecture's programs with their contracts.
2. The slides.  `-- Slide N` names the page of the deck the code appears
   on.  Each slide is in its own namespace, because a slide that shows a
   definition states it again under the same name as the library.  Where
   a slide shows a definition that does NOT verify, the lines before it
   (`#guard_msgs in`, with the message) tell Lean to expect exactly that
   error; delete them to see the error itself.
3. Class exercise 14.1, at the end.  Its definition reports an error
   until you complete it: that error is the exercise.

Every contract makes Lean print a warning that the tool is experimental.
Each part turns it off with `set_option mvcgen.warning false`; slide 9
shows the warning once.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- ============================================================
--  Part 1.  The library
-- ============================================================

/-! # A specification, and a program that satisfies it

The first genuinely verified software of the course. Insertion sort, with
its specification stated in two halves — because *either half alone is
satisfiable by a wrong program*:

* `isort xs` is **sorted** — satisfied by `fun _ => []`;
* `isort xs` is a **permutation** of `xs` — satisfied by `fun xs => xs`.

Only the conjunction pins the function down. That observation is the whole
content of L8's project milestone: a specification no wrong implementation
can violate is vacuous.

Sortedness is stated with the "head dominates the tail" formulation rather
than the pairwise one, because it makes the insertion lemma go through
without a case analysis on the tail's shape. Permutation is stated by
counting occurrences, which is easier to reason with than an inductive
permutation relation and is exactly as strong.
-/

namespace Clai.Sorting

/-! ## The program -/

/-- Insert `x` into an already-sorted list. -/
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

/-- Insertion sort. -/
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)

/-! ## Half one of the specification: sortedness -/

/-- `a` is below every element of the list. -/
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l

/-- A list is sorted when each head is below its whole tail. -/
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)

theorem LeAll.trans {a b : Nat} {l : List Nat}
    (hab : a ≤ b) : LeAll b l → LeAll a l := by
  induction l with
  | nil => intro _; trivial
  | cons c cs ih => intro h; exact ⟨Nat.le_trans hab h.left, ih h.right⟩

/-- Inserting an element no smaller than `a` keeps `a` below everything. -/
theorem LeAll.insert {a x : Nat} {l : List Nat}
    (hl : LeAll a l) (hax : a ≤ x) : LeAll a (Sorting.insert x l) := by
  induction l with
  | nil => exact ⟨hax, trivial⟩
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [Sorting.insert, h]; exact ⟨hax, hl⟩
    · simp [Sorting.insert, h]; exact ⟨hl.left, ih hl.right⟩

theorem sorted_insert {x : Nat} {l : List Nat} (h : Sorted l) :
    Sorted (insert x l) := by
  induction h with
  | nil => exact .cons trivial .nil
  | @cons a as hall hsorted ih =>
    by_cases hxa : x ≤ a
    · simp [insert, hxa]
      exact .cons ⟨hxa, LeAll.trans hxa hall⟩ (.cons hall hsorted)
    · simp [insert, hxa]
      exact .cons (LeAll.insert hall (Nat.le_of_lt (Nat.lt_of_not_le hxa))) ih

/-- **Half one, proved.** -/
theorem isort_sorted (xs : List Nat) : Sorted (isort xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact sorted_insert ih

/-! ## Half two: a permutation

Counting occurrences is a complete invariant for lists up to permutation,
and far easier to reason about than an inductive relation. -/

def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l

theorem count_insert (a x : Nat) (l : List Nat) :
    count a (insert x l) = (if a = x then 1 else 0) + count a l := by
  induction l with
  | nil => simp [insert, count]
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, count, h]
    · simp [insert, count, h, ih]; omega

/-- Two lists are equivalent up to permutation. -/
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys

/-- **Half two, proved.** -/
theorem isort_perm (xs : List Nat) : Perm xs (isort xs) := by
  intro a
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isort, count, count_insert, ih]

/-! ## The full specification -/

/-- The conjunction. Neither half alone determines `isort`. -/
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem isort_correct : IsSortOf isort :=
  fun xs => ⟨isort_sorted xs, isort_perm xs⟩

/-! ## Two wrong programs, each satisfying one half

These exist to be *caught*. L8's exercises run `plausible` against them. -/

/-- Sorted, but not a permutation. -/
def wrongEmpty (_ : List Nat) : List Nat := []

theorem wrongEmpty_sorted (xs : List Nat) : Sorted (wrongEmpty xs) := .nil

/-- A permutation, but not sorted. -/
def wrongId (xs : List Nat) : List Nat := xs

theorem wrongId_perm (xs : List Nat) : Perm xs (wrongId xs) := fun _ => rfl

/-! ## The bridge to testing: `Decidable` instances

`Sorted` and `Perm` are propositions; to *sample* them one needs to
*compute* them. This is L7's point cashed in: `Decidable` is exactly what
makes a proposition testable. The route is the honest one — a `Bool`
program, a theorem that it computes the proposition, and `decidable_of_iff`
to register the pair — so that a `plausible` run and `isort_correct` are
statements about the *same* predicate. -/

/-- Pairwise sortedness, as a program: linear, and the natural thing to run. -/
def sortedB : List Nat → Bool
  | []          => true
  | [_]         => true
  | a :: b :: l => a ≤ b && sortedB (b :: l)

/-- The program computes the proposition. The two formulations differ —
`Sorted` compares each head with its *whole* tail, `sortedB` only with the
next element — and transitivity (`LeAll.trans`) is what reconciles them. -/
theorem sortedB_iff : ∀ xs : List Nat, sortedB xs = true ↔ Sorted xs
  | []  => ⟨fun _ => .nil, fun _ => rfl⟩
  | [a] => ⟨fun _ => .cons trivial .nil, fun _ => rfl⟩
  | a :: b :: l => by
    have ih := sortedB_iff (b :: l)
    simp only [sortedB, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · intro ⟨hab, hs⟩
      cases hs with
      | cons hall hl => exact .cons ⟨hab, LeAll.trans hab hall⟩ (.cons hall hl)
    · intro h
      cases h with
      | cons hall hl => exact ⟨hall.left, hl⟩

instance (xs : List Nat) : Decidable (Sorted xs) :=
  decidable_of_iff _ (sortedB_iff xs)

/-- Permutation, as a program: compare the counts of every element that
occurs in either list. -/
def permB (xs ys : List Nat) : Bool :=
  (xs ++ ys).all (fun a => count a xs == count a ys)

theorem count_eq_zero_of_not_mem {a : Nat} :
    ∀ {l : List Nat}, a ∉ l → count a l = 0
  | [], _ => rfl
  | b :: l, h => by
    have hab : a ≠ b := fun e => h (e ▸ List.Mem.head _)
    have hl : a ∉ l := fun m => h (List.Mem.tail _ m)
    simp [count, hab, count_eq_zero_of_not_mem hl]

/-- The program computes the proposition. `Perm` quantifies over *all*
naturals; `permB` only looks at the elements present — and an element
absent from both lists has count `0` on both sides. -/
theorem permB_iff (xs ys : List Nat) : permB xs ys = true ↔ Perm xs ys := by
  simp only [permB, List.all_eq_true, beq_iff_eq, List.mem_append]
  constructor
  · intro h a
    by_cases hx : a ∈ xs
    · exact h a (.inl hx)
    · by_cases hy : a ∈ ys
      · exact h a (.inr hy)
      · rw [count_eq_zero_of_not_mem hx, count_eq_zero_of_not_mem hy]
  · intro h a _
    exact h a

instance (xs ys : List Nat) : Decidable (Perm xs ys) :=
  decidable_of_iff _ (permB_iff xs ys)

end Clai.Sorting

/-! # Contracts: the specification as part of the definition

The library of the contracts lecture.  A definition carries its start
condition (`requires`) and its goal (`ensures`); a `for` loop carries its
invariant; `assert` states a fact in the middle of a body.

## Where the proof lives

`def f … requires P ensures r => Q := body` expands (see
`Lean.Elab.Tactic.Do.Contract`) to the plain `def f := body` plus a
separate theorem

    @[spec] theorem f.spec : ⦃P⦄ f args ⦃fun r => Q⦄ := by
      vcgen [f] with (try finish); <the `where finally | spec` tactics>

So `#print axioms f` audits the program and `#print axioms f.spec` audits
the contract.  A `sorry` in `where finally` lands in `f.spec` only.

The feature is in Lean `v4.34.0-rc1`, this course's pin, under
`Std.Internal.Do`, and is experimental (`vcgen` warns on every use unless
`mvcgen.warning` is off).  Its limits in this pin: a contracted definition
may not call itself; only `for` takes an `invariant` (a `while` loop does
not); and an invariant cannot speak about an early `return`.

## The `for … invariant` binders

`for x in xs invariant pref suff a b => e`: `pref` and `suff` are the
items seen and the items left, mutable variables are referred to by name
inside `e` (they are not binders), and any further binder is an argument
of the assertion itself: the state of a `StateM`.
-/


namespace Clai.Contracts
set_option mvcgen.warning false

open Clai.Sorting

/-! ## 1. A contract on a definition -/

def half (n : Nat) : Id Nat
    requires n % 2 = 0
    ensures r => 2 * r = n
  := return n / 2

/-- A caller's contract is proved from `half.spec`, never from the body
of `half`: `half.spec` is `@[spec]`, so `vcgen` uses it at the call. -/
def quarter (n : Nat) : Id Nat
    requires n % 4 = 0
    ensures r => 4 * r = n
  := do
    let a ← half n
    half a

/-! ## 2. The midpoint, on 32-bit numbers

`(lo + hi) / 2` is the midpoint on `Nat`.  On `UInt32` the sum can pass
2^32 and wrap around; the contract of `midBad` cannot be proved (the
lecture shows the counterexample).  This one can. -/

def mid (lo hi : UInt32) : Id UInt32
    requires lo ≤ hi
    ensures r => lo ≤ r ∧ r ≤ hi
  := return lo + (hi - lo) / 2

/-! ## 3. A caller sees the contract only -/

/-- A weak contract: true, and of little use to a caller. -/
def absW (x : Int) : Id Int
    ensures r => 0 ≤ r
  := return if x < 0 then -x else x

/-- The same body under a contract that says what the result is. -/
def abs (x : Int) : Id Int
    ensures r => 0 ≤ r ∧ (r = x ∨ r = -x)
  := return if x < 0 then -x else x

def dist (a b : Int) : Id Int
    ensures r => r = 0 → a = b
  := abs (a - b)

/-! ## 4. Loops: the invariant is written on the loop -/

/-- The definition everybody knows.  It is the goal, not the program:
it takes exponentially many steps. -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

/-- The step check of `fibI`, as a fact about numbers. -/
theorem fib_step (k a b : Nat) (ha : a = fib k) (hb : b = fib (k + 1)) :
    b = fib (k + 1) ∧ a + b = fib (k + 2) := by
  constructor
  · exact hb
  · rw [ha, hb]
    rfl

/-- `n` additions. -/
def fibI (n : Nat) : Id Nat
    ensures r => r = fib n
  := do
    let mut a := 0
    let mut b := 1
    for _ in List.range n invariant pref _ =>
        a = fib pref.length ∧ b = fib (pref.length + 1) do
      (a, b) := (b, a + b)
    return a
where finally
  | spec =>
    case vc1 => simp [fib]
    case vc3 pref cur suff h s inv =>
      obtain ⟨ha, hb⟩ := inv
      simp [fib, ← ha, ← hb]

/-- The exit check of `majority`, as a fact about lists. -/
theorem majority_exit (xs : List Nat) (c k : Nat)
    (h : ∀ m, m ≠ c → 2 * xs.count m + k ≤ xs.length)
    (m : Nat) (hm : 2 * xs.count m > xs.length) : c = m := by
  by_cases hc : m = c
  · exact hc.symm
  · have := h m hc
    omega

/-- Boyer and Moore's vote: one pass, two variables.  `c` is the
candidate and `k` its lead.  If some value fills more than half of the
list, the result is that value. -/
def majority (xs : List Nat) : Id Nat
    ensures r => ∀ m, 2 * xs.count m > xs.length → r = m
  := do
    let mut c := 0
    let mut k := 0
    for x in xs invariant pref _ =>
        2 * pref.count c ≤ pref.length + k ∧
        ∀ m, m ≠ c → 2 * pref.count m + k ≤ pref.length do
      if k = 0 then
        c := x
        k := 1
      else if x = c then k := k + 1
      else k := k - 1
    return c

/-! ## 5. Contracts that say too little -/

/-- Verified, and not a sorting program. -/
def sortE (xs : List Nat) : Id (List Nat)
    ensures r => Sorted r
  := return []
where finally
  | spec => exact Sorted.nil

/-- Verified, because nobody can call it. -/
def magic (n : Nat) : Id Nat
    requires n < 0
    ensures r => r = 42
  := return 0

/-! ## 6. Data behind a model: a queue made of two lists

`push` adds at the head of `back`; `pop` takes from the head of `front`
and, when `front` runs out, reverses `back` once.  The contracts speak
about `model`, the list the queue stands for. -/

structure Queue where
  front : List Nat
  back : List Nat

@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse

/-- The condition every operation keeps: an empty `front` means an empty
queue.  It is what makes `peek` right. -/
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []

def Queue.empty : Queue := ⟨[], []⟩

def push (q : Queue) (x : Nat) : Id Queue
    requires q.Valid
    ensures r => r.Valid ∧ r.model = q.model ++ [x]
  := return if q.front = [] then ⟨[x], []⟩ else ⟨q.front, x :: q.back⟩

def peek (q : Queue) : Id (Option Nat)
    requires q.Valid
    ensures r => r = q.model.head?
  := return q.front.head?
where finally
  | spec => case vc1 h =>
      cases hf : q.front with
      | nil => simp [Queue.model, hf, h hf]
      | cons x f => simp [Queue.model, hf]

def pop (q : Queue) : Id (Option (Nat × Queue))
    requires q.Valid
    ensures
      | some (x, r) => r.Valid ∧ q.model = x :: r.model
      | none => q.model = []
  := match q.front with
    | [] => return none
    | [x] => return some (x, ⟨q.back.reverse, []⟩)
    | x :: f => return some (x, ⟨f, q.back⟩)

/-- Verified from the three contracts; no list is reversed in the proof. -/
def firstOfTwo (q : Queue) : Id (Option Nat)
    requires q.Valid ∧ q.model = []
    ensures r => r = some 1
  := do
    let q ← push q 1
    let q ← push q 2
    peek q

/-! ## 7. State and failure: an account

The state is the balance.  `old` names the balance at the start, so that
the goal can compare the two. -/

def deposit (k old : Nat) : StateM Nat Unit
    requires s => s = old
    ensures _ s => s = old + k
  := modify (· + k)

def withdraw (k old : Nat) : StateT Nat (Except String) Unit
    requires s => s = old ∧ k ≤ old
    ensures _ s => s + k = old
  := do
    let b ← get
    if b < k then throw "no funds"
    set (b - k)

/-! ## 8. Earlier examples, kept for the exercises -/

/-! ### `ensures` by cases on the result -/

/-- The postcondition may match on the shape of the result. -/
def headOr (xs : List Nat) : Id (Option Nat)
    ensures
      | some r => xs ≠ [] ∧ r ∈ xs
      | none   => xs = []
  := match xs with
    | []     => return none
    | y :: _ => return some y

/-! ### `assert` inside the body

An `assert` is a verification condition at that point in the program. With
a precondition strong enough to justify it, it costs nothing. -/

def clamp (n : Nat) : Id Nat
    ensures r => r ≤ 10
  := do
    let m := if n > 10 then 10 else n
    assert m ≤ 10
    return m

/-! ### A loop, with its invariant attached to the `for`

This is the shape the whole course has been building toward: the loop
carries the one thing a machine cannot infer, in the place where it is
needed. -/

def sumList (xs : List Nat) : Id Nat
    ensures r => r = xs.sum
  := do
    let mut t := 0
    for x in xs invariant pref _ => t = pref.sum do
      t := t + x
    return t

/-- The same loop with the loops lecture's invariant, indexed by what *remains*. -/
def sumList' (xs : List Nat) : Id Nat
    ensures r => r = xs.sum
  := do
    let mut t := 0
    for x in xs invariant _ suff => t + suff.sum = xs.sum do
      t := t + x
    return t

/-- A second loop whose invariant is not the postcondition. -/
def maxList (xs : List Nat) : Id Nat
    ensures r => ∀ x ∈ xs, x ≤ r
  := do
    let mut m := 0
    for x in xs invariant pref _ => ∀ y ∈ pref, y ≤ m do
      m := max m x
    return m

/-! ### Contracts over an effect

`requires` may talk about the initial state, `ensures` about the result and
the final state. This is the sentence the course has been building toward,
and it is one declaration. -/

def sumIntoState (xs : List Nat) : StateM Nat Unit
    requires s => s = 0
    ensures _ s => s = xs.sum
  := do
    for x in xs invariant pref _ s => s = pref.sum do
      modify (· + x)

/-- Failure is a layer, as in the monads lecture; the contract's `requires` is what rules
it out. -/
def safeDiv (a b : Nat) : Except String Nat
    requires b ≠ 0
    ensures r => r = a / b
  := do
    if b = 0 then throw "division by zero"
    return a / b

/-! ### `where finally`: the residue

Not every verification condition closes automatically. The ones that do not
are named, and discharged in a `where finally | spec => …` section — which
is a proof, in the ordinary sense, attached to the definition. -/

theorem sum_range (n : Nat) : 2 * (List.range (n + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.sum_append]
    simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
    have h : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
      simp [Nat.succ_mul, Nat.mul_succ]; omega
    omega

def sumTo (n : Nat) : Id Nat
    ensures r => 2 * r = n * (n + 1)
  := do
    let mut t := 0
    for i in List.range (n + 1) invariant pref _ => t = pref.sum do
      t := t + i
    return t
where finally
  | spec => case vc2 t ht => simpa [ht] using sum_range n

/-! ### One program, end to end

`requires`, two `let mut`s, a `for` with its invariant, an `assert`, and a
residue that is real mathematics — two division lemmas — in `where
finally`. The contract says `r` is the floor of the average. -/

def mean (xs : List Nat) : Id Nat
    requires xs ≠ []
    ensures r => r * xs.length ≤ xs.sum ∧ xs.sum < (r + 1) * xs.length
  := do
    let mut t := 0
    let mut n := 0
    for x in xs invariant pref _ => t = pref.sum ∧ n = pref.length do
      t := t + x
      n := n + 1
    assert n ≠ 0
    return t / n
where finally
  | spec => case vc3 hne tn hinv hn =>
      obtain ⟨ht, hn'⟩ := hinv
      simp only [Std.Internal.ForIn.toList_list] at ht hn'
      rw [← hn', ← ht]
      exact ⟨Nat.div_mul_le_self _ _,
             by rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.pos_of_ne_zero hn)⟩

/-! ### Milestone 4: the course's artifact, intrinsically

The specification lecture proved insertion sort correct extrinsically: `isort` was one
declaration and `isort_correct` another. Here the guarantee is part of the
interface, and the proof is that lecture's, cited by name. Nothing is proved twice. -/

def isortC (xs : List Nat) : Id (List Nat)
    ensures r => Sorted r ∧ Perm xs r
  := return isort xs
where finally
  | spec => case vc1 => exact ⟨isort_sorted xs, isort_perm xs⟩

end Clai.Contracts

-- ============================================================
--  Part 2.  The slides
-- ============================================================

-- Slide 6 — requires and ensures

namespace Slide06
set_option mvcgen.warning false

def half (n : Nat) : Id Nat
    requires n % 2 = 0
    ensures r => 2 * r = n
  := return n / 2

#eval half 8    -- 4
#eval half 7    -- 3   the program runs; the contract promises nothing

end Slide06

-- Slide 8 — The theorem, and two audits

namespace Slide08
set_option mvcgen.warning false
def half (n : Nat) : Id Nat
    requires n % 2 = 0
    ensures r => 2 * r = n
  := return n / 2

-- The contract became a theorem, named after the definition.
#check @half.spec
-- half.spec : ∀ (n : Nat),
--   ⦃ n % 2 = 0 ⦄ half n ⦃ fun r => 2 * r = n ⦄

-- Two names, two questions: what does the program rest on,
-- and what does the proof of its contract rest on?
#print axioms half
-- 'half' does not depend on any axioms
#print axioms half.spec
-- 'half.spec' depends on axioms:
--   [propext, Classical.choice, Quot.sound]

end Slide08

-- Slide 9 — Experimental

namespace Slide09

--[
/-- warning: The `vcgen` tactic is an experimental drop-in replacement for `mvcgen` that will eventually replace it. Avoid using it in production projects. -/
#guard_msgs in
--]
def double (n : Nat) : Id Nat
    ensures r => r = 2 * n
  := return n + n

-- warning: The `vcgen` tactic is an experimental drop-in replacement
-- for `mvcgen` that will eventually replace it. Avoid using it in
-- production projects.

-- From here on the warning is switched off:
set_option mvcgen.warning false

end Slide09

-- Slide 11 — A call must make requires true

namespace Slide11
set_option mvcgen.warning false
def half (n : Nat) : Id Nat
    requires n % 2 = 0
    ensures r => 2 * r = n
  := return n / 2

--[
/--
error: unproved verification conditions for the contract of `bump`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
n : Nat
⊢ (n + 1) % 2 = 0
-/
#guard_msgs in
--]
def bump (n : Nat) : Id Nat
    ensures r => 2 * r = n + 1
  := half (n + 1)

-- error: unproved verification conditions for the contract of `bump`
--   case vc1
--   n : Nat
--   ⊢ (n + 1) % 2 = 0

end Slide11

-- Slide 13 — The contract finds the bug

namespace Slide13
set_option mvcgen.warning false

--[
/--
error: unproved verification conditions for the contract of `midBad`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
lo hi : UInt32
a✝ : lo ≤ hi
⊢ lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi
-/
#guard_msgs in
--]
def midBad (lo hi : UInt32) : Id UInt32
    requires lo ≤ hi
    ensures r => lo ≤ r ∧ r ≤ hi
  := return (lo + hi) / 2

-- error: unproved verification conditions for the contract of `midBad`
--   lo hi : UInt32
--   h : lo ≤ hi
--   ⊢ lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi

#eval (3000000000 + 4000000000 : UInt32) / 2     -- 1352516352

end Slide13

-- Slide 14 — A counterexample, and the repair

namespace Slide14
set_option mvcgen.warning false

--[
/--
error: The prover found a counterexample, consider the following assignment:
hi = 4294967295
lo = 4294967295
-/
#guard_msgs in
--]
example (lo hi : UInt32) (h : lo ≤ hi) :
    lo ≤ (lo + hi) / 2 ∧ (lo + hi) / 2 ≤ hi := by
  bv_decide
-- error: The prover found a counterexample, consider the following
-- assignment:
--   hi = 4294967295
--   lo = 4294967295

def mid (lo hi : UInt32) : Id UInt32
    requires lo ≤ hi
    ensures r => lo ≤ r ∧ r ≤ hi
  := return lo + (hi - lo) / 2              -- verified

#eval mid 3000000000 4000000000             -- 3500000000

end Slide14

-- Slide 15 — A correct caller that does not verify

namespace Slide15
set_option mvcgen.warning false

def absW (x : Int) : Id Int
    ensures r => 0 ≤ r
  := return if x < 0 then -x else x

--[
/--
error: unproved verification conditions for the contract of `dist`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
a b a✝¹ : Int
a✝ : 0 ≤ a✝¹
x✝ : a✝¹ = 0
⊢ a = b
-/
#guard_msgs in
--]
def dist (a b : Int) : Id Int
    ensures r => r = 0 → a = b
  := absW (a - b)

-- error: unproved verification conditions for the contract of `dist`
--   a b d : Int
--   h₁ : 0 ≤ d
--   h₂ : d = 0
--   ⊢ a = b

end Slide15

-- Slide 17 — A contract that says what the result is

namespace Slide17
set_option mvcgen.warning false

def abs (x : Int) : Id Int
    ensures r => 0 ≤ r ∧ (r = x ∨ r = -x)
  := return if x < 0 then -x else x

def dist (a b : Int) : Id Int
    ensures r => r = 0 → a = b
  := abs (a - b)                             -- verified

-- At the call the tool now knows
--   h₁ : 0 ≤ d ∧ (d = a - b ∨ d = -(a - b))
--   h₂ : d = 0
-- and a = b follows.

end Slide17

-- Slide 18 — assert: what is known at this point?

namespace Slide18
set_option mvcgen.warning false
def absW (x : Int) : Id Int
    ensures r => 0 ≤ r
  := return if x < 0 then -x else x

--[
/--
error: unproved verification conditions for the contract of `probe`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
a✝² : Int
a✝¹ a✝ : 0 ≤ a✝²
⊢ a✝² = 3
-/
#guard_msgs in
--]
def probe : Id Int
    ensures r => 0 ≤ r
  := do
    let v ← absW 3
    assert 0 ≤ v      -- holds: the contract of absW says so
    assert v = 3      -- open: the contract does not say so
    return v

-- error: unproved verification conditions for the contract of `probe`
--   v : Int
--   h : 0 ≤ v
--   ⊢ v = 3

end Slide18

-- Slide 20 — A fast program with a slow goal

namespace Slide20
set_option mvcgen.warning false

def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

--[
#guard_msgs (drop error) in
--]
def fibI (n : Nat) : Id Nat
    ensures r => r = fib n
  := do
    let mut a := 0
    let mut b := 1
    for _ in List.range n invariant pref _ =>
        a = fib pref.length ∧ b = fib (pref.length + 1) do
      (a, b) := (b, a + b)
    return a

#eval fibI 90      -- 2880067194370816120

end Slide20

-- Slide 22 — The two checks that are left

namespace Slide22
set_option mvcgen.warning false
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

-- On entry: nothing seen, a = 0 and b = 1.
example : 0 = fib 0 ∧ 1 = fib 1 := by
  simp [fib]

-- The body keeps it: k items seen, and the pair moves one place.
example (k a b : Nat) (ha : a = fib k) (hb : b = fib (k + 1)) :
    b = fib (k + 1) ∧ a + b = fib (k + 2) := by
  constructor
  · exact hb
  · -- ⊢ a + b = fib (k + 2)
    rw [ha, hb]
    -- ⊢ fib k + fib (k + 1) = fib (k + 2)
    rfl

end Slide22

-- Slide 23 — The proof goes where the checks are

namespace Slide23
set_option mvcgen.warning false
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib n + fib (n + 1)

def fibI (n : Nat) : Id Nat
    ensures r => r = fib n
  := do
    let mut a := 0
    let mut b := 1
    for _ in List.range n invariant pref _ =>
        a = fib pref.length ∧ b = fib (pref.length + 1) do
      (a, b) := (b, a + b)
    return a
where finally
  | spec =>
    case vc1 => simp [fib]
    case vc3 pref cur suff h s inv =>
      obtain ⟨ha, hb⟩ := inv
      simp [fib, ← ha, ← hb]

end Slide23

-- Slide 25 — The vote, with its contract

namespace Slide25
set_option mvcgen.warning false

def majority (xs : List Nat) : Id Nat
    ensures r => ∀ m, 2 * xs.count m > xs.length → r = m
  := do
    let mut c := 0
    let mut k := 0
    for x in xs invariant pref _ =>
        2 * pref.count c ≤ pref.length + k ∧
        ∀ m, m ≠ c → 2 * pref.count m + k ≤ pref.length do
      if k = 0 then
        c := x
        k := 1
      else if x = c then k := k + 1
      else k := k - 1
    return c

#eval majority [2, 7, 2, 2, 5, 2, 2]     -- 2

end Slide25

-- Slide 26 — Why the invariant gives the goal

namespace Slide26
set_option mvcgen.warning false

-- At exit the invariant speaks about the whole list.
theorem majority_exit (xs : List Nat) (c k : Nat)
    (h : ∀ m, m ≠ c → 2 * xs.count m + k ≤ xs.length)
    (m : Nat) (hm : 2 * xs.count m > xs.length) : c = m := by
  by_cases hc : m = c
  · exact hc.symm
  · -- hc   : ¬m = c
    have := h m hc
    -- this : 2 * xs.count m + k ≤ xs.length
    -- hm   : 2 * xs.count m > xs.length
    omega

end Slide26

-- Slide 27 — Forget the lead, and a check stays open

namespace Slide27
set_option mvcgen.warning false

--[
#guard_msgs (drop error) in
--]
def majority' (xs : List Nat) : Id Nat
    ensures r => ∀ m, 2 * xs.count m > xs.length → r = m
  := do
    let mut c := 0
    let mut k := 0
    for x in xs invariant pref _ =>
        ∀ m, m ≠ c → 2 * pref.count m ≤ pref.length do
      if k = 0 then
        c := x
        k := 1
      else if x = c then k := k + 1
      else k := k - 1
    return c
-- one of the two open checks, on the path  k ≠ 0, x ≠ c :
--   inv : ∀ m, m ≠ c → 2 * pref.count m ≤ pref.length
--   ⊢ ∀ m, m ≠ c → 2 * (pref ++ [x]).count m ≤ pref.length + 1

end Slide27

-- Slide 29 — Verified, and not a sorting program

namespace Slide29
open Clai.Sorting
set_option mvcgen.warning false

def sortE (xs : List Nat) : Id (List Nat)
    ensures r => Sorted r
  := return []
where finally
  | spec => exact Sorted.nil

#eval sortE [3, 1, 2]      -- []

-- The contract must also say what happens to the items:
--     ensures r => Sorted r ∧ Perm xs r
-- Then the check that is left cannot be closed:
--     ⊢ Sorted [] ∧ Perm xs []

end Slide29

-- Slide 30 — Verified, because nobody can call it

namespace Slide30
set_option mvcgen.warning false

def magic (n : Nat) : Id Nat
    requires n < 0
    ensures r => r = 42
  := return 0                                -- verified

--[
/--
error: unproved verification conditions for the contract of `useMagic`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
⊢ 7 < 0
-/
#guard_msgs in
--]
def useMagic : Id Nat
    ensures r => r = 42
  := magic 7

-- error: unproved verification conditions for the contract of `useMagic`
--   case vc1
--   ⊢ 7 < 0

end Slide30

-- Slide 31 — A caller is a test of a contract

namespace Slide31
open Clai.Sorting Clai.Contracts
set_option mvcgen.warning false

def testHalf : Id Nat
    ensures r => r = 4
  := half 8                -- verified: the contract fixes the result

--[
/--
error: unproved verification conditions for the contract of `testSort`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
a✝¹ : List Nat
a✝ : Sorted a✝¹
⊢ a✝¹ = [1, 2, 3]
-/
#guard_msgs in
--]
def testSort : Id (List Nat)
    ensures r => r = [1, 2, 3]
  := sortE [3, 1, 2]

-- error: unproved verification conditions for the contract of `testSort`
--   r : List Nat
--   h : Sorted r
--   ⊢ r = [1, 2, 3]

end Slide31

-- Slide 33 — The model, and what stays true

namespace Slide33
set_option mvcgen.warning false

structure Queue where
  front : List Nat
  back : List Nat

-- the list that the queue stands for
@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse

-- kept by every operation: an empty front means an empty queue
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []

#eval (Queue.mk [1, 2] [4, 3]).model      -- [1, 2, 3, 4]

end Slide33

-- Slide 34 — Contracts about the model

namespace Slide34
set_option mvcgen.warning false
structure Queue where
  front : List Nat
  back : List Nat
@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []

def push (q : Queue) (x : Nat) : Id Queue
    requires q.Valid
    ensures r => r.Valid ∧ r.model = q.model ++ [x]
  := return if q.front = [] then ⟨[x], []⟩
            else ⟨q.front, x :: q.back⟩

def pop (q : Queue) : Id (Option (Nat × Queue))
    requires q.Valid
    ensures
      | some (x, r) => r.Valid ∧ q.model = x :: r.model
      | none => q.model = []
  := match q.front with
    | [] => return none
    | [x] => return some (x, ⟨q.back.reverse, []⟩)
    | x :: f => return some (x, ⟨f, q.back⟩)

end Slide34

-- Slide 35 — The check that needs Valid

namespace Slide35
set_option mvcgen.warning false
structure Queue where
  front : List Nat
  back : List Nat
@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []

def peek (q : Queue) : Id (Option Nat)
    requires q.Valid
    ensures r => r = q.model.head?
  := return q.front.head?
where finally
  | spec => case vc1 h =>
      -- h : q.Valid
      -- ⊢ q.front.head? = q.model.head?
      cases hf : q.front with
      | nil =>                   -- h hf : q.back = []
        simp [Queue.model, hf, h hf]
      | cons x f =>
        simp [Queue.model, hf]

end Slide35

-- Slide 36 — Without Valid

namespace Slide36
set_option mvcgen.warning false
structure Queue where
  front : List Nat
  back : List Nat
@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []

--[
/--
error: unproved verification conditions for the contract of `peekBad`; discharge them in a `where finally | spec => ...` section of the definition
case vc1
q : Queue
⊢ q.front.head? = q.model.head?
-/
#guard_msgs in
--]
def peekBad (q : Queue) : Id (Option Nat)
    ensures r => r = q.model.head?
  := return q.front.head?

-- error: unproved verification conditions for the contract of `peekBad`
--   q : Queue
--   ⊢ q.front.head? = q.model.head?

-- A queue that is not valid shows why it stays open.
#eval (Queue.mk [] [5]).model.head?     -- some 5
#eval (Queue.mk [] [5]).front.head?     -- none

end Slide36

-- Slide 37 — A caller that never sees two lists

namespace Slide37
set_option mvcgen.warning false
structure Queue where
  front : List Nat
  back : List Nat
@[grind] def Queue.model (q : Queue) : List Nat :=
  q.front ++ q.back.reverse
@[grind] def Queue.Valid (q : Queue) : Prop :=
  q.front = [] → q.back = []
def push (q : Queue) (x : Nat) : Id Queue
    requires q.Valid
    ensures r => r.Valid ∧ r.model = q.model ++ [x]
  := return if q.front = [] then ⟨[x], []⟩ else ⟨q.front, x :: q.back⟩
def peek (q : Queue) : Id (Option Nat)
    requires q.Valid
    ensures r => r = q.model.head?
  := return q.front.head?
where finally
  | spec => case vc1 h =>
      cases hf : q.front with
      | nil => simp [Queue.model, hf, h hf]
      | cons x f => simp [Queue.model, hf]

def firstOfTwo (q : Queue) : Id (Option Nat)
    requires q.Valid ∧ q.model = []
    ensures r => r = some 1
  := do
    let q₁ ← push q 1
    let q₂ ← push q₁ 2
    peek q₂

-- What the tool knows after each call, from the contracts alone:
--   q₁.Valid ∧ q₁.model = q.model ++ [1]
--   q₂.Valid ∧ q₂.model = q₁.model ++ [2]
--   r = q₂.model.head?

#eval firstOfTwo ⟨[], []⟩      -- some 1

end Slide37

-- Slide 38 — A contract about a state

namespace Slide38
set_option mvcgen.warning false

-- The state is the balance.  `old` names the balance at the start.
def deposit (k old : Nat) : StateM Nat Unit
    requires s => s = old
    ensures _ s => s = old + k
  := modify (· + k)

#eval (deposit 5 10).run 10      -- ((), 15)

#check @deposit.spec
-- deposit.spec : ∀ (k old : Nat),
--   ⦃ fun s => s = old ⦄ deposit k old
--   ⦃ fun x s => s = old + k ⦄

end Slide38

-- Slide 39 — A start condition rules out failure

namespace Slide39
set_option mvcgen.warning false

def withdraw (k old : Nat) : StateT Nat (Except String) Unit
    requires s => s = old ∧ k ≤ old
    ensures _ s => s + k = old
  := do
    let b ← get
    if b < k then throw "no funds"
    set (b - k)

-- Without  k ≤ old  one check is left: the path that fails.
--   h₁ : s = old
--   h₂ : s < k
--   ⊢ ⊥

end Slide39

-- Slide 40 — The sorting program, with its contract

namespace Slide40
open Clai.Sorting
set_option mvcgen.warning false

def isortC (xs : List Nat) : Id (List Nat)
    ensures r => Sorted r ∧ Perm xs r
  := return isort xs
where finally
  | spec => case vc1 => exact ⟨isort_sorted xs, isort_perm xs⟩

#eval (isortC [5, 2, 9, 1]).run      -- [1, 2, 5, 9]

#print axioms isortC.spec
-- 'isortC.spec' depends on axioms:
--   [propext, Classical.choice, Quot.sound]

end Slide40

-- Slide 41 — What this version cannot do

namespace Slide41
set_option mvcgen.warning false

--[
/--
error: failed to synthesize instance of type class
  Std.Internal.Do.WP (List Nat → Id Nat) ?m.4 Prop ?m.11

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
---
error: Invalid 'spec': target was neither a Hoare triple specification nor a 'simp' lemma
---
error: vcgen: could not determine the program type of the goal
-/
#guard_msgs in
--]
def lenM : List Nat → Id Nat
    ensures r => True
  | [] => return 0
  | _ :: xs => do
      let r ← lenM xs
      return r + 1

-- error: vcgen: could not determine the program type of the goal

end Slide41

-- Slide 43 — The hole, in Lean

namespace Slide43
set_option mvcgen.warning false

--[
/-- warning: declaration uses `sorry` -/
#guard_msgs in
--]
def leaky (n : Nat) : Id Nat
    ensures r => r = n + 1
  := return n                    -- the contract is false
where finally
  | spec => sorry

#eval leaky 3                    -- 3, and the contract promised 4

#print axioms leaky
-- 'leaky' does not depend on any axioms
#print axioms leaky.spec
-- 'leaky.spec' depends on axioms:
--   [propext, sorryAx, Classical.choice, Quot.sound]

end Slide43

-- ============================================================
--  Part 3.  Class exercise 14.1 — is there a majority?
-- ============================================================

namespace Exercise
open Clai.Contracts
set_option mvcgen.warning false

-- `majority xs` (in the library above) returns the value that fills more
-- than half of `xs`, if there is one.  If there is none, its contract
-- says nothing about the result.
#eval majority [2, 7, 2, 2, 5, 2, 2]     -- 2
#eval majority [1, 2, 3]                 -- 3

-- Complete `hasMajority` so that it verifies against its contract.  Use
-- `majority` through its contract only, and do not call `List.count` in
-- a program: `count` is for contracts.  You may define other programs,
-- each with its own contract.
def hasMajority (xs : List Nat) : Id Bool
    ensures r => r = true ↔ ∃ m, 2 * xs.count m > xs.length
  := do
    return false

end Exercise
