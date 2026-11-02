import Plausible

/-! # Specification and testing — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and one library, `plausible`, for the
testing slides (`#test` and the `plausible` tactic).

How to run
* Online: https://live.lean-lang.org, with the Mathlib version selected
  (Mathlib includes `plausible`).
* Or locally, in a Lake project that requires
  https://github.com/leanprover-community/plausible : open this file in
  VS Code with the "Lean 4" extension, or run `lake env lean
  specification.lean`.  Results of `#eval`/`#check`/`#print` appear in the
  Infoview; errors are underlined, and the ones marked
  `#guard_msgs(drop error)` are expected.

`-- Slide N` names the page of the deck the code appears on.  Blocks marked
"support" are definitions from the course library that the slides use but
do not show.  Each slide sits in its own `namespace`, so a name one slide
introduces does not clash with the next.  `plausible` samples at random:
the counterexamples it reports vary from run to run.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- support: insertion sort, its specification and proof, two wrong
-- programs, and the Bool versions of Sorted and Perm (Clai.Sorting)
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

-- support: subsets as predicates, and ⊑ (Clai.Sets)
namespace Clai.Sets

/-- `ps(S)`, the powerset of `S` — Fig. 13.1(1). Note the sort: a subset is
a *predicate*, so `ps S : Type` even though its inhabitants are in `Prop`. -/
abbrev PS (S : Type) : Type := S → Prop

namespace PS

/-- `element(S,x,V) := V x` — Fig. 13.1(2). Membership is *application*. -/
def Mem {S : Type} (V : PS S) (x : S) : Prop := V x

instance {S : Type} : Membership S (PS S) := ⟨Mem⟩

/-- `{x : S | P x}`, the set-comprehension sugar of Fig. 13.2. -/
def sep {S : Type} (P : S → Prop) : PS S := P

@[inherit_doc] notation "{" x " | " p "}" => sep (fun x => p)

/-- Fig. 13.3(1), `ε-in`: it is the identity, because `x ε {x | P x}` is
β-equal to `P x`. Nothing needs doing. -/
theorem mem_sep {S : Type} {P : S → Prop} {y : S} (h : P y) : y ∈ sep P := h

/-- Fig. 13.3(2), `ε-el`: likewise the identity. -/
theorem sep_mem {S : Type} {P : S → Prop} {y : S} (h : y ∈ sep P) : P y := h

/-! ## Inclusion, equality, and the operations of Fig. 13.2 -/

/-- `⊆(S,V,W) := ∀x:S. (x ε V ⇒ x ε W)` — Fig. 13.1(3). Note the *guard*:
the quantifier ranges over the type `S`, not over `V`. -/
def Subs {S : Type} (V W : PS S) : Prop := ∀ x : S, x ∈ V → x ∈ W

@[inherit_doc] infix:50 " ⊑ " => Subs

/-- `IS(S,V,W) := V ⊆ W ∧ W ⊆ V` — Fig. 13.2(2), subset-equality. -/
def IS {S : Type} (V W : PS S) : Prop := V ⊑ W ∧ W ⊑ V

def union {S : Type} (V W : PS S) : PS S := fun x => x ∈ V ∨ x ∈ W
def inter {S : Type} (V W : PS S) : PS S := fun x => x ∈ V ∧ x ∈ W
def diff  {S : Type} (V W : PS S) : PS S := fun x => x ∈ V ∧ ¬ (x ∈ W)
def compl {S : Type} (V : PS S)   : PS S := fun x => ¬ (x ∈ V)

/-- `∅(S) := {x : S | ⊥}` — Fig. 13.6(1). Note there is one empty set *per
type*, not one absolutely. -/
def empty (S : Type) : PS S := fun _ => False

/-- `full-set(S) := {x : S | ¬⊥}` — Fig. 13.6(2). -/
def full (S : Type) : PS S := fun _ => True

/-! ## Two small results, following Figs. 13.7 and 13.4 -/

/-- Fig. 13.7: `∅ ⊆ V ⊆ full-set(S)`, for every subset `V`. -/
theorem empty_subs {S : Type} (V : PS S) : empty S ⊑ V :=
  fun _ h => h.elim

theorem subs_full {S : Type} (V : PS S) : V ⊑ full S :=
  fun _ _ => trivial

/-- Fig. 13.4: for all subsets `V` and `W`, if `V ⊆ Wᶜ` then `V \ W = V`. -/
theorem diff_eq_of_subs_compl {S : Type} (V W : PS S) (u : V ⊑ compl W) :
    IS (diff V W) V :=
  ⟨fun _ v => v.left,                       -- lines (1)–(4): always true
   fun x v => ⟨v, u x v⟩⟩                   -- lines (5)–(10): needs `u`

/-! ## Extensionality needs an axiom (Fig. 13.5)

Subset-equality `IS V W` — mutual inclusion — does *not* by itself give the
Leibniz equality `V = W`. The book adds an axiom for it (Fig. 13.5). Lean
derives it instead from two of its three primitive constants, and
`#print axioms` shows which. -/
theorem ext {S : Type} {V W : PS S} (h : ∀ x, x ∈ V ↔ x ∈ W) : V = W :=
  funext (fun x => propext (h x))

theorem ext_of_IS {S : Type} {V W : PS S} (h : IS V W) : V = W :=
  ext (fun x => ⟨fun k => h.left x k, fun k => h.right x k⟩)

end PS
end Clai.Sets

/-! ## Slide 4 — Insertion sort -/

namespace Slide04
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys

def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)

#eval isort [3, 1, 2]           -- [1, 2, 3]
#eval isort [5, 2, 9, 1, 5]     -- [1, 2, 5, 5, 9]
end Slide04

/-! ## Slide 8 — The specification, in Lean -/

namespace Slide08
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l

inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)

def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l

def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys

def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)
end Slide08

/-! ## Slide 11 — Two wrong programs, in Lean -/

namespace Slide11
open Clai.Sorting

def wrongEmpty (_ : List Nat) : List Nat := []
def wrongId    (xs : List Nat) : List Nat := xs

theorem wrongEmpty_sorted (xs : List Nat) :
    Sorted (wrongEmpty xs) := .nil
theorem wrongId_perm (xs : List Nat) :
    Perm xs (wrongId xs) := fun _ => rfl

example : ¬ IsSortOf wrongEmpty :=
  fun h => absurd ((h [0]).2 0) (by decide)
example : ¬ IsSortOf wrongId :=
  fun h => absurd (h [1, 0]).1 (by decide)
end Slide11

/-! ## Slide 13 — Refinement, in Lean -/

namespace Slide13
open Clai.Sorting Clai.Sets

def IsPermOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Perm xs (f xs)

theorem isSortOf_refines : IsSortOf ⊑ IsPermOf :=
  fun f h xs => (h xs).2

example : ¬ (IsPermOf ⊑ IsSortOf) :=
  fun h => absurd ((h wrongId wrongId_perm) [1, 0]).1 (by decide)
end Slide13

/-! ## Slide 16 — `leAll_trans` -/

namespace Slide16
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem leAll_trans (hab : a ≤ b) (h : LeAll b l) : LeAll a l := by
  induction l with
  | nil => trivial
  | cons c cs ih => exact ⟨Nat.le_trans hab h.1, ih h.2⟩
end Slide16

/-! ## Slide 17 — `leAll_insert` -/

namespace Slide17
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem leAll_insert (hl : LeAll a l) (hax : a ≤ x) :
    LeAll a (insert x l) := by
  induction l with
  | nil => exact ⟨hax, trivial⟩
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; exact ⟨hax, hl⟩
    · simp [insert, h]; exact ⟨hl.1, ih hl.2⟩
end Slide17

/-! ## Slide 19 — `sorted_insert` -/

namespace Slide19
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem leAll_trans (hab : a ≤ b) (h : LeAll b l) : LeAll a l := by
  induction l with
  | nil => trivial
  | cons c cs ih => exact ⟨Nat.le_trans hab h.1, ih h.2⟩

theorem leAll_insert (hl : LeAll a l) (hax : a ≤ x) :
    LeAll a (insert x l) := by
  induction l with
  | nil => exact ⟨hax, trivial⟩
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; exact ⟨hax, hl⟩
    · simp [insert, h]; exact ⟨hl.1, ih hl.2⟩

theorem sorted_insert (h : Sorted l) : Sorted (insert x l) := by
  induction h with
  | nil => exact .cons trivial .nil
  | @cons a as hall hs ih =>
    by_cases hxa : x ≤ a
    · simp [insert, hxa]
      exact .cons ⟨hxa, leAll_trans hxa hall⟩ (.cons hall hs)
    · simp [insert, hxa]
      exact .cons (leAll_insert hall (by omega)) ih
end Slide19

/-! ## Slide 20 — `isort_sorted` -/

namespace Slide20
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem leAll_trans (hab : a ≤ b) (h : LeAll b l) : LeAll a l := by
  induction l with
  | nil => trivial
  | cons c cs ih => exact ⟨Nat.le_trans hab h.1, ih h.2⟩

theorem leAll_insert (hl : LeAll a l) (hax : a ≤ x) :
    LeAll a (insert x l) := by
  induction l with
  | nil => exact ⟨hax, trivial⟩
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; exact ⟨hax, hl⟩
    · simp [insert, h]; exact ⟨hl.1, ih hl.2⟩

theorem sorted_insert (h : Sorted l) : Sorted (insert x l) := by
  induction h with
  | nil => exact .cons trivial .nil
  | @cons a as hall hs ih =>
    by_cases hxa : x ≤ a
    · simp [insert, hxa]
      exact .cons ⟨hxa, leAll_trans hxa hall⟩ (.cons hall hs)
    · simp [insert, hxa]
      exact .cons (leAll_insert hall (by omega)) ih

theorem isort_sorted (xs : List Nat) : Sorted (isort xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact sorted_insert ih
end Slide20

/-! ## Slide 22 — `count_insert` -/

namespace Slide22
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem count_insert (a x : Nat) (l : List Nat) :
    count a (insert x l)
      = (if a = x then 1 else 0) + count a l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; rfl
    · simp [insert, h, count, ih]; omega
end Slide22

/-! ## Slide 23 — `isort_perm` -/

namespace Slide23
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem count_insert (a x : Nat) (l : List Nat) :
    count a (insert x l)
      = (if a = x then 1 else 0) + count a l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; rfl
    · simp [insert, h, count, ih]; omega

theorem isort_perm (xs : List Nat) : Perm xs (isort xs) := by
  intro a
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isort, count, count_insert, ih]
end Slide23

/-! ## Slide 24 — `isort_correct` -/

namespace Slide24
-- support
def insert (x : Nat) : List Nat → List Nat
  | []      => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: insert x ys
def isort : List Nat → List Nat
  | []      => []
  | x :: xs => insert x (isort xs)
def LeAll (a : Nat) : List Nat → Prop
  | []     => True
  | b :: l => a ≤ b ∧ LeAll a l
inductive Sorted : List Nat → Prop where
  | nil  : Sorted []
  | cons {a l} : LeAll a l → Sorted l → Sorted (a :: l)
def count (a : Nat) : List Nat → Nat
  | []     => 0
  | b :: l => (if a = b then 1 else 0) + count a l
def Perm (xs ys : List Nat) : Prop := ∀ a, count a xs = count a ys
def IsSortOf (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ Perm xs (f xs)

theorem leAll_trans (hab : a ≤ b) (h : LeAll b l) : LeAll a l := by
  induction l with
  | nil => trivial
  | cons c cs ih => exact ⟨Nat.le_trans hab h.1, ih h.2⟩

theorem leAll_insert (hl : LeAll a l) (hax : a ≤ x) :
    LeAll a (insert x l) := by
  induction l with
  | nil => exact ⟨hax, trivial⟩
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; exact ⟨hax, hl⟩
    · simp [insert, h]; exact ⟨hl.1, ih hl.2⟩

theorem sorted_insert (h : Sorted l) : Sorted (insert x l) := by
  induction h with
  | nil => exact .cons trivial .nil
  | @cons a as hall hs ih =>
    by_cases hxa : x ≤ a
    · simp [insert, hxa]
      exact .cons ⟨hxa, leAll_trans hxa hall⟩ (.cons hall hs)
    · simp [insert, hxa]
      exact .cons (leAll_insert hall (by omega)) ih

theorem isort_sorted (xs : List Nat) : Sorted (isort xs) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih => exact sorted_insert ih

theorem count_insert (a x : Nat) (l : List Nat) :
    count a (insert x l)
      = (if a = x then 1 else 0) + count a l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    by_cases h : x ≤ b
    · simp [insert, h]; rfl
    · simp [insert, h, count, ih]; omega

theorem isort_perm (xs : List Nat) : Perm xs (isort xs) := by
  intro a
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [isort, count, count_insert, ih]

theorem isort_correct : IsSortOf isort :=
  fun xs => ⟨isort_sorted xs, isort_perm xs⟩

#print axioms isort_correct
-- 'isort_correct' depends on axioms: [propext, Quot.sound]
end Slide24

/-! ## Slide 26 — Sorted by construction -/

namespace Slide26
inductive SList : Nat → Type where
  | nil  {lo} : SList lo
  | cons {lo} (x : Nat) (h : lo ≤ x) (tail : SList x) : SList lo

def SList.insert (x : Nat) :
    {lo : Nat} → lo ≤ x → SList lo → SList lo
  | _, hx, .nil         => .cons x hx .nil
  | _, hx, .cons y hy t =>
    if h : x ≤ y then .cons x hx (.cons y h t)
    else .cons y hy (SList.insert x (Nat.le_of_not_le h) t)
end Slide26

/-! ## Slide 27 — What the type rules out -/

namespace Slide27
-- support
inductive SList : Nat → Type where
  | nil  {lo} : SList lo
  | cons {lo} (x : Nat) (h : lo ≤ x) (tail : SList x) : SList lo

def SList.insert (x : Nat) :
    {lo : Nat} → lo ≤ x → SList lo → SList lo
  | _, hx, .nil         => .cons x hx .nil
  | _, hx, .cons y hy t =>
    if h : x ≤ y then .cons x hx (.cons y h t)
    else .cons y hy (SList.insert x (Nat.le_of_not_le h) t)

#guard_msgs(drop error) in
example : SList 0 := .cons 5 (by decide) (.cons 2 (by decide) .nil)
-- error: Tactic `decide` proved that the proposition 5 ≤ 2 is false

def isortS (xs : List Nat) : SList 0 :=
  xs.foldr (fun x acc => acc.insert x (Nat.zero_le x)) .nil

def SList.toList : {lo : Nat} → SList lo → List Nat
  | _, .nil        => []
  | _, .cons x _ t => x :: t.toList

#eval (isortS [3, 1, 2]).toList     -- [1, 2, 3]
end Slide27

/-! ## Slide 29 — The bridge, in Lean -/

namespace Slide29
open Clai.Sorting

def sortedB : List Nat → Bool
  | []          => true
  | [_]         => true
  | a :: b :: l => a ≤ b && sortedB (b :: l)

instance (xs : List Nat) : Decidable (Sorted xs) :=
  decidable_of_iff _ (sortedB_iff xs)

#eval decide (Sorted (isort [5, 2, 9, 1]))     -- true
#eval decide (Sorted (wrongId [3, 1]))         -- false
end Slide29

/-! ## Slide 31 — `#test` -/

namespace Slide31
open Plausible Clai.Sorting

#test ∀ xs : List Nat, Sorted (isort xs) ∧ Perm xs (isort xs)
-- Unable to find a counter-example

#guard_msgs(drop error) in
#test ∀ xs : List Nat, Sorted (wrongId xs)
-- Found a counter-example!
--   xs := [1, 0]
--   issue: ⋯ does not hold
end Slide31

/-! ## Slide 33 — `plausible`, as a tactic -/

namespace Slide33
open Plausible Clai.Sorting

#guard_msgs(drop error) in
example (xs ys : List Nat) :
    isort (xs ++ ys) = isort xs ++ isort ys := by
  plausible
-- Found a counter-example!
--   xs := [3]
--   ys := [0]
--   issue: [0, 3] = [3, 0] does not hold
end Slide33

/-! ## Slide 35 — The audit tells them apart -/

namespace Slide35
open Plausible Clai.Sorting

theorem viaTest (xs : List Nat) : Sorted (isort xs) := by
  plausible
-- Unable to find a counter-example
-- warning: declaration uses 'sorry'

#print axioms viaTest
-- 'viaTest' depends on axioms: [sorryAx]
#print axioms isort_sorted
-- 'Clai.Sorting.isort_sorted' depends on axioms: [propext]
end Slide35

/-! ## Slide 39 — A specification that reads well -/

namespace Slide39
open Plausible Clai.Sorting

-- Requirement: "Sort the list. No element may be lost."
def ProposedSpec (f : List Nat → List Nat) : Prop :=
  ∀ xs, Sorted (f xs) ∧ (f xs).length = xs.length

def wrongZeros (xs : List Nat) : List Nat :=
  List.replicate xs.length 0

#test ∀ xs : List Nat,
  Sorted (wrongZeros xs) ∧ (wrongZeros xs).length = xs.length
-- Unable to find a counter-example
end Slide39

/-! ## Slide 41 — Checks, in Lean -/

namespace Slide41
open Plausible Clai.Sorting

-- support
def wrongZeros (xs : List Nat) : List Nat :=
  List.replicate xs.length 0

example : Sorted [1, 2, 2] ∧ Perm [2, 1, 2] [1, 2, 2] := by decide
example : Sorted [0, 0, 0] ∧ [0, 0, 0].length = 3 := by decide
example : ¬ Perm [2, 1, 2] [0, 0, 0] := by decide

#guard_msgs(drop error) in
#test ∀ xs : List Nat,
  Sorted (wrongZeros xs) ∧ Perm xs (wrongZeros xs)
-- Found a counter-example!
--   xs := [1]
--   issue: ⋯ does not hold
end Slide41
