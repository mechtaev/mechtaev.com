/-! # Loops — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and nothing else: no Mathlib, no
other library.

How to run
* Online: paste into https://live.lean-lang.org.
* Or locally: open this file in VS Code with the "Lean 4" extension, or
  run `lean loops.lean`.  Results of `#eval`/`#check` appear in the
  Infoview.

The file has three parts.

1. The library.  `Clai.Hoare` is the triple and its rules, with the loop
   rule `rule_for`.  `Clai.WP` is the weakest precondition.  `Clai.Loops`
   is this lecture: the three checks (`loop_for`, `loop_count`), the
   tactic `loop_checks`, and the lecture's loops.
2. The slides.  `-- Slide N` names the page of the deck the code appears
   on.  Each slide is in its own namespace, because a slide that shows a
   definition states it again under the same name as the library.
3. Class exercise 12.1, at the end.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- ============================================================
--  Part 1.  The library
-- ============================================================

/-! # Hoare logic over `StateM`

The Hoare-logic lecture's shared development. A program is an ordinary Lean
term of type `StateM σ Unit`: it changes a state of type `σ` and returns
nothing. An assertion is a property of the state. The triple `⦃P⦄ c ⦃Q⦄` is
a definition, and Hoare's rules — assignment, sequence, consequence,
conditional — are theorems about it. The lecture treats loops on paper; the
`for`-loop rule `rule_for` and the two loops proved with it are used by the
loops lecture.
-/


namespace Clai.Hoare

variable {σ α : Type}

/-- An assertion is a property of the state. -/
abbrev Assn (σ : Type) := σ → Prop

/-- **The triple.** From every state where `P` holds, running `c` ends in a
state where `Q` holds. -/
def Triple (P : Assn σ) (c : StateM σ Unit) (Q : Assn σ) : Prop :=
  ∀ s, P s → Q (c.run s).2

-- `⦃ ⦄` is also Lean's strict-implicit binder syntax, so this needs a
-- `syntax` declaration rather than a plain `notation`.  It is scoped: the
-- later lectures' `MiniWP` has its own triple with the same brackets.
@[inherit_doc Triple]
scoped syntax:lead "⦃" term "⦄ " term:lead " ⦃" term "⦄" : term
scoped macro_rules | `(⦃$P⦄ $c ⦃$Q⦄) => `(Triple $P $c $Q)

/-! ## The rules -/

/-- Doing nothing keeps every assertion. -/
theorem rule_skip (P : Assn σ) : ⦃P⦄ pure () ⦃P⦄ := fun _ h => h

/-- **Assignment**, in Hoare's backwards form: the state after is `f s`, so
to have `Q` after, ask for `Q (f s)` before. -/
theorem rule_modify (f : σ → σ) (Q : Assn σ) :
    ⦃fun s => Q (f s)⦄ modify f ⦃Q⦄ := fun _ h => h

/-- Assignment of a constant. -/
theorem rule_set (v : σ) (Q : Assn σ) : ⦃fun _ => Q v⦄ set v ⦃Q⦄ :=
  fun _ h => h

/-- **Sequence**: the two steps meet at the assertion `R`. -/
theorem rule_seq {P R Q : Assn σ} {c₁ c₂ : StateM σ Unit}
    (h₁ : ⦃P⦄ c₁ ⦃R⦄) (h₂ : ⦃R⦄ c₂ ⦃Q⦄) :
    ⦃P⦄ (do c₁; c₂) ⦃Q⦄ :=
  fun s hs => h₂ _ (h₁ s hs)

/-- **Consequence**: fewer start states, more end states allowed. -/
theorem rule_conseq {P P' Q Q' : Assn σ} {c : StateM σ Unit}
    (hp : ∀ s, P s → P' s) (h : ⦃P'⦄ c ⦃Q'⦄) (hq : ∀ s, Q' s → Q s) :
    ⦃P⦄ c ⦃Q⦄ :=
  fun s hs => hq _ (h s (hp s hs))

/-- Consequence on the precondition only. -/
theorem rule_pre {P P' Q : Assn σ} {c : StateM σ Unit}
    (hp : ∀ s, P s → P' s) (h : ⦃P'⦄ c ⦃Q⦄) : ⦃P⦄ c ⦃Q⦄ :=
  fun s hs => h s (hp s hs)

/-- Consequence on the postcondition only. -/
theorem rule_post {P Q Q' : Assn σ} {c : StateM σ Unit}
    (h : ⦃P⦄ c ⦃Q'⦄) (hq : ∀ s, Q' s → Q s) : ⦃P⦄ c ⦃Q⦄ :=
  fun s hs => hq _ (h s hs)

/-- **Conditional**: one proof per branch, and each branch knows how the
test came out. -/
theorem rule_if {P Q : Assn σ} {b : σ → Prop} [DecidablePred b]
    {c₁ c₂ : StateM σ Unit}
    (h₁ : ⦃fun s => P s ∧ b s⦄ c₁ ⦃Q⦄)
    (h₂ : ⦃fun s => P s ∧ ¬ b s⦄ c₂ ⦃Q⦄) :
    ⦃P⦄ (do if b (← get) then c₁ else c₂) ⦃Q⦄ := by
  intro s hs
  by_cases hb : b s
  · have := h₁ s ⟨hs, hb⟩
    simpa [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      StateT.run, hb, pure] using this
  · have := h₂ s ⟨hs, hb⟩
    simpa [bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      StateT.run, hb, pure] using this

/-- **The loop rule.** The invariant `I seen` talks about the items seen so
far. One pass of the body keeps it, with the current item added; so if it
holds for no items before the loop, it holds for the whole list after it.
The proof is an induction on the list: the first pass, then the loop over
the other items, which is a shorter loop. -/
theorem rule_for {I : List α → Assn σ} {body : α → StateM σ Unit}
    (xs : List α)
    (step : ∀ seen x, ⦃I seen⦄ body x ⦃I (seen ++ [x])⦄) :
    ⦃I []⦄ (do for x in xs do body x) ⦃I xs⦄ := by
  induction xs generalizing I with
  | nil => intro s h; exact h
  | cons x rest ih =>
    have first : ⦃I []⦄ body x ⦃I [x]⦄ := step [] x
    have others : ⦃I [x]⦄ (do for y in rest do body y) ⦃I (x :: rest)⦄ :=
      ih (I := fun seen => I (x :: seen)) (fun seen y => step (x :: seen) y)
    intro s h
    simp only [List.forIn_cons]
    exact others _ (first s h)

/-! ## The lecture's programs -/

/-- `x := x + 1` -/
def incr : StateM Int Unit := modify (· + 1)

/-- `x := x + 1; x := x * 2` -/
def twice : StateM Int Unit := do
  modify (· + 1)
  modify (· * 2)

/-- `if x < 0 then x := -x` -/
def absolute : StateM Int Unit := do
  if (← get) < 0 then modify (fun x => -x) else pure ()

/-- Add every item of `xs` to the state. -/
def sumAll (xs : List Int) : StateM Int Unit := do
  for x in xs do
    modify (· + x)

/-- Keep the largest item seen. -/
def maxAll (xs : List Int) : StateM Int Unit := do
  for x in xs do
    modify (max x)

theorem incr_spec : ⦃fun x => x = 1⦄ incr ⦃fun x => x = 2⦄ := by
  intro x h
  show x + 1 = 2
  omega

theorem twice_spec : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  refine rule_seq (R := fun x => x = 4) ?_ ?_
  · refine rule_pre ?_ (rule_modify _ _)
    intro x h; show x + 1 = 4; omega
  · refine rule_pre ?_ (rule_modify _ _)
    intro x h; show x * 2 = 8; omega

theorem absolute_spec : ⦃fun _ => True⦄ absolute ⦃fun x => x ≥ 0⦄ := by
  refine rule_if (b := fun x => x < 0) ?_ ?_
  · refine rule_pre ?_ (rule_modify _ _)
    intro x h; show -x ≥ 0; omega
  · refine rule_pre ?_ (rule_skip _)
    intro x h; omega

theorem sumAll_spec (xs : List Int) :
    ⦃fun s => s = 0⦄ sumAll xs ⦃fun s => s = xs.sum⦄ := by
  refine rule_for (I := fun seen s => s = seen.sum) xs ?_
  intro seen x s h
  show s + x = (seen ++ [x]).sum
  simp [h]

theorem maxAll_spec (xs : List Int) :
    ⦃fun _ => True⦄ maxAll xs ⦃fun s => ∀ x ∈ xs, x ≤ s⦄ := by
  refine rule_pre ?_ (rule_for (I := fun seen s => ∀ x ∈ seen, x ≤ s) xs ?_)
  · intro s _ x hx; simp at hx
  · intro seen y s h
    show ∀ x ∈ seen ++ [y], x ≤ max y s
    intro x hx
    simp at hx
    rcases hx with hx | rfl
    · have := h x hx; omega
    · omega

end Clai.Hoare

/-! # Weakest preconditions over `StateM`

The weakest-preconditions lecture's shared development, built on the
Hoare-logic lecture's `Assn` and `Triple`.

`wp c Q` is the set of all start states from which `c` ends in `Q`. It is
one definition; Dijkstra's equations (one for each way of building a
program) are theorems about it, each true by `rfl`, and `simp` computes
with them. A triple `⦃P⦄ c ⦃Q⦄` holds exactly when `P` lies inside
`wp c Q`, so a proof is a calculation followed by one check.

The second half does the same for programs that can fail: `wpE c Q E`
takes one condition for a normal end and one for a failure.
-/


namespace Clai.WP

open Clai.Hoare

variable {σ α β ε : Type}

/-! ## 1. The definition -/

/-- **The weakest precondition.** The start states `s` from which running
`c` ends in `Q`. The goal `Q` sees the value `c` returns and the end
state. -/
def wp (c : StateM σ α) (Q : α → σ → Prop) : Assn σ :=
  fun s => Q (c.run s).1 (c.run s).2

/-! ## 2. One equation for each construct -/

/-- Doing nothing: the goal itself. -/
@[simp] theorem wp_pure (a : α) (Q : α → σ → Prop) :
    wp (pure a) Q = Q a := rfl

/-- Assignment: the goal, about the state after the assignment. -/
@[simp] theorem wp_modify (f : σ → σ) (Q : Unit → σ → Prop) :
    wp (modify f) Q = fun s => Q () (f s) := rfl

@[simp] theorem wp_set (v : σ) (Q : Unit → σ → Prop) :
    wp (set v) Q = fun _ => Q () v := rfl

/-- Reading the state returns it and leaves it alone. -/
@[simp] theorem wp_get (Q : σ → σ → Prop) :
    wp get Q = fun s => Q s s := rfl

/-- Sequence: the goal goes back through the second part, then through the
first. The second part may use the value `a` the first part returns. -/
@[simp] theorem wp_bind (c : StateM σ α) (f : α → StateM σ β)
    (Q : β → σ → Prop) :
    wp (c >>= f) Q = wp c (fun a => wp (f a) Q) := rfl

/-- Sequence, when the first part returns nothing. -/
theorem wp_seq (c₁ : StateM σ Unit) (c₂ : StateM σ α) (Q : α → σ → Prop) :
    wp (do c₁; c₂) Q = wp c₁ (fun _ => wp c₂ Q) := rfl

/-- Conditional: each branch is needed only when the test sends the run
there. -/
@[simp] theorem wp_ite (b : Prop) [Decidable b] (c₁ c₂ : StateM σ α)
    (Q : α → σ → Prop) (s : σ) :
    wp (if b then c₁ else c₂) Q s ↔ (b → wp c₁ Q s) ∧ (¬ b → wp c₂ Q s) := by
  by_cases h : b <;> simp [h]

/-! ## 3. A triple is one check -/

/-- `⦃P⦄ c ⦃Q⦄` holds exactly when `P` lies inside `wp c Q`. -/
theorem triple_iff_wp (P : Assn σ) (c : StateM σ Unit) (Q : Assn σ) :
    ⦃P⦄ c ⦃Q⦄ ↔ ∀ s, P s → wp c (fun _ => Q) s := Iff.rfl

/-- `wp c Q` is itself a precondition. -/
theorem wp_pre (c : StateM σ Unit) (Q : Assn σ) :
    ⦃wp c (fun _ => Q)⦄ c ⦃Q⦄ := fun _ h => h

/-- ... and every other precondition lies inside it. -/
theorem wp_weakest {P : Assn σ} {c : StateM σ Unit} {Q : Assn σ}
    (h : ⦃P⦄ c ⦃Q⦄) : ∀ s, P s → wp c (fun _ => Q) s := h

/-- `wp_compute [defs]` turns a triple, or a goal `∀ s, P s → wp c Q s`,
into a fact about the start state: it unfolds the programs named in
`defs` and rewrites with the equations until no program is left. -/
syntax "wp_compute" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| wp_compute) => `(tactic| wp_compute [])
  | `(tactic| wp_compute [$ts,*]) =>
      `(tactic| (
          try rw [triple_iff_wp]
          intro s h
          simp only [wp_bind, wp_seq, wp_pure, wp_modify, wp_set, wp_get,
            wp_ite, $ts,*] at h ⊢))

/-! ## 4. Three laws -/

/-- A weaker goal needs less. -/
theorem wp_mono (c : StateM σ α) {Q Q' : α → σ → Prop}
    (h : ∀ a s, Q a s → Q' a s) : ∀ s, wp c Q s → wp c Q' s :=
  fun s hs => h _ _ hs

/-- Two goals at once. -/
theorem wp_and (c : StateM σ α) (Q₁ Q₂ : α → σ → Prop) (s : σ) :
    wp c (fun a s => Q₁ a s ∧ Q₂ a s) s ↔ wp c Q₁ s ∧ wp c Q₂ s := Iff.rfl

/-- The goal that asks for nothing is reached from every start. -/
theorem wp_true (c : StateM σ α) (s : σ) : wp c (fun _ _ => True) s :=
  trivial

/-! ## 5. The lecture's programs -/

/-- `x := x * 2; x := x + 1; x := x * 3` -/
def prog : StateM Int Unit := do
  modify (· * 2)
  modify (· + 1)
  modify (· * 3)

theorem twice_spec : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  wp_compute [twice]
  omega

theorem prog_spec (n : Int) :
    ⦃fun x => x = n⦄ prog ⦃fun x => x = 6 * n + 3⦄ := by
  wp_compute [prog]
  omega

theorem absolute_spec : ⦃fun _ => True⦄ absolute ⦃fun x => x ≥ 0⦄ := by
  wp_compute [absolute]
  omega

/-- The weakest precondition of "absolute value is positive". -/
theorem absolute_pos (x : Int) :
    wp absolute (fun _ x => x > 0) x ↔ x ≠ 0 := by
  simp [absolute]
  omega

/-- A state with two variables. -/
structure XY where
  x : Nat
  y : Nat

/-- The swap of the Hoare-logic lecture, as a program on a state. -/
def swap : StateM XY Unit := do
  modify fun s => { s with x := s.x - s.y }
  modify fun s => { s with y := s.y + s.x }
  modify fun s => { s with x := s.y - s.x }

/-- The check fails without a precondition: one start state shows it. -/
theorem swap_fails : ¬ wp swap (fun _ s => s.x = 7 ∧ s.y = 2) ⟨2, 7⟩ := by
  simp [swap]

theorem swap_spec (a b : Nat) :
    ⦃fun s => s.x = a ∧ s.y = b ∧ b ≤ a⦄ swap ⦃fun s => s.x = b ∧ s.y = a⦄ := by
  wp_compute [swap]
  omega

/-- The larger of two numbers, returned. -/
def larger (x y : Int) : StateM Unit Int := do
  if x < y then pure y else pure x

/-! ## 6. Programs that return a value -/

/-- A counter: return the current number, and add one to the state. -/
def next : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  pure n

theorem next_spec (k : Nat) :
    ∀ s, s = k → wp next (fun r s' => r = k ∧ s' = k + 1) s := by
  wp_compute [next]
  omega

/-- Two fresh numbers are different. -/
def two : StateM Nat (Nat × Nat) := do
  let a ← next
  let b ← next
  pure (a, b)

theorem two_spec : ∀ s, True → wp two (fun r _ => r.1 ≠ r.2) s := by
  wp_compute [two, next]
  omega

/-! ## 7. Programs that can fail -/

/-- A program that changes a state and may stop with an error message. -/
abbrev FailM (σ : Type) := ExceptT String (StateM σ)

/-- **The weakest precondition, with two goals**: `Q` for a normal end,
`E` for a failure. -/
def wpE (c : FailM σ α) (Q : α → σ → Prop) (E : String → σ → Prop) : Assn σ :=
  fun s => match c.run.run s with
    | (.ok a, s')    => Q a s'
    | (.error e, s') => E e s'

@[simp] theorem wpE_pure (a : α) (Q : α → σ → Prop) (E : String → σ → Prop) :
    wpE (pure a) Q E = Q a := rfl

/-- Failing: only the failure goal matters. -/
@[simp] theorem wpE_throw (e : String) (Q : α → σ → Prop)
    (E : String → σ → Prop) :
    wpE (throw e) Q E = E e := rfl

@[simp] theorem wpE_modify (f : σ → σ) (Q : Unit → σ → Prop)
    (E : String → σ → Prop) :
    wpE (modify f) Q E = fun s => Q () (f s) := rfl

@[simp] theorem wpE_set (v : σ) (Q : Unit → σ → Prop)
    (E : String → σ → Prop) :
    wpE (set v) Q E = fun _ => Q () v := rfl

@[simp] theorem wpE_get (Q : σ → σ → Prop) (E : String → σ → Prop) :
    wpE get Q E = fun s => Q s s := rfl

/-- Sequence: a failure in the first part skips the second, so both parts
get the same failure goal. -/
@[simp] theorem wpE_bind (c : FailM σ α) (f : α → FailM σ β)
    (Q : β → σ → Prop) (E : String → σ → Prop) :
    wpE (c >>= f) Q E = wpE c (fun a => wpE (f a) Q E) E := by
  funext s
  simp only [wpE, ExceptT.run, StateT.run, bind, ExceptT.bind, ExceptT.mk,
    ExceptT.bindCont, StateT.bind]
  rcases h : c s with ⟨r, s'⟩
  cases r <;> simp [pure, StateT.pure]

@[simp] theorem wpE_ite (b : Prop) [Decidable b] (c₁ c₂ : FailM σ α)
    (Q : α → σ → Prop) (E : String → σ → Prop) (s : σ) :
    wpE (if b then c₁ else c₂) Q E s ↔
      (b → wpE c₁ Q E s) ∧ (¬ b → wpE c₂ Q E s) := by
  by_cases h : b <;> simp [h]

/-- `wpE_compute [defs]`: the same calculation for programs that can
fail. -/
syntax "wpE_compute" (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic
macro_rules
  | `(tactic| wpE_compute) => `(tactic| wpE_compute [])
  | `(tactic| wpE_compute [$ts,*]) =>
      `(tactic| (
          intro s h
          simp only [wpE_bind, wpE_pure, wpE_throw, wpE_modify, wpE_set,
            wpE_get, wpE_ite, $ts,*] at h ⊢))

/-- Division that fails on zero. -/
def divide (a b : Nat) : FailM σ Nat :=
  if b = 0 then throw "division by zero" else pure (a / b)

/-- A state with a running total and a count. -/
structure Stats where
  total : Nat
  count : Nat

/-- The average of the numbers seen so far. -/
def average : FailM Stats Nat := do
  let s ← get
  divide s.total s.count

/-- Must not fail: the average cannot crash exactly when `count ≠ 0`. -/
theorem average_safe (s : Stats) :
    wpE average (fun _ _ => True) (fun _ _ => False) s ↔ s.count ≠ 0 := by
  simp [average, divide]

/-- May fail: no condition at all. -/
theorem average_may (s : Stats) :
    wpE average (fun _ _ => True) (fun _ _ => True) s := by
  simp [average, divide]

/-- Subtraction that fails instead of stopping at zero. -/
def minus (a b : Nat) : FailM σ Nat :=
  if a < b then throw "below zero" else pure (a - b)

/-- The swap, with checked subtraction. -/
def swapE : FailM XY Unit := do
  let s ← get
  let d ← minus s.x s.y
  set { s with x := d }
  modify fun s => { s with y := s.y + s.x }
  let s ← get
  let d ← minus s.y s.x
  set { s with x := d }

/-- The precondition nobody had written down, computed: the swap cannot
fail exactly when `y ≤ x`. -/
theorem swapE_safe (s : XY) :
    wpE swapE (fun _ _ => True) (fun _ _ => False) s ↔ s.y ≤ s.x := by
  simp [swapE, minus]

theorem swapE_spec (a b : Nat) :
    ∀ s, (s.x = a ∧ s.y = b ∧ b ≤ a) →
      wpE swapE (fun _ s' => s'.x = b ∧ s'.y = a) (fun _ _ => False) s := by
  wpE_compute [swapE, minus]
  omega

end Clai.WP

/-! # Loops over `StateM`

The loops lecture's shared development, built on the Hoare-logic lecture's
triple and loop rule (`rule_for`) and on the weakest preconditions of
`Clai.WP`.

A loop is `for x in xs do body x`. Its weakest precondition cannot be
computed line by line, so the loop gets an invariant, and three checks are
left: the invariant holds on entry, one pass of the body keeps it, and at
exit it gives the goal. `loop_for` and `loop_count` are that statement for
a loop over a list and for a counting loop; the tactic
`loop_checks [programs] invariant I` applies them and computes the middle
check with the equations of `wp`.

The last part is about loops that might not stop: a `while` loop written
as a recursive function, which Lean accepts only with a number that falls.
-/


namespace Clai.Loops

open Clai.Hoare Clai.WP

variable {σ α : Type}

/-! ## 1. A counting loop -/

/-- The loop rule for the numbers `a, a + 1, …, a + n - 1`. -/
theorem rule_range' {I : Nat → Assn σ} {body : Nat → StateM σ Unit}
    (a n : Nat)
    (step : ∀ i, i < n → ⦃I (a + i)⦄ body (a + i) ⦃I (a + i + 1)⦄) :
    ⦃I a⦄ (do for i in List.range' a n do body i) ⦃I (a + n)⦄ := by
  induction n generalizing a with
  | zero => intro s h; exact h
  | succ n ih =>
    intro s h
    have h1 := step 0 (by omega) s h
    have h2 := ih (a + 1) (fun i hi => by
      have := step (i + 1) (by omega)
      rw [show a + (i + 1) = a + 1 + i by omega] at this
      exact this) _ h1
    rw [show a + 1 + n = a + (n + 1) by omega] at h2
    simp only [List.range'_succ, List.forIn_cons]
    exact h2

/-- **The loop rule for a counting loop.** The invariant `I i` talks about
the number of passes done. Pass number `i` takes it from `I i` to
`I (i + 1)`. -/
theorem rule_count {I : Nat → Assn σ} {body : Nat → StateM σ Unit}
    (n : Nat) (step : ∀ i, i < n → ⦃I i⦄ body i ⦃I (i + 1)⦄) :
    ⦃I 0⦄ (do for i in List.range n do body i) ⦃I n⦄ := by
  have h := rule_range' (I := I) (body := body) 0 n (by simpa using step)
  simpa [List.range_eq_range'] using h

/-! ## 2. Three checks -/

/-- **A loop over a list, with its three checks.** The loop rule and the
rule of consequence in one statement; the middle check is stated with
`wp`, so that it can be computed. -/
theorem loop_for {P Q : Assn σ} {body : α → StateM σ Unit} {xs : List α}
    (I : List α → Assn σ)
    (entry : ∀ s, P s → I [] s)
    (step : ∀ seen x s, I seen s → wp (body x) (fun _ => I (seen ++ [x])) s)
    (exit : ∀ s, I xs s → Q s) :
    ⦃P⦄ (do for x in xs do body x) ⦃Q⦄ :=
  rule_conseq entry (rule_for xs step) exit

/-- **A counting loop, with its three checks.** -/
theorem loop_count {P Q : Assn σ} {body : Nat → StateM σ Unit} {n : Nat}
    (I : Nat → Assn σ)
    (entry : ∀ s, P s → I 0 s)
    (step : ∀ i, i < n → ∀ s, I i s → wp (body i) (fun _ => I (i + 1)) s)
    (exit : ∀ s, I n s → Q s) :
    ⦃P⦄ (do for i in List.range n do body i) ⦃Q⦄ :=
  rule_conseq entry (rule_count n step) exit

/-- `loop_checks [programs] invariant I` proves a triple about a loop from
the invariant `I`. It leaves three goals, and the loop is in none of them:

* `entry`: `h : P s ⊢ I [] s` (for a counting loop, `I 0 s`);
* `step`:  `h : I seen s ⊢ …`, the invariant for `seen ++ [x]` after one
  pass of the body from `s`, computed (for a counting loop, `h : I i s`,
  `hi : i < n`, and the invariant for `i + 1`);
* `exit`:  `h : I xs s ⊢ Q s` (for a counting loop, `I n s`).

`programs` are the programs to open in the body of the loop. The loop
itself must be the whole program, and a body of several lines must have a
name. The names `s`, `h`, `seen`, `x`, `i`, `hi` can be used in the proofs
of the three goals. -/
syntax "loop_checks" (" [" Lean.Parser.Tactic.simpLemma,* "]")?
  " invariant " term : tactic
set_option hygiene false in
macro_rules
  | `(tactic| loop_checks invariant $I) =>
      `(tactic| loop_checks [] invariant $I)
  | `(tactic| loop_checks [$ts,*] invariant $I) =>
      `(tactic| (
          first
            | (refine loop_count ?inv ?entry ?step ?exit
               case inv => exact $I
               case' step => intro i hi s h)
            | (refine loop_for ?inv ?entry ?step ?exit
               case inv => exact $I
               case' step => intro seen x s h)
          case' entry => intro s h
          case' step =>
            try conv => simp only [wp_bind, wp_seq, wp_pure, wp_modify,
              wp_set, wp_get, wp_ite, $ts,*]
          case' exit => intro s h
          all_goals try conv at h => dsimp only
          all_goals try conv => dsimp only))

/-! ## 3. The lecture's loops -/

theorem sumAll_spec (xs : List Int) :
    ⦃fun s => s = 0⦄ sumAll xs ⦃fun s => s = xs.sum⦄ := by
  loop_checks invariant fun seen s => s = seen.sum
  case entry => simp [h]
  case step => simp [h]
  case exit => exact h

/-- Add the first `n` odd numbers to the state. -/
def odds (n : Nat) : StateM Nat Unit := do
  for i in List.range n do
    modify (· + (2 * i + 1))

theorem odds_spec (n : Nat) :
    ⦃fun s => s = 0⦄ odds n ⦃fun s => s = n * n⦄ := by
  loop_checks invariant fun i s => s = i * i
  case entry => omega
  case step => grind
  case exit => exact h

/-- A total, and the next odd number to add to it. -/
structure Sq where
  total : Nat
  next  : Nat

/-- One pass: `total := total + next; next := next + 2`. -/
def grow : StateM Sq Unit := do
  modify fun s => { s with total := s.total + s.next }
  modify fun s => { s with next := s.next + 2 }

/-- Squares without multiplication. -/
def squares (n : Nat) : StateM Sq Unit := do
  for _ in List.range n do
    grow

theorem squares_spec (n : Nat) :
    ⦃fun s => s.total = 0 ∧ s.next = 1⦄ squares n ⦃fun s => s.total = n * n⦄ := by
  loop_checks [grow] invariant
    fun i s => s.total = i * i ∧ s.next = 2 * i + 1
  case entry => simp [h]
  case step => grind
  case exit => exact h.1

/-! ## 4. A loop that can fail -/

variable {β : Type}

/-- A weaker goal needs less, for programs that can fail. -/
theorem wpE_mono (c : FailM σ β) {Q Q' : β → σ → Prop}
    {E : String → σ → Prop}
    (h : ∀ a s, Q a s → Q' a s) : ∀ s, wpE c Q E s → wpE c Q' E s := by
  intro s
  simp only [wpE]
  split
  · exact h _ _
  · exact id

theorem wpE_range' {I : Nat → Assn σ} {E : String → σ → Prop}
    {body : Nat → FailM σ Unit} (a n : Nat)
    (step : ∀ i, i < n → ∀ s, I (a + i) s →
      wpE (body (a + i)) (fun _ => I (a + i + 1)) E s) :
    ∀ s, I a s →
      wpE (do for i in List.range' a n do body i) (fun _ => I (a + n)) E s := by
  induction n generalizing a with
  | zero => intro s h; simpa using h
  | succ n ih =>
    intro s h
    have h1 := step 0 (by omega) s h
    have h2 := ih (a + 1) (fun i hi => by
      have := step (i + 1) (by omega)
      rw [show a + (i + 1) = a + 1 + i by omega] at this
      exact this)
    rw [show a + 1 + n = a + (n + 1) by omega] at h2
    simp only [wpE_bind, wpE_pure] at h2
    simp only [List.range'_succ, List.forIn_cons, wpE_bind, wpE_pure]
    exact wpE_mono _ (fun _ s' hs' => h2 s' hs') s h1

/-- **A counting loop that can fail, with its three checks.** A failure in
any pass ends the loop, so every pass gets the same failure goal `E`. -/
theorem loopE_count {P : Assn σ} {Q : Unit → σ → Prop}
    {E : String → σ → Prop} {body : Nat → FailM σ Unit} {n : Nat}
    (I : Nat → Assn σ)
    (entry : ∀ s, P s → I 0 s)
    (step : ∀ i, i < n → ∀ s, I i s → wpE (body i) (fun _ => I (i + 1)) E s)
    (exit : ∀ s, I n s → Q () s) :
    ∀ s, P s → wpE (do for i in List.range n do body i) Q E s := by
  intro s hs
  have h := wpE_range' (I := I) (E := E) (body := body) 0 n
    (by simpa using step) s (entry s hs)
  rw [List.range_eq_range']
  simp only [Nat.zero_add] at h
  simp only [wpE_bind, wpE_pure] at h ⊢
  exact wpE_mono _ (fun _ s' hs' => exit s' hs') s h

/-- Take `n` units out of the account; fail when it does not hold them. -/
def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)

/-- Pay a rent of 10 units, `k` times. -/
def rent (k : Nat) : FailM Nat Unit := do
  for _ in List.range k do
    pay 10

/-- The rent cannot fail from a balance of `10 * k`. The invariant is
about the payments that remain. -/
theorem rent_safe (k : Nat) :
    ∀ b, 10 * k ≤ b → wpE (rent k) (fun _ _ => True) (fun _ _ => False) b := by
  refine loopE_count (fun i b => 10 * (k - i) ≤ b) ?entry ?step ?exit
  case entry => intro b h; simpa using h
  case step => intro i hi b h; simp [pay]; omega
  case exit => intro b h; trivial

/-! ## 5. A loop that might not stop -/

/-- `while x > 0 do x := x - 2`, as a recursive function. Lean accepts it
because `x.toNat` falls on every call. -/
def down (x : Int) : Int :=
  if x > 0 then down (x - 2) else x
termination_by x.toNat
decreasing_by omega

/-- From an even number that is not negative, the loop ends at 0. The
invariant is the hypothesis `h`: every call is made with it again. -/
theorem down_spec (x : Int) (h : x ≥ 0 ∧ x % 2 = 0) : down x = 0 := by
  fun_induction down x with
  | case1 x pos ih => exact ih (by omega)
  | case2 x notpos => omega

end Clai.Loops

-- ============================================================
--  Part 2.  The slides
-- ============================================================

-- Slide 6 — A loop, in Lean

namespace Slide06
open Clai.Hoare

-- The state is one number, s.  Add every item of xs to it.
def sumAll (xs : List Int) : StateM Int Unit := do
  for x in xs do
    modify (· + x)                       -- s := s + x

#eval (sumAll [3, 1, 4, 1, 5]).run 0     -- ((), 14)

-- The goal: from s = 0, the loop ends with s = the sum of xs.
example :
    ⦃fun s => s = 0⦄ sumAll [3, 1, 4, 1, 5] ⦃fun s => s = 14⦄ := by
  intro s h
  subst h
  rfl                  -- one list: Lean runs the loop

end Slide06

-- Slide 9 — The loop rule, in Lean

namespace Slide09
open Clai.Hoare
variable {σ α : Type}

-- I seen : what holds when the items in `seen` have been handled.
-- step   : one pass of the body keeps it, with the item x added.
theorem rule_for {I : List α → Assn σ} {body : α → StateM σ Unit}
    (xs : List α)
    (step : ∀ seen x, ⦃I seen⦄ body x ⦃I (seen ++ [x])⦄) :
    ⦃I []⦄ (do for x in xs do body x) ⦃I xs⦄ := by
  exact Clai.Hoare.rule_for xs step      -- the proof comes next

end Slide09

-- Slide 11 — The proof: induction on the list

namespace Slide11
open Clai.Hoare
variable {σ α : Type}

theorem rule_for {I : List α → Assn σ} {body : α → StateM σ Unit}
    (xs : List α)
    (step : ∀ seen x, ⦃I seen⦄ body x ⦃I (seen ++ [x])⦄) :
    ⦃I []⦄ (do for x in xs do body x) ⦃I xs⦄ := by
  induction xs generalizing I with
  | nil => intro s h; exact h            -- no items: nothing runs
  | cons x rest ih =>
    have first : ⦃I []⦄ body x ⦃I [x]⦄ := step [] x
    -- the loop over the other items is shorter: ih proves it
    have others :
        ⦃I [x]⦄ (do for y in rest do body y) ⦃I (x :: rest)⦄ :=
      ih (I := fun seen => I (x :: seen))
         (fun seen y => step (x :: seen) y)
    intro s h
    simp only [List.forIn_cons]      -- the first pass, then the rest
    exact others _ (first s h)

end Slide11

-- Slide 12 — Three checks, in Lean

namespace Slide12
open Clai.Hoare Clai.WP
variable {σ α : Type}

-- The loop rule and the rule of consequence, in one statement.
-- The middle check is written with wp, so Lean can compute it.
theorem loop_for {P Q : Assn σ} {body : α → StateM σ Unit} {xs : List α}
    (I : List α → Assn σ)
    (entry : ∀ s, P s → I [] s)
    (step  : ∀ seen x s, I seen s →
               wp (body x) (fun _ => I (seen ++ [x])) s)
    (exit  : ∀ s, I xs s → Q s) :
    ⦃P⦄ (do for x in xs do body x) ⦃Q⦄ :=
  rule_conseq entry (rule_for xs step) exit

end Slide12

-- Slide 14 — The sum, proved

namespace Slide14
open Clai.Hoare Clai.WP Clai.Loops

theorem sumAll_spec (xs : List Int) :
    ⦃fun s => s = 0⦄ sumAll xs ⦃fun s => s = xs.sum⦄ := by
  loop_checks invariant fun seen s => s = seen.sum
  case entry =>          -- h : s = 0         ⊢ s = [].sum
    simp [h]
  case step =>           -- h : s = seen.sum  ⊢ s + x = (seen ++ [x]).sum
    simp [h]
  case exit =>           -- h : s = xs.sum    ⊢ s = xs.sum
    exact h

end Slide14

-- Slide 16 — A counting loop

namespace Slide16
open Clai.Hoare Clai.WP Clai.Loops

def odds (n : Nat) : StateM Nat Unit := do
  for i in List.range n do               -- i = 0, 1, ..., n - 1
    modify (· + (2 * i + 1))             -- s := s + (2 * i + 1)

#eval (odds 4).run 0                     -- ((), 16)

-- For a counting loop the invariant is about i, the passes done.
theorem odds_spec (n : Nat) :
    ⦃fun s => s = 0⦄ odds n ⦃fun s => s = n * n⦄ := by
  loop_checks invariant fun i s => s = i * i
  case entry => omega    -- h : s = 0      ⊢ s = 0 * 0
  case step  => grind    -- h : s = i * i
                         -- ⊢ s + (2 * i + 1) = (i + 1) * (i + 1)
  case exit  => exact h  -- h : s = n * n  ⊢ s = n * n

end Slide16

-- Slide 17 — Squares without multiplication

namespace Slide17
open Clai.Hoare Clai.WP

structure Sq where
  total : Nat
  next  : Nat            -- the odd number to add next

def grow : StateM Sq Unit := do          -- one pass
  modify fun s => { s with total := s.total + s.next }
  modify fun s => { s with next := s.next + 2 }

def squares (n : Nat) : StateM Sq Unit := do
  for _ in List.range n do
    grow

#eval ((squares 4).run { total := 0, next := 1 }).2.total     -- 16

end Slide17

-- Slide 19 — Lean names the check that fails

namespace Slide19
open Clai.Hoare Clai.WP Clai.Loops

example (n : Nat) :
    ⦃fun s => s.total = 0 ∧ s.next = 1⦄ squares n
    ⦃fun s => s.total = n * n⦄ := by
  loop_checks [grow] invariant fun i s => s.total = i * i
  case entry => simp [h]
  case exit  => exact h
  case step  =>
    -- h : s.total = i * i
    -- ⊢ s.total + s.next = (i + 1) * (i + 1)
    sorry                -- nothing is known about s.next

-- The check that is left is false.  For i = 2:
example : ¬ ∀ s : Sq, s.total = 4 → s.total + s.next = 9 := by
  intro h
  have := h { total := 4, next := 100 } rfl
  simp at this

end Slide19

-- Slide 21 — The stronger invariant, checked

namespace Slide21
open Clai.Hoare Clai.WP Clai.Loops

theorem squares_spec (n : Nat) :
    ⦃fun s => s.total = 0 ∧ s.next = 1⦄ squares n
    ⦃fun s => s.total = n * n⦄ := by
  loop_checks [grow] invariant
    fun i s => s.total = i * i ∧ s.next = 2 * i + 1
  case entry => simp [h]
  case step  =>
    -- h : s.total = i * i ∧ s.next = 2 * i + 1
    -- ⊢ s.total + s.next = (i + 1) * (i + 1)
    --   ∧ s.next + 2 = 2 * (i + 1) + 1
    grind
  case exit  => exact h.1

end Slide21

-- Slide 24 — A loop that can fail

namespace Slide24
open Clai.Hoare Clai.WP

-- Take n units out of the account.  Fail when it does not hold them.
def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)

-- Pay a rent of 10 units, k times.
def rent (k : Nat) : FailM Nat Unit := do
  for _ in List.range k do
    pay 10

#eval ((rent 3).run.run 35).1      -- Except.ok ()
#eval ((rent 3).run.run 25).1      -- Except.error "not enough money"

end Slide24

-- Slide 26 — The rent, proved

namespace Slide26
open Clai.Hoare Clai.WP Clai.Loops

-- From a balance of at least 10 * k, the rent cannot fail.
theorem rent_safe (k : Nat) :
    ∀ b, 10 * k ≤ b →
      wpE (rent k) (fun _ _ => True) (fun _ _ => False) b := by
  -- the three checks, for a counting loop that can fail
  refine loopE_count (fun i b => 10 * (k - i) ≤ b) ?entry ?step ?exit
  case entry => intro b h; simpa using h
  case step  =>
    intro i hi b h       -- h : 10 * (k - i) ≤ b
    simp [pay]           -- one payment, computed:
    -- ⊢ 10 ≤ b ∧ (10 ≤ b → 10 * (k - (i + 1)) ≤ b - 10)
    omega
  case exit  => intro b h; trivial

end Slide26

-- Slide 28 — A while loop, as a recursive function

namespace Slide28

-- while x > 0 do x := x - 2
def down (x : Int) : Int :=
  if x > 0 then down (x - 2) else x
termination_by x.toNat      -- a natural number that falls on every call
decreasing_by omega         -- (x - 2).toNat < x.toNat, given x > 0

#eval down 10               -- 0
#eval down 7                -- -1

end Slide28

-- Slide 31 — Lean asks for the number

namespace Slide31

def collatz (n : Nat) : Nat :=
  if n ≤ 1 then 0
  else if n % 2 = 0 then collatz (n / 2) + 1
  else collatz (3 * n + 1) + 1
termination_by n            -- a guess: n itself falls
decreasing_by
  · omega                   -- ⊢ n / 2 < n          true
  · sorry                   -- ⊢ 3 * n + 1 < n      false

-- Without the last two lines:
--   error: fail to show termination for collatz

end Slide31

-- Slide 32 — The invariant, in a recursive proof

namespace Slide32
open Clai.Hoare Clai.WP Clai.Loops

-- From an even number that is not negative, the loop ends at 0.
theorem down_spec (x : Int) (h : x ≥ 0 ∧ x % 2 = 0) : down x = 0 := by
  fun_induction down x with
  | case1 x pos ih =>       -- x > 0: one pass, then the loop from x - 2
    exact ih (by omega)     -- the invariant holds again for x - 2
  | case2 x notpos =>       -- x ≤ 0: the loop is over
    omega                   -- the invariant and x ≤ 0 give x = 0

end Slide32

-- ============================================================
--  Part 3.  Class exercise 12.1 — the can of beans
-- ============================================================

namespace Exercise
open Clai.Hoare Clai.WP Clai.Loops

-- A can holds white and black beans.  One move takes two beans out and
-- puts one bean in:
--   ww : two white beans out, one black bean in;
--   bb : two black beans out, one black bean in;
--   wb : one bean of each colour out, the white bean back in.
-- A move that the can has no beans for does nothing.
inductive Draw where
  | ww | bb | wb

structure Can where
  white : Nat
  black : Nat
deriving Repr

def move : Draw → StateM Can Unit
  | .ww => modify fun c =>
      if c.white ≥ 2 then { white := c.white - 2, black := c.black + 1 } else c
  | .bb => modify fun c =>
      if c.black ≥ 2 then { c with black := c.black - 1 } else c
  | .wb => modify fun c =>
      if c.white ≥ 1 ∧ c.black ≥ 1 then { c with black := c.black - 1 } else c

def play (ds : List Draw) : StateM Can Unit := do
  for d in ds do
    move d

#eval ((play [.ww, .wb, .bb, .wb, .ww]).run { white := 5, black := 2 }).2
                                   -- { white := 1, black := 1 }

-- From an odd number of white beans, a white bean is always left,
-- whatever the moves are.  Replace `True` by an invariant and finish the
-- three checks.  In `step`, the move is `x` and the can is `s`.
theorem play_spec (ds : List Draw) :
    ⦃fun c => c.white % 2 = 1⦄ play ds ⦃fun c => c.white ≠ 0⦄ := by
  loop_checks invariant fun seen c => True
  case entry => sorry
  case step  => sorry
  case exit  => sorry

end Exercise
