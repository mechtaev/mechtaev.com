/-! # Weakest preconditions — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and nothing else: no Mathlib, no
other library.

How to run
* Online: paste into https://live.lean-lang.org.
* Or locally: open this file in VS Code with the "Lean 4" extension, or
  run `lean weakest-preconditions.lean`.  Results of `#eval`/`#check`
  appear in the Infoview.

The file has three parts.

1. The library.  `Clai.Hoare` is the triple and the rules of the previous
   lecture.  `Clai.WP` is this lecture: `wp`, its equations, the tactic
   `wp_compute`, and `wpE` for programs that can fail.
2. The slides.  `-- Slide N` names the page of the deck the code appears
   on.  Each slide is in its own namespace, because a slide that shows a
   definition states it again under the same name as the library.
3. Class exercise 11.1, at the end.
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
conditional — are theorems about it.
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

-- ============================================================
--  Part 2.  The slides
-- ============================================================

-- Slide 4 — Last time: a midpoint, chosen by hand

namespace Slide04
open Clai.Hoare

def twice : StateM Int Unit := do
  modify (· + 1)                             -- x := x + 1
  modify (· * 2)                             -- x := x * 2

example : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  refine rule_seq (R := fun x => x = 4) ?_ ?_   -- the midpoint
  · refine rule_pre ?_ (rule_modify _ _)
    intro x h
    show x + 1 = 4
    omega
  · refine rule_pre ?_ (rule_modify _ _)
    intro x h
    show x * 2 = 8
    omega

end Slide04

-- Slide 24 — wp, in Lean

namespace Slide24
open Clai.Hoare
variable {σ α β : Type}

-- All the start states s from which running c ends in the goal Q.
-- Q sees the value that c returns, and the end state.
def wp (c : StateM σ α) (Q : α → σ → Prop) : Assn σ :=
  fun s => Q (c.run s).1 (c.run s).2

-- c.run s runs c from the state s.  It gives a pair:
-- the value that c returns, and the end state.
#eval incr.run 5       -- ((), 6): incr returns nothing, and ends in 6

-- x := x + 1 with the goal {x > 5}: is the start state 5 in wp?
example : wp incr (fun _ x => x > 5) 5 := by
  show (5 : Int) + 1 > 5
  decide

end Slide24

-- Slide 26 — The equations are theorems

namespace Slide26
open Clai.Hoare Clai.WP
variable {σ α β : Type}

-- skip: the goal itself
theorem wp_pure (a : α) (Q : α → σ → Prop) :
    wp (pure a) Q = Q a := rfl

-- assignment: the goal, about the state after the assignment
theorem wp_modify (f : σ → σ) (Q : Unit → σ → Prop) :
    wp (modify f) Q = fun s => Q () (f s) := rfl

-- sequence: back through c₂, then back through c₁
theorem wp_seq (c₁ : StateM σ Unit) (c₂ : StateM σ α)
    (Q : α → σ → Prop) :
    wp (do c₁; c₂) Q = wp c₁ (fun _ => wp c₂ Q) := rfl

end Slide26

-- Slide 27 — Lean computes

namespace Slide27
open Clai.Hoare Clai.WP

-- x := x + 1; x := x * 2 with the goal {x = 8}
example (x : Int) :
    wp twice (fun _ x => x = 8) x ↔ (x + 1) * 2 = 8 := by
  simp only [twice, wp_seq, wp_modify]

-- three assignments, with the goal {x = 6n + 3}
example (x n : Int) :
    wp prog (fun _ x => x = 6 * n + 3) x
      ↔ (x * 2 + 1) * 3 = 6 * n + 3 := by
  simp only [prog, wp_seq, wp_modify]

end Slide27

-- Slide 28 — A triple is one check, in Lean

namespace Slide28
open Clai.Hoare Clai.WP
variable {σ : Type} {P Q : Assn σ} {c : StateM σ Unit}

-- {P} c {Q} holds exactly when P lies inside wp c Q.
theorem triple_iff_wp :
    ⦃P⦄ c ⦃Q⦄ ↔ ∀ s, P s → wp c (fun _ => Q) s :=
  Iff.rfl

-- wp c Q is a precondition ...
theorem wp_pre : ⦃wp c (fun _ => Q)⦄ c ⦃Q⦄ :=
  fun s h => h

-- ... and every other precondition lies inside it.
theorem wp_weakest (h : ⦃P⦄ c ⦃Q⦄) : ∀ s, P s → wp c (fun _ => Q) s :=
  h

end Slide28

-- Slide 29 — Compute, then check

namespace Slide29
open Clai.Hoare Clai.WP

example : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  rw [triple_iff_wp]       -- the goal becomes: P inside wp
  intro x h                -- a start state x, with h : x = 3
  simp only [twice, wp_seq, wp_modify]
                           -- computed:  ⊢ (x + 1) * 2 = 8
  omega                    -- the one check

end Slide29

-- Slide 30 — One tactic for the calculation

namespace Slide30
open Clai.Hoare Clai.WP

-- wp_compute [programs]: the three steps above, in one line.
example : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  wp_compute [twice]       -- ⊢ (x + 1) * 2 = 8
  omega

example (n : Int) :
    ⦃fun x => x = n⦄ prog ⦃fun x => x = 6 * n + 3⦄ := by
  wp_compute [prog]        -- ⊢ (x * 2 + 1) * 3 = 6 * n + 3
  omega

end Slide30

-- Slide 31 — Conditional, in Lean

namespace Slide31
open Clai.Hoare Clai.WP
variable {σ α β : Type}

theorem wp_ite (b : Prop) [Decidable b] (c₁ c₂ : StateM σ α)
    (Q : α → σ → Prop) (s : σ) :
    wp (if b then c₁ else c₂) Q s
      ↔ (b → wp c₁ Q s) ∧ (¬ b → wp c₂ Q s) := by
  by_cases h : b <;> simp [h]

-- if x < 0 then x := -x
example : ⦃fun _ => True⦄ absolute ⦃fun x => x ≥ 0⦄ := by
  wp_compute [absolute]
  -- ⊢ (x < 0 → -x ≥ 0) ∧ (¬ x < 0 → x ≥ 0)
  omega

end Slide31

-- Slide 32 — The weakest, not just some

namespace Slide32
open Clai.Hoare Clai.WP

-- From which starts does the absolute value end above zero?
-- Exactly from x ≠ 0.
example (x : Int) :
    wp absolute (fun _ x => x > 0) x ↔ x ≠ 0 := by
  simp [absolute]          -- compute the left side
  omega

-- So {x ≠ 0} is a precondition, and no larger set of starts is.
example : ⦃fun x => x ≠ 0⦄ absolute ⦃fun x => x > 0⦄ := by
  wp_compute [absolute]
  omega

end Slide32

-- Slide 33 — A state with two variables

namespace Slide33

structure XY where         -- a state with two variables
  x : Nat
  y : Nat

def swap : StateM XY Unit := do
  modify fun s => { s with x := s.x - s.y }      -- x := x - y
  modify fun s => { s with y := s.y + s.x }      -- y := y + x
  modify fun s => { s with x := s.y - s.x }      -- x := y - x

#eval (swap.run ⟨7, 2⟩).2.x      -- 2
#eval (swap.run ⟨7, 2⟩).2.y      -- 7

end Slide33

-- Slide 34 — What does the swap need?

namespace Slide34
open Clai.Hoare Clai.WP

-- What must hold before, so that x = b and y = a hold after?
example (a b : Nat) (s : XY) :
    wp swap (fun _ s => s.x = b ∧ s.y = a) s
      ↔ s.y + (s.x - s.y) - (s.x - s.y) = b
        ∧ s.y + (s.x - s.y) = a := by
  simp [swap]

-- On natural numbers 2 - 7 = 0.  The start x = 2, y = 7 is outside.
example : ¬ wp swap (fun _ s => s.x = 7 ∧ s.y = 2) ⟨2, 7⟩ := by
  simp [swap]

end Slide34

-- Slide 35 — The swap, with its precondition

namespace Slide35
open Clai.Hoare Clai.WP

example (a b : Nat) :
    ⦃fun s => s.x = a ∧ s.y = b ∧ b ≤ a⦄
      swap
    ⦃fun s => s.x = b ∧ s.y = a⦄ := by
  wp_compute [swap]
  -- h : s.x = a ∧ s.y = b ∧ b ≤ a
  -- ⊢ s.y + (s.x - s.y) - (s.x - s.y) = b
  --   ∧ s.y + (s.x - s.y) = a
  omega

end Slide35

-- Slide 39 — Three laws, in Lean

namespace Slide39
open Clai.Hoare Clai.WP
variable {σ α β : Type}

-- A weaker goal needs less.
theorem wp_mono (c : StateM σ α) {Q Q' : α → σ → Prop}
    (h : ∀ a s, Q a s → Q' a s) : ∀ s, wp c Q s → wp c Q' s :=
  fun s hs => h _ _ hs

-- Two goals at once.
theorem wp_and (c : StateM σ α) (Q₁ Q₂ : α → σ → Prop) (s : σ) :
    wp c (fun a s => Q₁ a s ∧ Q₂ a s) s ↔ wp c Q₁ s ∧ wp c Q₂ s :=
  Iff.rfl

-- The goal that asks for nothing.
theorem wp_true (c : StateM σ α) (s : σ) : wp c (fun _ _ => True) s :=
  trivial

end Slide39

-- Slide 41 — A counter

namespace Slide41
open Clai.Hoare Clai.WP

-- A counter: return the current number, and add one to the state.
def next : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  pure n

#eval next.run 5       -- (5, 6): the value 5, the end state 6

-- The goal speaks about both: the value r and the end state s.
example : wp next (fun r s => r = 5 ∧ s = 6) 5 := ⟨rfl, rfl⟩

end Slide41

-- Slide 42 — Two more equations

namespace Slide42
open Clai.Hoare Clai.WP
variable {σ α β : Type}

-- reading the state: the value is the state, and the state stays
theorem wp_get (Q : σ → σ → Prop) :
    wp get Q = fun s => Q s s := rfl

-- sequence, in general: the rest of the program uses the value a
theorem wp_bind (c : StateM σ α) (rest : α → StateM σ β)
    (Q : β → σ → Prop) :
    wp (c >>= rest) Q = wp c (fun a => wp (rest a) Q) := rfl

end Slide42

-- Slide 44 — The counter, computed

namespace Slide44
open Clai.Hoare Clai.WP

-- From the state k: the value is k, and the end state is k + 1.
example (k : Nat) :
    ∀ s, s = k → wp next (fun r s' => r = k ∧ s' = k + 1) s := by
  wp_compute [next]        -- ⊢ s = k ∧ s + 1 = k + 1
  omega

-- Two numbers from the counter are different.
def two : StateM Nat (Nat × Nat) := do
  let a ← next
  let b ← next
  pure (a, b)

example : ∀ s, True → wp two (fun r _ => r.1 ≠ r.2) s := by
  wp_compute [two, next]   -- ⊢ s ≠ s + 1
  omega

end Slide44

-- Slide 45 — A program that can fail

namespace Slide45
variable {σ : Type}

-- A program that changes a state and may stop with an error.
abbrev FailM (σ : Type) := ExceptT String (StateM σ)

def divide (a b : Nat) : FailM σ Nat :=
  if b = 0 then throw "division by zero" else pure (a / b)

structure Stats where
  total : Nat
  count : Nat

def average : FailM Stats Nat := do
  let s ← get
  divide s.total s.count

#eval (average.run.run ⟨12, 4⟩).1    -- Except.ok 3
#eval (average.run.run ⟨12, 0⟩).1    -- Except.error "division by zero"

end Slide45

-- Slide 48 — wp with two goals, in Lean

namespace Slide48
open Clai.Hoare Clai.WP
variable {σ α β : Type}
variable {Q : α → σ → Prop} {R : β → σ → Prop} {E : String → σ → Prop}

-- Q for a normal end, E for a failure.
def wpE (c : FailM σ α) (Q : α → σ → Prop) (E : String → σ → Prop) :
    Assn σ :=
  fun s => match c.run.run s with
    | (.ok a, s')    => Q a s'
    | (.error e, s') => E e s'

-- failing: only E matters
theorem wpE_throw (e : String) :
    wpE (throw e) Q E = E e := rfl

-- sequence: both parts get the same E
-- (the proof looks at how c ends; it is in the course library)
theorem wpE_bind (c : FailM σ α) (rest : α → FailM σ β) :
    wpE (c >>= rest) R E = wpE c (fun a => wpE (rest a) R E) E :=
  Clai.WP.wpE_bind c rest R E

end Slide48

-- Slide 50 — When can the average not crash?

namespace Slide50
open Clai.Hoare Clai.WP

-- Must not fail: E is false.
example (s : Stats) :
    wpE average (fun _ _ => True) (fun _ _ => False) s
      ↔ s.count ≠ 0 := by
  simp [average, divide]

-- May fail: E is true.
example (s : Stats) :
    wpE average (fun _ _ => True) (fun _ _ => True) s := by
  simp [average, divide]

end Slide50

-- Slide 51 — The swap, with checked subtraction

namespace Slide51
open Clai.Hoare Clai.WP
variable {σ : Type}

-- Subtraction that fails where 2 - 7 would give 0.
def minus (a b : Nat) : FailM σ Nat :=
  if a < b then throw "below zero" else pure (a - b)

def swapE : FailM XY Unit := do
  let s ← get
  let d ← minus s.x s.y                          -- x := x - y
  set { s with x := d }
  modify fun s => { s with y := s.y + s.x }      -- y := y + x
  let s ← get
  let d ← minus s.y s.x                          -- x := y - x
  set { s with x := d }

end Slide51

-- Slide 52 — From which starts can the swap not fail?

namespace Slide52
open Clai.Hoare Clai.WP

-- From which starts can the swap not fail?
example (s : XY) :
    wpE swapE (fun _ _ => True) (fun _ _ => False) s
      ↔ s.y ≤ s.x := by
  simp [swapE, minus]

end Slide52

-- ============================================================
--  Part 3.  Class exercise 11.1 — rent
-- ============================================================

namespace Exercise
open Clai.Hoare Clai.WP

-- The state is the balance of an account.  `pay n` takes `n` units out,
-- and fails when the account does not hold that much.
def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)

-- `rent k` pays a rent of 10 units, `k` times.
def rent : Nat → FailM Nat Unit
  | 0     => pure ()
  | k + 1 => do pay 10; rent k

#eval ((rent 3).run.run 35).1      -- Except.ok ()
#eval ((rent 3).run.run 25).1      -- Except.error "not enough money"

-- From which start balances can `rent k` not fail?  Replace `True` by
-- your answer, a condition on `k` and `b`, and prove the equivalence.
theorem rent_safe (k b : Nat) :
    wpE (rent k) (fun _ _ => True) (fun _ _ => False) b ↔ True := by
  sorry

end Exercise
