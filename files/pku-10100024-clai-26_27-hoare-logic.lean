/-! # Hoare logic — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and nothing else: no Mathlib, no
other library.

How to run
* Online: paste into https://live.lean-lang.org.
* Or locally: open this file in VS Code with the "Lean 4" extension, or
  run `lean hoare-logic.lean`.  Results of `#eval`/`#check` appear in the
  Infoview.

`-- Slide N` names the page of the deck the code appears on.  The file is
cumulative: a later slide uses the definitions and rules of the earlier
ones, so keep it in one piece.  Class exercise 10.1 is at the end.
-/

set_option linter.unusedVariables false

variable {σ : Type}

-- Slide 4 — A three-line program

-- Swap two numbers without a third variable.
def swap (x y : Nat) : Nat × Nat :=
  let x := x - y
  let y := y + x
  let x := y - x
  (x, y)

-- Three tests.  `#guard` fails the file if the test is false.
#guard swap 7 2 = (2, 7)
#guard swap 9 9 = (9, 9)
#guard swap 5 0 = (0, 5)

-- Slide 5 — A fourth test

#guard swap 2 7 = (7, 7)      -- not (7, 2)

-- Slide 9 — A program with a state, in Lean

-- The state is one integer, x.  A program changes the state.
def incr : StateM Int Unit := modify (· + 1)       -- x := x + 1

#eval (incr.run 1).2       -- start in 1, end in 2
#eval (incr.run (-5)).2    -- start in -5, end in -4

-- An assertion is a property of the state.
abbrev Assn (σ : Type) := σ → Prop

example : Assn Int := fun x => x = 1               -- {x = 1}
example : Assn Int := fun x => x > 0               -- {x > 0}

-- Slide 10 — The triple, in Lean

-- From every state s where P holds,
-- running c ends in a state where Q holds.
def Triple (P : Assn σ) (c : StateM σ Unit) (Q : Assn σ) : Prop :=
  ∀ s, P s → Q (c.run s).2

-- Written with brackets, as on paper.
syntax:lead "⦃" term "⦄ " term:lead " ⦃" term "⦄" : term
macro_rules | `(⦃$P⦄ $c ⦃$Q⦄) => `(Triple $P $c $Q)

#check ⦃fun x => x = 1⦄ incr ⦃fun x => x = 2⦄      -- a Prop

-- Slide 11 — Two triples, checked

-- {x = 1} x := x + 1 {x = 2} holds.
example : ⦃fun x => x = 1⦄ incr ⦃fun x => x = 2⦄ := by
  intro x h          -- a start state x, with h : x = 1
  show x + 1 = 2     -- the end state is x + 1
  omega

-- {true} x := x + 1 {x > 0} does not: start in -5.
example : ¬ ⦃fun _ => True⦄ incr ⦃fun x => x > 0⦄ := by
  intro h
  have : (-5 : Int) + 1 > 0 := h (-5) trivial
  omega

-- Slide 15 — Assignment, in Lean

-- `modify f` is the assignment s := f s.
-- The state after is f s, so ask for Q (f s) before.
theorem rule_modify (f : σ → σ) (Q : Assn σ) :
    ⦃fun s => Q (f s)⦄ modify f ⦃Q⦄ :=
  fun s h => h

-- {x + 1 > 5} x := x + 1 {x > 5}
example : ⦃fun x => x + 1 > 5⦄ incr ⦃fun x => x > 5⦄ :=
  rule_modify (· + 1) (fun x => x > 5)

-- Slide 17 — The sequence rule

theorem rule_seq {P R Q : Assn σ} {c₁ c₂ : StateM σ Unit}
    (h₁ : ⦃P⦄ c₁ ⦃R⦄) (h₂ : ⦃R⦄ c₂ ⦃Q⦄) :
    ⦃P⦄ (do c₁; c₂) ⦃Q⦄ :=
  fun s hs => h₂ _ (h₁ s hs)

-- Slide 19 — The consequence rule

theorem rule_conseq {P P' Q Q' : Assn σ} {c : StateM σ Unit}
    (hp : ∀ s, P s → P' s) (h : ⦃P'⦄ c ⦃Q'⦄) (hq : ∀ s, Q' s → Q s) :
    ⦃P⦄ c ⦃Q⦄ :=
  fun s hs => hq _ (h s (hp s hs))

-- The common case: only the precondition changes.
theorem rule_pre {P P' Q : Assn σ} {c : StateM σ Unit}
    (hp : ∀ s, P s → P' s) (h : ⦃P'⦄ c ⦃Q⦄) : ⦃P⦄ c ⦃Q⦄ :=
  fun s hs => h s (hp s hs)

-- Slide 21 — The same proof, in Lean

def twice : StateM Int Unit := do
  modify (· + 1)                             -- x := x + 1
  modify (· * 2)                             -- x := x * 2

example : ⦃fun x => x = 3⦄ twice ⦃fun x => x = 8⦄ := by
  refine rule_seq (R := fun x => x = 4) ?_ ?_   -- the midpoint
  · refine rule_pre ?_ (rule_modify _ _)        -- first assignment
    intro x h
    show x + 1 = 4
    omega
  · refine rule_pre ?_ (rule_modify _ _)        -- second assignment
    intro x h
    show x * 2 = 8
    omega

-- Slide 23 — The conditional rule

-- The test b looks at the state: `← get` reads it.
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

theorem rule_skip (P : Assn σ) : ⦃P⦄ pure () ⦃P⦄ :=
  fun s h => h

-- Slide 24 — Absolute value, proved

def absolute : StateM Int Unit := do
  if (← get) < 0 then modify (fun x => -x) else pure ()

example : ⦃fun _ => True⦄ absolute ⦃fun x => x ≥ 0⦄ := by
  refine rule_if (b := fun x => x < 0) ?_ ?_
  · refine rule_pre ?_ (rule_modify _ _)        -- the branch x < 0
    intro x h
    show -x ≥ 0
    omega
  · refine rule_pre ?_ (rule_skip _)            -- the branch ¬ x < 0
    intro x h
    omega

-- Slide 32 — Back to the first program

-- {y ≤ x} swap {the two numbers are exchanged}
theorem swap_ok (x y : Nat) (h : y ≤ x) : swap x y = (y, x) := by
  simp [swap]
  omega

-- Without the precondition the claim is false, and one state shows it.
example : ¬ ∀ x y, swap x y = (y, x) := by
  intro h
  have := h 2 7
  simp [swap] at this

-- Class exercise 10.1 — three assignments

def prog : StateM Int Unit := do
  modify (· * 2)
  modify (· + 1)
  modify (· * 3)

theorem prog_spec (n : Int) :
    ⦃fun x => x = n⦄ prog ⦃fun x => x = 6 * n + 3⦄ := by
  sorry
