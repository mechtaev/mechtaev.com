import Std.Do
import Std.Tactic.Do

/-! # Verification conditions — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and nothing else: no Mathlib, no
other library.  `Std.Do` comes with Lean.

How to run
* Online: paste into https://live.lean-lang.org.
* Or locally: open this file in VS Code with the "Lean 4" extension, or
  run `lean verification-conditions.lean`.  Results of `#eval`/`#print`
  appear in the Infoview.

The file has three parts.

1. The library.  `Clai.VC`: the lecture's programs and their triples.
   `Clai.Machine`: the miniature machine of the last part, the
   assertions `p ↦ v` and `P ∗ Q`, and the contract of `swap`.
2. The slides.  `-- Slide N` names the page of the deck the code appears
   on.  Each slide is in its own namespace, because a slide that shows a
   definition states it again under the same name as the library.
3. Class exercise 13.1, at the end.

`mvcgen` prints a warning on every use.  Each part turns it off with
`set_option mvcgen.warning false`; slide 39 shows the warning once.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- ============================================================
--  Part 1.  The library
-- ============================================================

/-! # Verification conditions: Lean's own tool

The verification-conditions lecture's shared development. The programs
are ordinary Lean definitions (`let mut`, `for`, `return`), the triple is
the library's (`Std.Do`), and the tactic `mvcgen` goes through a program
backwards and leaves the checks:

* a line leaves none: the condition before it is computed;
* an `if` leaves one for each path;
* a `for` loop leaves three, once it has an invariant
  (`mvcgen [f] invariants · ⇓⟨pos, s⟩ => ⌜…⌝`);
* a `while` loop also needs a measure, a number that gets smaller on
  every pass, because nothing else says that it stops;
* at a call of a program with a triple marked `@[spec]`, the triple is
  used and the program is not opened.

In an invariant `pos` is a position in the list the loop runs over:
`pos.prefix` are the items seen and `pos.suffix` the items left.
-/

open Std.Do


namespace Clai.VC
set_option mvcgen.warning false

/-! ## 1. Lines and conditionals -/

/-- `y := x; y := y + 1; y := y * 2` -/
def twice (x : Int) : Id Int := do
  let mut y := x
  y := y + 1
  y := y * 2
  return y

theorem twice_spec (x : Int) :
    ⦃⌜True⌝⦄ twice x ⦃⇓ r => ⌜r = 2 * x + 2⌝⦄ := by
  mvcgen [twice]
  omega

/-- Bring `x` into the range from `lo` to `hi`.  Two conditionals, four
paths. -/
def clamp (lo hi x : Int) : Id Int := do
  let mut y := x
  if y < lo then
    y := lo
  if y > hi then
    y := hi
  return y

theorem clamp_spec (lo hi x : Int) :
    ⦃⌜lo ≤ hi⌝⦄ clamp lo hi x ⦃⇓ r => ⌜lo ≤ r ∧ r ≤ hi⌝⦄ := by
  mvcgen [clamp]
  case vc1 => omega
  case vc2 => omega
  case vc3 => omega
  case vc4 => omega

/-- `y := x; if y < 0 then y := -y` -/
def absolute (x : Int) : Id Int := do
  let mut y := x
  if y < 0 then
    y := -y
  return y

theorem absolute_spec (x : Int) :
    ⦃⌜True⌝⦄ absolute x ⦃⇓ r => ⌜r ≥ 0⌝⦄ := by
  mvcgen [absolute]
  case vc1 => grind
  case vc2 => grind

/-! ## 2. Loops -/

/-- The sum of a list, with a variable that changes. -/
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

theorem sumL_spec (xs : List Nat) :
    ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄ := by
  mvcgen [sumL] invariants
  · ⇓⟨pos, s⟩ => ⌜s = pos.prefix.sum⌝
  with grind

/-- The triple, used at the start `True`: an equation about a function. -/
theorem sumL_eq (xs : List Nat) : sumL xs = xs.sum :=
  sumL_spec xs trivial

/-- Squares without multiplication: add the first `n` odd numbers. -/
def squares (n : Nat) : Id Nat := do
  let mut total := 0
  let mut next := 1
  for _ in List.range n do
    total := total + next
    next := next + 2
  return total

theorem squares_spec (n : Nat) :
    ⦃⌜True⌝⦄ squares n ⦃⇓ r => ⌜r = n * n⌝⦄ := by
  mvcgen [squares] invariants
  · ⇓⟨pos, total, next⟩ =>
      ⌜total = pos.prefix.length * pos.prefix.length
        ∧ next = 2 * pos.prefix.length + 1⌝
  with grind

/-- The value of a polynomial: the coefficients, highest power first. -/
def eval (x : Int) : List Int → Int
  | []      => 0
  | c :: cs => c * x ^ cs.length + eval x cs

/-- Horner's rule: no power is computed. -/
def horner (x : Int) (cs : List Int) : Id Int := do
  let mut acc := 0
  for c in cs do
    acc := acc * x + c
  return acc

/-- One more coefficient at the end: the step of Horner's rule. -/
theorem eval_append (x c : Int) (cs : List Int) :
    eval x (cs ++ [c]) = eval x cs * x + c := by
  induction cs with
  | nil => simp [eval]
  | cons d ds ih => simp [eval, ih, Int.pow_succ]; grind

theorem horner_spec (x : Int) (cs : List Int) :
    ⦃⌜True⌝⦄ horner x cs ⦃⇓ r => ⌜r = eval x cs⌝⦄ := by
  mvcgen [horner] invariants
  · ⇓⟨pos, acc⟩ => ⌜acc = eval x pos.prefix⌝
  case vc1.step pref c suff _ b acc h =>
    simp [acc, h, eval_append]

/-! ## 3. Loops that may not stop -/

/-- Euclid's algorithm. -/
def gcdL (a b : Nat) : Id Nat := do
  let mut x := a
  let mut y := b
  while y ≠ 0 do
    let t := x % y
    x := y
    y := t
  return x

/-- What one pass keeps. -/
theorem gcd_step (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

/-- The measure is `y`; the invariant is `gcd x y = gcd a b`. -/
theorem gcdL_spec (a b : Nat) :
    ⦃⌜True⌝⦄ gcdL a b ⦃⇓ r => ⌜r = Nat.gcd a b⌝⦄ := by
  mvcgen [gcdL] invariants
  · fun (_, y) => ⟨y⟩
  · ⇓ c => match c with
      | .inl (x, y) => ⌜Nat.gcd x y = Nat.gcd a b⌝
      | .inr (x, _) => ⌜x = Nat.gcd a b⌝
  case vc1 s m x y hy t h =>
    simp at h ⊢
    exact ⟨by rw [h.1]; exact Nat.mod_lt x (by omega),
           by rw [gcd_step]; exact h.2⟩
  case vc2 s m x y hy h =>
    simp at h hy
    rw [← h.2, show s.snd = 0 from hy, Nat.gcd_zero_right]

theorem gcdL_eq (a b : Nat) : gcdL a b = Nat.gcd a b :=
  gcdL_spec a b trivial

/-- Binary search: the first place where an item is at least `t`. -/
def lowerBound (a : Array Nat) (t : Nat) : Id Nat := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let m := (lo + hi) / 2
    if a[m]! < t then lo := m + 1 else hi := m
  return lo

def Sorted (a : Array Nat) : Prop :=
  ∀ i j, i ≤ j → j < a.size → a[i]! ≤ a[j]!

/-- Every item before place `k` is below `t`. -/
def Below (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, i < k → a[i]! < t

/-- Every item from place `k` on is at least `t`. -/
def AtLeast (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, k ≤ i → i < a.size → t ≤ a[i]!

/-- In a sorted array one comparison at `m` decides every item up to `m`. -/
theorem below_step {a : Array Nat} {t m : Nat} (hs : Sorted a)
    (hm : a[m]! < t) (hlt : m < a.size) : Below a t (m + 1) := by
  intro i hi
  have := hs i m (by omega) hlt
  omega

/-- And every item from `m` on. -/
theorem atLeast_step {a : Array Nat} {t m : Nat} (hs : Sorted a)
    (hm : ¬ a[m]! < t) : AtLeast a t m := by
  intro i h1 h2
  have := hs m i h1 h2
  omega

/-- The measure is `hi - lo`.  The invariant: every item before `lo` is
below `t`, every item from `hi` on is at least `t`. -/
theorem lowerBound_spec (a : Array Nat) (t : Nat) (hs : Sorted a) :
    ⦃⌜True⌝⦄ lowerBound a t
    ⦃⇓ r => ⌜r ≤ a.size ∧ Below a t r ∧ AtLeast a t r⌝⦄ := by
  mvcgen [lowerBound] invariants
  · fun (lo, hi) => ⟨hi - lo⟩
  · ⇓ c => match c with
      | .inl (lo, hi) =>
          ⌜lo ≤ hi ∧ hi ≤ a.size ∧ Below a t lo ∧ AtLeast a t hi⌝
      | .inr (lo, _) => ⌜lo ≤ a.size ∧ Below a t lo ∧ AtLeast a t lo⌝
  case vc1 s _ lo hi hlt m hm lo' h =>
    simp at h ⊢
    exact ⟨by omega, by omega, h.2.2.1,
           below_step hs hm (by omega), h.2.2.2.2⟩
  all_goals simp at *
  all_goals grind [atLeast_step, Below, AtLeast]

/-! ## 4. Calls -/

/-- A counter: return the current number, then add one. -/
def next : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  return n

@[spec] theorem next_spec (k : Nat) :
    ⦃fun s => ⌜s = k⌝⦄ next ⦃⇓ r s => ⌜r = k ∧ s = k + 1⌝⦄ := by
  mvcgen [next]
  grind

/-- Two numbers from the counter. -/
def two : StateM Nat (Nat × Nat) := do
  let a ← next
  let b ← next
  return (a, b)

theorem two_spec : ⦃⌜True⌝⦄ two ⦃⇓ r => ⌜r.1 ≠ r.2⌝⦄ := by
  mvcgen [two]
  grind

/-! ## 5. Programs that can fail -/

/-- A program on a state `σ` that can fail with a message. -/
abbrev FailM (σ : Type) := ExceptT String (StateM σ)

/-- Take `n` units out of the account; fail when it does not hold them. -/
def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)

/-- May fail: the goal is about the runs that do not. -/
theorem pay_may (n k : Nat) :
    ⦃fun b => ⌜b = k⌝⦄ pay n ⦃⇓? _ b => ⌜b + n = k⌝⦄ := by
  mvcgen [pay]
  grind

/-- Must not fail. -/
@[spec] theorem pay_spec (n k : Nat) :
    ⦃fun b => ⌜b = k ∧ n ≤ k⌝⦄ pay n ⦃⇓ _ b => ⌜b = k - n⌝⦄ := by
  mvcgen [pay] with grind

/-- Pay a rent of 10 units, `k` times. -/
def rent (k : Nat) : FailM Nat Unit := do
  for _ in List.range k do
    pay 10

/-- The invariant: enough money for the payments that are left. -/
theorem rent_safe (k : Nat) :
    ⦃fun b => ⌜10 * k ≤ b⌝⦄ rent k ⦃⇓ _ => ⌜True⌝⦄ := by
  mvcgen [rent] invariants
  · ⇓⟨pos, _⟩ b => ⌜10 * pos.suffix.length ≤ b⌝
  with grind

/-! ## 6. Leaving a loop early -/

/-- Is `t` in the list? Stop at the first item that is `t`. -/
def contains (xs : List Nat) (t : Nat) : Id Bool := do
  for x in xs do
    if x = t then return true
  return false

theorem contains_spec (xs : List Nat) (t : Nat) :
    ⦃⌜True⌝⦄ contains xs t ⦃⇓ r => ⌜r = true ↔ t ∈ xs⌝⦄ := by
  mvcgen [contains] invariants
  · Invariant.withEarlyReturnNewDo
      (onContinue := fun pos _ => ⌜t ∉ pos.prefix⌝)
      (onReturn   := fun r _ => ⌜r = true ∧ t ∈ xs⌝)
  with grind

end Clai.VC

/-! # A machine with a memory, and assertions that own cells

The last part of the verification-conditions lecture: a miniature of the
setting in which AlphaProof Code proves compiled code.

* The machine has registers and a memory.  An address holds a number or
  is not mapped; reading or writing an address that is not mapped is a
  fault.  The two instructions are simplified forms of the Arm
  instructions `ldr` and `str`.
* `RunsTo code P Q` is the triple: from every state in `P` the code runs
  to its end with no fault, and ends in `Q`.
* Assertions about memory are those of separation logic.  `p ↦ v` says
  that the memory is the one cell `p` holding `v`, and `P ∗ Q` that the
  memory splits into two parts with no address in common, one in `P` and
  one in `Q`.

A contract is stated with a rest `F` (`p ↦ a ∗ q ↦ b ∗ F`), for every
`F`: whatever else the memory holds is still there afterwards.  This is
the frame rule, built into the contract.
-/


namespace Clai.Machine

/-! ## 1. The machine -/

/-- Memory: an address holds a number, or is not mapped. -/
abbrev Mem := Nat → Option Nat

/-- Four of the registers. -/
inductive Reg where
  | x0 | x1 | x8 | x9
deriving DecidableEq, Repr

/-- Two instructions. -/
inductive Instr where
  | ldr (rd rn : Reg)        -- rd := the number at the address in rn
  | str (rs rn : Reg)        -- the number at the address in rn := rs

structure State where
  reg : Reg → Nat
  mem : Mem

def setReg (f : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat :=
  fun r' => if r' = r then v else f r'

def setMem (m : Mem) (p v : Nat) : Mem :=
  fun a => if a = p then some v else m a

/-- One instruction.  `none` is a fault: the address is not mapped. -/
def step : Instr → State → Option State
  | .ldr rd rn, s => (s.mem (s.reg rn)).map fun v =>
      { s with reg := setReg s.reg rd v }
  | .str rs rn, s => (s.mem (s.reg rn)).map fun _ =>
      { s with mem := setMem s.mem (s.reg rn) (s.reg rs) }

/-- Straight-line code: the instructions run in order. -/
def exec : List Instr → State → Option State
  | [],      s => some s
  | i :: is, s => (step i s).bind (exec is)

/-- The triple: from every state in `P` the code runs to its end with no
fault, and ends in `Q`. -/
def RunsTo (code : List Instr) (P Q : State → Prop) : Prop :=
  ∀ s, P s → ∃ s', exec code s = some s' ∧ Q s'

/-! ## 2. Assertions about memory -/

/-- An assertion is a set of memories. -/
def Assn := Mem → Prop

def Disjoint (m1 m2 : Mem) : Prop := ∀ a, m1 a = none ∨ m2 a = none

def join (m1 m2 : Mem) : Mem := fun a => (m1 a).or (m2 a)

/-- `p ↦ v`: the memory is the one cell `p`, and it holds `v`. -/
def pointsTo (p v : Nat) : Assn :=
  fun m => m = fun a => if a = p then some v else none

/-- `P ∗ Q`: the memory splits into two parts with no address in common,
one in `P` and one in `Q`. -/
def sep (P Q : Assn) : Assn :=
  fun m => ∃ m1 m2, Disjoint m1 m2 ∧ m = join m1 m2 ∧ P m1 ∧ Q m2

@[inherit_doc] infixr:70 " ↦ " => pointsTo
@[inherit_doc] infixr:60 " ∗ " => sep

/-- Reading a cell that the assertion owns. -/
theorem load_of {p a : Nat} {F : Assn} {m : Mem} (h : (p ↦ a ∗ F) m) :
    m p = some a := by
  obtain ⟨m1, m2, _, rfl, rfl, _⟩ := h
  simp [join]

/-- Writing a cell that the assertion owns: the rest `F` is untouched. -/
theorem store_of {p a : Nat} (b : Nat) {F : Assn} {m : Mem}
    (h : (p ↦ a ∗ F) m) : (p ↦ b ∗ F) (setMem m p b) := by
  obtain ⟨m1, m2, hd, rfl, rfl, h2⟩ := h
  refine ⟨_, m2, ?_, ?_, rfl, h2⟩
  · intro x
    cases hd x with
    | inl h => by_cases hx : x = p <;> simp_all
    | inr h => exact .inr h
  · funext x
    by_cases hx : x = p <;> simp [setMem, join, hx]

/-- The order of the parts does not matter. -/
theorem sep_swap {P Q R : Assn} {m : Mem} (h : (P ∗ Q ∗ R) m) :
    (Q ∗ P ∗ R) m := by
  obtain ⟨m1, m23, hd, rfl, hp, m2, m3, hd', rfl, hq, hr⟩ := h
  refine ⟨m2, join m1 m3, ?_, ?_, hq, m1, m3, ?_, rfl, hp, hr⟩
  · intro a
    have := hd a; have := hd' a
    simp only [join] at *
    cases h1 : m1 a <;> cases h2 : m2 a <;> cases h3 : m3 a <;> simp_all
  · funext a
    have := hd a; have := hd' a
    simp only [join] at *
    cases h1 : m1 a <;> cases h2 : m2 a <;> cases h3 : m3 a <;> simp_all
  · intro a
    have := hd a; have := hd' a
    simp only [join] at *
    cases h1 : m1 a <;> cases h2 : m2 a <;> cases h3 : m3 a <;> simp_all

/-- Two cells in one assertion are two different addresses. -/
theorem no_alias {p a b : Nat} {F : Assn} {m : Mem} :
    ¬ (p ↦ a ∗ p ↦ b ∗ F) m := by
  rintro ⟨m1, m23, hd, rfl, rfl, m2, m3, hd', rfl, rfl, _⟩
  have := hd p
  simp [join] at this

/-! ## 3. A compiled function, and its contract -/

/-- `swap(p, q)` as the Rust compiler writes it for
`fn mem_swap(a: &mut u64, b: &mut u64)`.  The caller puts `p` in `x0`
and `q` in `x1`. -/
def swap : List Instr :=
  [ .ldr .x8 .x1,      -- x8 := *q
    .ldr .x9 .x0,      -- x9 := *p
    .str .x8 .x0,      -- *p := x8
    .str .x9 .x1 ]     -- *q := x9

/-- The contract of `swap`, for every rest `F` of the memory. -/
theorem swap_ok (p q a b : Nat) (F : Assn) :
    RunsTo swap
      (fun s => s.reg .x0 = p ∧ s.reg .x1 = q ∧ (p ↦ a ∗ q ↦ b ∗ F) s.mem)
      (fun s => (p ↦ b ∗ q ↦ a ∗ F) s.mem) := by
  intro s ⟨h0, h1, hm⟩
  have m1 := store_of b hm
  have m2 := store_of a (sep_swap m1)
  have run : exec swap s = some
      { reg := setReg (setReg s.reg .x8 b) .x9 a,
        mem := setMem (setMem s.mem p b) q a } := by
    simp [swap, exec, step, setReg, h0, h1, load_of hm,
      load_of (sep_swap hm), load_of (sep_swap m1)]
  exact ⟨_, run, sep_swap m2⟩

/-- The frame, used: a third cell `r` that `swap` does not mention keeps
its number.  Take `F := r ↦ c`. -/
theorem swap_frame (p q r a b c : Nat) :
    RunsTo swap
      (fun s => s.reg .x0 = p ∧ s.reg .x1 = q ∧ (p ↦ a ∗ q ↦ b ∗ r ↦ c) s.mem)
      (fun s => (p ↦ b ∗ q ↦ a ∗ r ↦ c) s.mem) :=
  swap_ok p q a b (r ↦ c)

end Clai.Machine

-- ============================================================
--  Part 2.  The slides
-- ============================================================

-- Slide 5 — The program, and its goal

namespace Slide05
open Std.Do
set_option mvcgen.warning false

-- Id Nat: no state and no failure.  The result is a number.
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

#eval sumL [3, 1, 4, 1, 5]               -- 14
#eval sumL []                            -- 0

-- A test is about one list.  The goal is about every list xs:
--   ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄

end Slide05

-- Slide 7 — The same triple, proved

namespace Slide07
open Std.Do
set_option mvcgen.warning false
variable {σ : Type}

-- For a program c that changes a state, Lean's triple says:
-- from every start state in P, the end state is in Q.
theorem same_triple (P Q : σ → Prop) (c : StateM σ Unit) :
    ⦃fun s => ⌜P s⌝⦄ c ⦃⇓ _ s => ⌜Q s⌝⦄
      ↔ ∀ s, P s → Q (c.run s).2 := by
  constructor <;> intro h s hp <;>
    simpa [wp, StateT.run, Id.run] using h s hp

end Slide07

-- Slide 9 — Lines: computed

namespace Slide09
open Std.Do
set_option mvcgen.warning false

def twice (x : Int) : Id Int := do
  let mut y := x
  y := y + 1
  y := y * 2
  return y

theorem twice_spec (x : Int) :
    ⦃⌜True⌝⦄ twice x ⦃⇓ r => ⌜r = 2 * x + 2⌝⦄ := by
  mvcgen [twice]       -- [twice]: open the definition of twice
  -- One check is left, and the program is not in it:
  --   y1 : Int := x + 1
  --   y2 : Int := y1 * 2
  --   ⊢ y2 = 2 * x + 2
  omega

end Slide09

-- Slide 11 — Two conditionals, four checks

namespace Slide11
open Std.Do
set_option mvcgen.warning false

-- Bring x into the range from lo to hi.
def clamp (lo hi x : Int) : Id Int := do
  let mut y := x
  if y < lo then
    y := lo
  if y > hi then
    y := hi
  return y

theorem clamp_spec (lo hi x : Int) :
    ⦃⌜lo ≤ hi⌝⦄ clamp lo hi x ⦃⇓ r => ⌜lo ≤ r ∧ r ≤ hi⌝⦄ := by
  mvcgen [clamp]       -- every check also knows the start:  lo ≤ hi
  case vc1 => omega    --  x < lo,   lo > hi   ⊢ lo ≤ hi ∧ hi ≤ hi
  case vc2 => omega    --  x < lo,  ¬lo > hi   ⊢ lo ≤ lo ∧ lo ≤ hi
  case vc3 => omega    -- ¬x < lo,   x > hi    ⊢ lo ≤ hi ∧ hi ≤ hi
  case vc4 => omega    -- ¬x < lo,  ¬x > hi    ⊢ lo ≤ x  ∧ x ≤ hi

end Slide11

-- Slide 12 — An open check points at a run

namespace Slide12
open Std.Do
set_option mvcgen.warning false
def clamp (lo hi x : Int) : Id Int := do
  let mut y := x
  if y < lo then
    y := lo
  if y > hi then
    y := hi
  return y

-- The same goal from any start.
example (lo hi x : Int) :
    ⦃⌜True⌝⦄ clamp lo hi x ⦃⇓ r => ⌜lo ≤ r ∧ r ≤ hi⌝⦄ := by
  mvcgen [clamp]
  case vc2 => omega
  case vc4 => omega
  -- Two checks are left, and no tactic will close them:
  --   vc1    x < lo,  lo > hi   ⊢ lo ≤ hi ∧ hi ≤ hi
  --   vc3   ¬x < lo,  x > hi    ⊢ lo ≤ hi ∧ hi ≤ hi
  all_goals sorry

-- An open check names a path and what is known on it.
-- vc1 says where to look: a run with x < lo and lo > hi.
#eval clamp 5 1 0                        -- 1, and 1 is below lo = 5

end Slide12

-- Slide 14 — The sum, proved

namespace Slide14
open Std.Do
set_option mvcgen.warning false
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

theorem sumL_spec (xs : List Nat) :
    ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄ := by
  mvcgen [sumL] invariants
  · ⇓⟨pos, s⟩ => ⌜s = pos.prefix.sum⌝
  with grind

-- pos         a position in the list xs
-- pos.prefix  the items seen;  pos.suffix  the items left
-- s           the variable that changes
-- with grind  the prover for the checks

end Slide14

-- Slide 16 — The step check, by hand

namespace Slide16
open Std.Do
set_option mvcgen.warning false
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

example (xs : List Nat) :
    ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄ := by
  mvcgen [sumL] invariants
  · ⇓⟨pos, s⟩ => ⌜s = pos.prefix.sum⌝
  -- The tool closes entry and exit itself.  The step is left:
  case vc1.step pref cur suff _ b s h =>
    -- pref cur suff : the items seen, the current item, the items left
    -- b             : the variable before the pass
    -- s : Nat := b + cur                 the variable after the pass
    -- h : b = pref.sum                   the invariant before the pass
    -- ⊢ s = (pref ++ [cur]).sum          the invariant after the pass
    rw [List.sum_append, ← h]
    -- ⊢ s = b + [cur].sum
    simp [s]

end Slide16

-- Slide 17 — A wrong invariant leaves a check open

namespace Slide17
open Std.Do
set_option mvcgen.warning false
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s

example (xs : List Nat) :
    ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄ := by
  mvcgen [sumL] invariants
  · ⇓⟨pos, s⟩ => ⌜s = xs.sum⌝            -- the goal itself
  -- Two checks are left.  Lean writes b for s, and cur for x.
  --
  -- case vc2.pre                        on entry
  --   ⊢ 0 = xs.sum
  --
  -- case vc1.step                       the body keeps it
  --   h : b = xs.sum
  --   ⊢ b + cur = xs.sum
  all_goals sorry

-- On entry the sum is not there yet: 0 = xs.sum is false for [1].

end Slide17

-- Slide 18 — A clever program, a plain goal

namespace Slide18
open Std.Do
set_option mvcgen.warning false

-- The value of a polynomial.  The coefficients, highest power first:
--   eval 10 [3, 0, 7]  =  3 * 10^2 + 0 * 10 + 7
def eval (x : Int) : List Int → Int
  | []      => 0
  | c :: cs => c * x ^ cs.length + eval x cs

-- Horner's rule: one multiplication for each coefficient, and no power.
def horner (x : Int) (cs : List Int) : Id Int := do
  let mut acc := 0
  for c in cs do
    acc := acc * x + c
  return acc

#eval eval 10 [3, 0, 7]                  -- 307
#eval horner 10 [3, 0, 7]                -- 307

end Slide18

-- Slide 19 — The check needs a fact about lists

namespace Slide19
open Std.Do
set_option mvcgen.warning false
def eval (x : Int) : List Int → Int
  | []      => 0
  | c :: cs => c * x ^ cs.length + eval x cs
def horner (x : Int) (cs : List Int) : Id Int := do
  let mut acc := 0
  for c in cs do
    acc := acc * x + c
  return acc

-- One more coefficient at the end.  Proved by induction on the list.
theorem eval_append (x c : Int) (cs : List Int) :
    eval x (cs ++ [c]) = eval x cs * x + c := by
  induction cs with
  | nil => simp [eval]
  | cons d ds ih => simp [eval, ih, Int.pow_succ]; grind

theorem horner_spec (x : Int) (cs : List Int) :
    ⦃⌜True⌝⦄ horner x cs ⦃⇓ r => ⌜r = eval x cs⌝⦄ := by
  mvcgen [horner] invariants
  · ⇓⟨pos, acc⟩ => ⌜acc = eval x pos.prefix⌝
  case vc1.step pref c suff _ b acc h =>
    -- h : b = eval x pref
    -- ⊢ b * x + c = eval x (pref ++ [c])       this is eval_append
    simp [acc, h, eval_append]

end Slide19

-- Slide 21 — Euclid's algorithm

namespace Slide21
open Std.Do
set_option mvcgen.warning false

-- Euclid's algorithm.  Nothing in the program says that the loop stops.
def gcdL (a b : Nat) : Id Nat := do
  let mut x := a
  let mut y := b
  while y ≠ 0 do
    let t := x % y
    x := y
    y := t
  return x

#eval gcdL 12 18                         -- 6

-- What one pass keeps.  A fact about gcd, with no program in it.
theorem gcd_step (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

end Slide21

-- Slide 22 — The measure and the invariant

namespace Slide22
open Std.Do
set_option mvcgen.warning false
def gcdL (a b : Nat) : Id Nat := do
  let mut x := a
  let mut y := b
  while y ≠ 0 do
    let t := x % y
    x := y
    y := t
  return x
theorem gcd_step (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]

theorem gcdL_spec (a b : Nat) :
    ⦃⌜True⌝⦄ gcdL a b ⦃⇓ r => ⌜r = Nat.gcd a b⌝⦄ := by
  mvcgen [gcdL] invariants
  · fun (_, y) => ⟨y⟩                                -- the measure
  · ⇓ c => match c with
      | .inl (x, y) => ⌜Nat.gcd x y = Nat.gcd a b⌝   -- before a pass
      | .inr (x, _) => ⌜x = Nat.gcd a b⌝             -- after the loop
  case vc1 s k x y hy t h =>           -- a pass.  s is the pair (x, y)
    simp at h ⊢     -- hy : y ≠ 0    h : k = y ∧ gcd x y = gcd a b
                    -- ⊢ x % y < k ∧ gcd y (x % y) = gcd a b
    exact ⟨by rw [h.1]; exact Nat.mod_lt x (by omega),
           by rw [gcd_step]; exact h.2⟩
  case vc2 s k x y hy h =>             -- the exit
    simp at h hy    -- hy : y = 0    ⊢ x = gcd a b
    rw [← h.2, show s.snd = 0 from hy, Nat.gcd_zero_right]

end Slide22

-- Slide 24 — Binary search

namespace Slide24
open Std.Do
set_option mvcgen.warning false

-- The first place where an item is at least t.
def lowerBound (a : Array Nat) (t : Nat) : Id Nat := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let m := (lo + hi) / 2
    if a[m]! < t then lo := m + 1 else hi := m
  return lo
#eval lowerBound #[1, 3, 3, 7, 9, 12, 15] 8      -- 4

def Sorted (a : Array Nat) : Prop :=
  ∀ i j, i ≤ j → j < a.size → a[i]! ≤ a[j]!
def Below (a : Array Nat) (t k : Nat) : Prop :=      -- before place k
  ∀ i, i < k → a[i]! < t
def AtLeast (a : Array Nat) (t k : Nat) : Prop :=    -- from place k on
  ∀ i, k ≤ i → i < a.size → t ≤ a[i]!

end Slide24

-- Slide 25 — One check, read slowly

namespace Slide25
open Std.Do
set_option mvcgen.warning false
def lowerBound (a : Array Nat) (t : Nat) : Id Nat := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let m := (lo + hi) / 2
    if a[m]! < t then lo := m + 1 else hi := m
  return lo
def Sorted (a : Array Nat) : Prop :=
  ∀ i j, i ≤ j → j < a.size → a[i]! ≤ a[j]!
def Below (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, i < k → a[i]! < t
def AtLeast (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, k ≤ i → i < a.size → t ≤ a[i]!

-- The check for the pass  lo := m + 1.  What is known:
--   hlt : lo < hi                        the loop goes on
--   m   : Nat := (lo + hi) / 2
--   hm  : a[m]! < t                      the test of the conditional
--   h   : k = hi - lo ∧ lo ≤ hi ∧ hi ≤ a.size
--           ∧ Below a t lo ∧ AtLeast a t hi          the invariant
-- What is to prove:
--   hi - (m + 1) < k                     the measure gets smaller
--   m + 1 ≤ hi ∧ Below a t (m + 1)       the invariant, again

-- One comparison decides every item up to m.  Only here is a sorted.
theorem below_step {a : Array Nat} {t m : Nat} (hs : Sorted a)
    (hm : a[m]! < t) (hlt : m < a.size) : Below a t (m + 1) := by
  intro i hi
  have := hs i m (by omega) hlt
  omega

end Slide25

-- Slide 26 — Binary search, proved

namespace Slide26
open Std.Do
set_option mvcgen.warning false
def lowerBound (a : Array Nat) (t : Nat) : Id Nat := do
  let mut lo := 0
  let mut hi := a.size
  while lo < hi do
    let m := (lo + hi) / 2
    if a[m]! < t then lo := m + 1 else hi := m
  return lo
def Sorted (a : Array Nat) : Prop :=
  ∀ i j, i ≤ j → j < a.size → a[i]! ≤ a[j]!
def Below (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, i < k → a[i]! < t
def AtLeast (a : Array Nat) (t k : Nat) : Prop :=
  ∀ i, k ≤ i → i < a.size → t ≤ a[i]!
theorem below_step {a : Array Nat} {t m : Nat} (hs : Sorted a)
    (hm : a[m]! < t) (hlt : m < a.size) : Below a t (m + 1) := by
  intro i hi
  have := hs i m (by omega) hlt
  omega
theorem atLeast_step {a : Array Nat} {t m : Nat} (hs : Sorted a)
    (hm : ¬ a[m]! < t) : AtLeast a t m := by
  intro i h1 h2
  have := hs m i h1 h2
  omega

theorem lowerBound_spec (a : Array Nat) (t : Nat) (hs : Sorted a) :
    ⦃⌜True⌝⦄ lowerBound a t
    ⦃⇓ r => ⌜r ≤ a.size ∧ Below a t r ∧ AtLeast a t r⌝⦄ := by
  mvcgen [lowerBound] invariants
  · fun (lo, hi) => ⟨hi - lo⟩                      -- the measure
  · ⇓ c => match c with
      | .inl (lo, hi) =>                           -- before a pass
          ⌜lo ≤ hi ∧ hi ≤ a.size ∧ Below a t lo ∧ AtLeast a t hi⌝
      | .inr (lo, _) => ⌜lo ≤ a.size ∧ Below a t lo ∧ AtLeast a t lo⌝
  case vc1 s _ lo hi hlt m hm lo' h =>           -- the pass lo := m + 1
    simp at h ⊢
    exact ⟨by omega, by omega, h.2.2.1,
           below_step hs hm (by omega), h.2.2.2.2⟩
  all_goals simp at *            -- the pass hi := m, the exit, the entry
  all_goals grind [atLeast_step, Below, AtLeast]

end Slide26

-- Slide 28 — The equation, in Lean

namespace Slide28
open Std.Do
set_option mvcgen.warning false
def gcdL (a b : Nat) : Id Nat := do
  let mut x := a
  let mut y := b
  while y ≠ 0 do
    let t := x % y
    x := y
    y := t
  return x
theorem gcd_step (x y : Nat) : Nat.gcd y (x % y) = Nat.gcd x y := by
  rw [Nat.gcd_comm, ← Nat.gcd_rec, Nat.gcd_comm]
theorem gcdL_spec (a b : Nat) :
    ⦃⌜True⌝⦄ gcdL a b ⦃⇓ r => ⌜r = Nat.gcd a b⌝⦄ := by
  mvcgen [gcdL] invariants
  · fun (_, y) => ⟨y⟩
  · ⇓ c => match c with
      | .inl (x, y) => ⌜Nat.gcd x y = Nat.gcd a b⌝
      | .inr (x, _) => ⌜x = Nat.gcd a b⌝
  case vc1 s m x y hy t h =>
    simp at h ⊢
    exact ⟨by rw [h.1]; exact Nat.mod_lt x (by omega),
           by rw [gcd_step]; exact h.2⟩
  case vc2 s m x y hy h =>
    simp at h hy
    rw [← h.2, show s.snd = 0 from hy, Nat.gcd_zero_right]

-- The triple, used at the start True.
theorem gcdL_eq (a b : Nat) : gcdL a b = Nat.gcd a b :=
  gcdL_spec a b trivial

-- Now every fact about Nat.gcd is a fact about the program.
example (a b : Nat) : gcdL a b = gcdL b a := by
  simp [gcdL_eq, Nat.gcd_comm]

example (a : Nat) : gcdL a a = a := by
  simp [gcdL_eq]

end Slide28

-- Slide 30 — A program with a state, and its triple

namespace Slide30
open Std.Do
set_option mvcgen.warning false

-- A counter: return the current number, then add one.
def next : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  return n

-- The start and the goal are about the state s; r is the result.
-- @[spec]: keep this triple for every later call of next.
@[spec] theorem next_spec (k : Nat) :
    ⦃fun s => ⌜s = k⌝⦄ next ⦃⇓ r s => ⌜r = k ∧ s = k + 1⌝⦄ := by
  mvcgen [next]
  grind

end Slide30

-- Slide 31 — Two calls

namespace Slide31
open Std.Do
set_option mvcgen.warning false
def next : StateM Nat Nat := do
  let n ← get
  set (n + 1)
  return n
@[spec] theorem next_spec (k : Nat) :
    ⦃fun s => ⌜s = k⌝⦄ next ⦃⇓ r s => ⌜r = k ∧ s = k + 1⌝⦄ := by
  mvcgen [next]
  grind

def two : StateM Nat (Nat × Nat) := do
  let a ← next
  let b ← next
  return (a, b)

theorem two_spec : ⦃⌜True⌝⦄ two ⦃⇓ r => ⌜r.1 ≠ r.2⌝⦄ := by
  mvcgen [two]         -- two is opened, next is not
  -- What is known comes from the triple of next, used twice
  -- (s0, s1, s2: the state before, between and after the calls):
  --   h1 : a = s0 ∧ s1 = s0 + 1           the first call
  --   h2 : b = s1 ∧ s2 = s1 + 1           the second call
  --   ⊢ a ≠ b
  grind

end Slide31

-- Slide 34 — May fail, must not fail

namespace Slide34
open Std.Do
set_option mvcgen.warning false
abbrev FailM (σ : Type) := ExceptT String (StateM σ)

def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)

-- ⇓? : the program may fail.  The goal is about the runs that do not.
theorem pay_may (n k : Nat) :
    ⦃fun b => ⌜b = k⌝⦄ pay n ⦃⇓? _ b => ⌜b + n = k⌝⦄ := by
  mvcgen [pay]
  grind

-- ⇓ : the program must not fail.  The start has to say why.
@[spec] theorem pay_spec (n k : Nat) :
    ⦃fun b => ⌜b = k ∧ n ≤ k⌝⦄ pay n ⦃⇓ _ b => ⌜b = k - n⌝⦄ := by
  mvcgen [pay] with grind

end Slide34

-- Slide 35 — A loop, a call and a failure

namespace Slide35
open Std.Do
set_option mvcgen.warning false
abbrev FailM (σ : Type) := ExceptT String (StateM σ)
def pay (n : Nat) : FailM Nat Unit := do
  let b ← get
  if b < n then throw "not enough money" else set (b - n)
@[spec] theorem pay_spec (n k : Nat) :
    ⦃fun b => ⌜b = k ∧ n ≤ k⌝⦄ pay n ⦃⇓ _ b => ⌜b = k - n⌝⦄ := by
  mvcgen [pay] with grind

def rent (k : Nat) : FailM Nat Unit := do
  for _ in List.range k do
    pay 10

-- The invariant: enough money for the payments that are left.
theorem rent_safe (k : Nat) :
    ⦃fun b => ⌜10 * k ≤ b⌝⦄ rent k ⦃⇓ _ => ⌜True⌝⦄ := by
  mvcgen [rent] invariants
  · ⇓⟨pos, _⟩ b => ⌜10 * pos.suffix.length ≤ b⌝
  with grind

end Slide35

-- Slide 37 — Early return, in Lean

namespace Slide37
open Std.Do
set_option mvcgen.warning false

def contains (xs : List Nat) (t : Nat) : Id Bool := do
  for x in xs do
    if x = t then return true
  return false

theorem contains_spec (xs : List Nat) (t : Nat) :
    ⦃⌜True⌝⦄ contains xs t ⦃⇓ r => ⌜r = true ↔ t ∈ xs⌝⦄ := by
  mvcgen [contains] invariants
  · Invariant.withEarlyReturnNewDo
      (onContinue := fun pos _ => ⌜t ∉ pos.prefix⌝)
      (onReturn   := fun r _ => ⌜r = true ∧ t ∈ xs⌝)
  with grind

end Slide37

-- Slide 39 — Nothing new is trusted

namespace Slide39
open Std.Do
def sumL (xs : List Nat) : Id Nat := do
  let mut s := 0
  for x in xs do
    s := s + x
  return s
set_option mvcgen.warning false in
theorem sumL_spec (xs : List Nat) :
    ⦃⌜True⌝⦄ sumL xs ⦃⇓ r => ⌜r = xs.sum⌝⦄ := by
  mvcgen [sumL] invariants
  · ⇓⟨pos, s⟩ => ⌜s = pos.prefix.sum⌝
  with grind
def twice (x : Int) : Id Int := do
  let mut y := x
  y := y + 1
  y := y * 2
  return y

#print axioms sumL_spec
-- 'sumL_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
-- Three axioms of Lean itself.  None was added for the tool.

-- The tool is new, and says so on every use:
/-- warning: The `mvcgen` tactic is experimental and still under development. Avoid using it in production projects. -/
#guard_msgs in
example (x : Int) : ⦃⌜x = 3⌝⦄ twice x ⦃⇓ r => ⌜r = 8⌝⦄ := by
  mvcgen [twice]
  grind

set_option mvcgen.warning false          -- turns the warning off

end Slide39

-- Slide 46 — A machine, in Lean

namespace Slide46
inductive Reg where
  | x0 | x1 | x8 | x9
deriving DecidableEq
def setReg (f : Reg → Nat) (r : Reg) (v : Nat) : Reg → Nat :=
  fun r' => if r' = r then v else f r'
def setMem (m : Nat → Option Nat) (p v : Nat) : Nat → Option Nat :=
  fun a => if a = p then some v else m a

-- Memory: an address holds a number, or is not mapped.
abbrev Mem := Nat → Option Nat

structure State where
  reg : Reg → Nat               -- the registers x0, x1, x8, x9
  mem : Mem

inductive Instr where
  | ldr (rd rn : Reg)           -- rd := the number at the address in rn
  | str (rs rn : Reg)           -- the number at the address in rn := rs
-- One instruction.  none is a fault: the address is not mapped.
def step : Instr → State → Option State
  | .ldr rd rn, s => (s.mem (s.reg rn)).map fun v =>
      { s with reg := setReg s.reg rd v }
  | .str rs rn, s => (s.mem (s.reg rn)).map fun _ =>
      { s with mem := setMem s.mem (s.reg rn) (s.reg rs) }

end Slide46

-- Slide 47 — A compiled function

namespace Slide47
open Clai.Machine

-- fn mem_swap(a: &mut u64, b: &mut u64), as the Rust compiler writes it.
-- The caller puts the address p of the first cell in x0, and q in x1.
def swap : List Instr :=
  [ .ldr .x8 .x1,      -- x8 := *q
    .ldr .x9 .x0,      -- x9 := *p
    .str .x8 .x0,      -- *p := x8
    .str .x9 .x1 ]     -- *q := x9

-- exec runs the instructions in order.
-- The triple: from every state in P the code runs to its end
-- with no fault, and ends in Q.
def RunsTo (code : List Instr) (P Q : State → Prop) : Prop :=
  ∀ s, P s → ∃ s', exec code s = some s' ∧ Q s'

-- In a memory with nothing mapped the first instruction faults.
#eval (exec swap ⟨fun _ => 0, fun _ => none⟩).isSome      -- false

end Slide47

-- Slide 48 — The star, in Lean

namespace Slide48
abbrev Mem := Nat → Option Nat

-- An assertion is a set of memories.
def Assn := Mem → Prop

-- Written p ↦ v : the memory is the one cell p, and it holds v.
def pointsTo (p v : Nat) : Assn :=
  fun m => m = fun a => if a = p then some v else none

-- Two memories with no address in common, and the two put together.
def Disjoint (m1 m2 : Mem) : Prop := ∀ a, m1 a = none ∨ m2 a = none
def join (m1 m2 : Mem) : Mem := fun a => (m1 a).or (m2 a)

-- Written P ∗ Q : the memory splits into two such parts,
-- one in P and one in Q.
def sep (P Q : Assn) : Assn :=
  fun m => ∃ m1 m2, Disjoint m1 m2 ∧ m = join m1 m2 ∧ P m1 ∧ Q m2

end Slide48

-- Slide 49 — Four facts about owning a cell

namespace Slide49
open Clai.Machine

variable (p a b : Nat) (F : Assn) (m : Mem)

-- Reading a cell that the assertion owns cannot fault.
example (h : (p ↦ a ∗ F) m) : m p = some a := load_of h

-- Writing it changes that cell.  The rest F is the same.
example (h : (p ↦ a ∗ F) m) : (p ↦ b ∗ F) (setMem m p b) :=
  store_of b h

-- Two cells in one assertion are two different addresses.
example : ¬ (p ↦ a ∗ p ↦ b ∗ F) m := no_alias

-- The order of the parts does not matter.
example (q : Nat) (h : (p ↦ a ∗ q ↦ b ∗ F) m) :
    (q ↦ b ∗ p ↦ a ∗ F) m := sep_swap h

end Slide49

-- Slide 51 — The contract, proved

namespace Slide51
open Clai.Machine

theorem swap_ok (p q a b : Nat) (F : Assn) :
    RunsTo swap
      (fun s => s.reg .x0 = p ∧ s.reg .x1 = q
                  ∧ (p ↦ a ∗ q ↦ b ∗ F) s.mem)
      (fun s => (p ↦ b ∗ q ↦ a ∗ F) s.mem) := by
  intro s ⟨h0, h1, hm⟩
  have m1 := store_of b hm                 -- p ↦ b ∗ q ↦ b ∗ F
  have m2 := store_of a (sep_swap m1)      -- q ↦ a ∗ p ↦ b ∗ F
  have run : exec swap s = some            -- the four instructions, run
      { reg := setReg (setReg s.reg .x8 b) .x9 a,
        mem := setMem (setMem s.mem p b) q a } := by
    simp [swap, exec, step, setReg, h0, h1, load_of hm,
      load_of (sep_swap hm), load_of (sep_swap m1)]
  exact ⟨_, run, sep_swap m2⟩
example (p q r a b c : Nat) := swap_ok p q a b (r ↦ c)  -- F := r ↦ c

end Slide51

-- ============================================================
--  Part 3.  Class exercise 13.1 — the ticket machine
-- ============================================================

namespace Exercise
open Std.Do Clai.VC
set_option mvcgen.warning false

-- A ticket machine keeps a counter.  `next` (in the library above) gives
-- out the current number and adds one to the counter; its triple
-- `next_spec` is marked @[spec].  `tickets n` takes n tickets.
def tickets (n : Nat) : StateM Nat (List Nat) := do
  let mut out := []
  for _ in List.range n do
    let t ← next
    out := t :: out
  return out

#eval (tickets 4).run 10      -- ([13, 12, 11, 10], 14)

-- No two tickets are the same, whatever the counter was at the start.
-- Replace `True` by an invariant, and `sorry` by a proof of the checks
-- that are left.  In the invariant `out` is the list of tickets so far
-- and `s` is the counter.  Do not open `next`.
theorem tickets_spec (n : Nat) :
    ⦃⌜True⌝⦄ tickets n ⦃⇓ r => ⌜r.Nodup⌝⦄ := by
  mvcgen [tickets] invariants
  · ⇓⟨pos, out⟩ s => ⌜True⌝
  all_goals sorry

end Exercise
