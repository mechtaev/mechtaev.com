/-! # Effects and monads — the Lean on the slides

Needs Lean 4 (v4.34.0-rc1 or later) and nothing else: no Mathlib, no
other library.

How to run
* Online: paste into https://live.lean-lang.org.
* Or locally: open this file in VS Code with the "Lean 4" extension, or
  run `lean monads.lean`.  Results of `#eval`/`#check` appear in the
  Infoview.

`-- Slide N` names the page of the deck the code appears on.  Blocks marked
"support" are definitions the slide uses but does not show.  Each slide
sits in its own `namespace`, so a name one slide introduces does not clash
with the next.  The `main` definitions are programs for the real `IO`:
they are compiled here, not run.
-/

set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

-- support: the world model, State, and the tree numbering with its proof
-- (Clai.Effects)
/-! # Effects as pure functions

L9's shared development. Everything here is an ordinary `def`: no lecture
in this course ever leaves the type theory, so every theorem proved in L1–L8
still applies to the code below.

Three effects, each turned into a pure function of a different shape:

| effect               | the pure function                     | Lean's name |
|----------------------|---------------------------------------|-------------|
| interaction          | `World → α × World`                   | `IO`        |
| one mutable variable | `σ → α × σ`                           | `StateM σ`  |
| failure              | `Option α`                            | `Option`    |

The first is modelled here with a *concrete* world, so the deck's listings
can be run rather than merely read: `World` is a pair of streams, and
`#eval` shows what a program printed.
-/

namespace Clai.Effects

/-! ## The world model

`RealWorld` cannot be constructed by user code. This one can — which is the
only reason a slide may `#eval` it. -/

/-- Input still to be read, and output printed so far (most recent first). -/
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

/-- Read one number. An exhausted stream reads as `0`. -/
def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

/-- Print one number. -/
def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

/-- What a run printed, in the order it was printed. -/
def World.printed (w : World) : List Int := w.output.reverse

/-- A world with the given input and nothing printed yet. -/
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

namespace W

variable {A B : Type}

/-- Run an action on the current world, then hand its result to the rest. -/
def bind (action : World → A × World) (rest : A → World → B × World) :
    World → B × World :=
  fun w =>
    let (a, w') := action w
    rest a w'

/-- No effect: hand back the value, leave the world untouched. -/
def pure (a : A) : World → A × World := fun w => (a, w)

@[inherit_doc] infixl:55 " >>=' " => bind

/-- Example 2 of the deck: read until `0`, printing the running sum. -/
partial def go (total : Int) : World → Unit × World :=
  bind input fun n =>
    if n == 0 then pure ()
    else bind (print (total + n)) fun _ => go (total + n)

end W

/-! ## The state monad, built from scratch

`State σ α` is the world-passing type with `World` generalised to a σ the
programmer chooses. -/

/-- A computation using one mutable variable of type `σ`. -/
def State (σ : Type) (α : Type) : Type := σ → α × σ

namespace State

variable {σ α β γ : Type}

def bind (action : State σ α) (rest : α → State σ β) : State σ β :=
  fun s =>
    let (a, s') := action s
    rest a s'

def pure (a : α) : State σ α := fun s => (a, s)

/-- Read the variable. -/
def get : State σ σ := fun s => (s, s)

/-- Overwrite the variable. -/
def set (s' : σ) : State σ Unit := fun _ => ((), s')

def modify (f : σ → σ) : State σ Unit := fun s => ((), f s)

def run (x : State σ α) (s : σ) : α × σ := x s

instance : Monad (State σ) where
  pure := State.pure
  bind := State.bind

/-! ### The three laws

They hold *definitionally* for this monad — every one of the three is closed
by `rfl` once `funext` has turned the equation between functions into an
equation between their values. That `funext` is needed at all is L6's point:
`State σ α` is a function type, and two functions are equal only
propositionally. -/

theorem left_id (a : α) (f : α → State σ β) :
    bind (pure a) f = f a := rfl

theorem right_id (x : State σ α) :
    bind x pure = x := funext fun _ => rfl

theorem assoc (x : State σ α) (f : α → State σ β) (g : β → State σ γ) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) :=
  funext fun _ => rfl

instance : LawfulMonad (State σ) where
  map_const := rfl
  id_map _ := funext fun _ => rfl
  seqLeft_eq _ _ := funext fun _ => rfl
  seqRight_eq _ _ := funext fun _ => rfl
  pure_seq _ _ := funext fun _ => rfl
  bind_pure_comp _ _ := funext fun _ => rfl
  bind_map _ _ := funext fun _ => rfl
  pure_bind _ _ := rfl
  bind_assoc _ _ _ := funext fun _ => rfl

end State

/-! ## A task for the state monad: numbering a tree -/

inductive BinTree (α : Type) where
  | leaf
  | branch (left : BinTree α) (x : α) (right : BinTree α)
  deriving Repr

open BinTree in
/-- The deck's running example. -/
def aTree : BinTree String :=
  branch (branch (branch leaf "a" (branch leaf "b" leaf)) "c" leaf)
         "d" (branch leaf "e" leaf)

namespace BinTree

variable {α : Type}

/-- Inorder numbering, with the counter threaded by hand. -/
def numberByHand (t : BinTree α) : BinTree (Nat × α) :=
  let rec helper (n : Nat) : BinTree α → BinTree (Nat × α) × Nat
    | .leaf => (.leaf, n)
    | .branch left x right =>
      let (left', k)  := helper n left
      let (right', i) := helper (k + 1) right
      (.branch left' (k, x) right', i)
  (helper 0 t).fst

/-- The same function, with the counter in a `State Nat`. -/
def numberHelper : BinTree α → State Nat (BinTree (Nat × α))
  | .leaf => State.pure .leaf
  | .branch left x right =>
    State.bind (numberHelper left) fun left' =>
    State.bind State.get fun k =>
    State.bind (State.set (k + 1)) fun _ =>
    State.bind (numberHelper right) fun right' =>
    State.pure (.branch left' (k, x) right')

def number (t : BinTree α) : BinTree (Nat × α) :=
  ((numberHelper t).run 0).fst

/-- The two agree — the monad changed the *plumbing*, not the function. -/
theorem number_eq (t : BinTree α) : number t = numberByHand t := by
  suffices h : ∀ (n : Nat), (numberHelper t).run n = numberByHand.helper n t by
    simp [number, numberByHand, h 0]
  induction t with
  | leaf => intro n; rfl
  | branch l x r ihl ihr =>
    intro n
    simp only [State.run] at ihl ihr ⊢
    simp only [numberHelper, State.bind, State.pure, State.get, State.set,
               numberByHand.helper, ihl, ihr]

end BinTree

/-! ## Failure, without exceptions -/

/-- The deck's third repeating shape, spelled out. -/
def firstThirdByHand {α : Type} (xs : List α) : Option (α × α) :=
  match xs[0]? with
  | none => none
  | some first =>
    match xs[2]? with
    | none => none
    | some third => some (first, third)

def firstThird {α : Type} (xs : List α) : Option (α × α) := do
  let first ← xs[0]?
  let third ← xs[2]?
  Pure.pure (first, third)

theorem firstThird_eq {α : Type} (xs : List α) :
    firstThird xs = firstThirdByHand xs := by
  simp [firstThird, firstThirdByHand]
  cases xs[0]? <;> cases xs[2]? <;> rfl

end Clai.Effects

/-! ## Slide 9 — The world in Lean -/

namespace Slide09
-- The world, as data: numbers still to read, numbers printed.
structure World where
  input  : List Int
  output : List Int

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)   -- nothing left: read 0
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)
end Slide09

/-! ## Slide 11 — The repeating shape -/

namespace Slide11
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

-- Read two numbers, print their sum: the world passed by hand.
def sumTwo (w : World) : Unit × World :=
  let (a, w) := input w
  let (b, w) := input w
  let (_, w) := print (a + b) w
  ((), w)

#eval (sumTwo (World.ofInput [3, 5])).2.printed   -- [8]
end Slide11

/-! ## Slide 12 — `bind` and `pure` -/

namespace Slide12
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

def Act (α : Type) : Type :=
  World → α × World

def bind (action : Act α)
    (rest : α → Act β) : Act β :=
  fun w =>
    let (a, w') := action w
    rest a w'

def pure (a : α) : Act α :=
  fun w => (a, w)
end Slide12

/-! ## Slide 14 — The running sum, by hand and with `>>=` -/

namespace Slide14a
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

partial def go (total : Int)
    (w : World) : Unit × World :=
  let (n, w) := input w
  if n == 0 then ((), w)
  else
    let (_, w) :=
      print (total+n) w
    go (total+n) w
end Slide14a

/-! ## Slide 14 — The running sum, by hand and with `>>=` -/

namespace Slide14b
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

def Act (α : Type) : Type := World → α × World

namespace Act
def bind (action : Act α) (rest : α → Act β) : Act β :=
  fun w =>
    let (a, w') := action w
    rest a w'
def pure (a : α) : Act α := fun w => (a, w)
end Act

instance : Monad Act where
  pure := Act.pure
  bind := Act.bind

partial def go (total : Int)
    : Act Unit :=
  input >>= fun n =>
  if n == 0 then pure ()
  else
    print (total+n) >>= fun _ =>
    go (total+n)
end Slide14b

/-! ## Slide 15 — The whole run on inputs `3, 5, 0` -/

namespace Slide15
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

def Act (α : Type) : Type := World → α × World

namespace Act
def bind (action : Act α) (rest : α → Act β) : Act β :=
  fun w =>
    let (a, w') := action w
    rest a w'
def pure (a : α) : Act α := fun w => (a, w)
end Act

instance : Monad Act where
  pure := Act.pure
  bind := Act.bind

partial def go (total : Int) : Act Unit :=
  input >>= fun n =>
  if n == 0 then pure ()
  else
    print (total+n) >>= fun _ =>
    go (total+n)

#eval (go 0 (World.ofInput [3, 5, 0])).2.printed   -- [3, 8]
end Slide15

/-! ## Slide 17 — The same loop with `do`, and Lean's `IO` -/

namespace Slide17a
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

def Act (α : Type) : Type := World → α × World

namespace Act
def bind (action : Act α) (rest : α → Act β) : Act β :=
  fun w =>
    let (a, w') := action w
    rest a w'
def pure (a : α) : Act α := fun w => (a, w)
end Act

instance : Monad Act where
  pure := Act.pure
  bind := Act.bind

partial def go (total : Int)
    : Act Unit := do
  let n ← input
  if n == 0 then pure ()
  else
    print (total+n)
    go (total+n)
end Slide17a

/-! ## Slide 17 — The same loop with `do`, and Lean's `IO` -/

namespace Slide17b
def main : IO Unit := do
  let stdin ← IO.getStdin
  IO.print "your name? "
  let name ← stdin.getLine
  IO.println s!"Hi, {name.trimAscii}!"
end Slide17b

/-! ## Slide 19 — A new task: a binary tree -/

namespace Slide19
inductive BinTree (α : Type) where
  | leaf
  | branch (left : BinTree α) (x : α)
           (right : BinTree α)

open BinTree in
def aTree : BinTree String := branch
  (branch (branch leaf "a"
     (branch leaf "b" leaf))
   "c" leaf)
  "d" (branch leaf "e" leaf)
end Slide19

/-! ## Slide 21 — Passing the counter by hand -/

namespace Slide21
-- support
inductive BinTree (α : Type) where
  | leaf
  | branch (left : BinTree α) (x : α) (right : BinTree α)
  deriving Repr

open BinTree in
def aTree : BinTree String :=
  branch (branch (branch leaf "a" (branch leaf "b" leaf)) "c" leaf)
         "d" (branch leaf "e" leaf)

-- The counter goes in as an argument and comes back out.
def helper (n : Nat) :
    BinTree α → BinTree (Nat × α) × Nat
  | .leaf => (.leaf, n)
  | .branch left x right =>
    let (left', k)  := helper n left
    let (right', i) := helper (k + 1) right
    (.branch left' (k, x) right', i)

def number (t : BinTree α) : BinTree (Nat × α) :=
  (helper 0 t).1
end Slide21

/-! ## Slide 22 — `State`: a function of the counter -/

namespace Slide22
def State (σ α : Type) : Type := σ → α × σ

def bind (action : State σ α)
    (rest : α → State σ β) : State σ β :=
  fun s =>
    let (a, s') := action s
    rest a s'

def pure (a : α) : State σ α :=
  fun s => (a, s)
end Slide22

/-! ## Slide 23 — Two new steps: `get` and `set` -/

namespace Slide23a
-- support
def State (σ : Type) (α : Type) : Type := σ → α × σ

def get : State σ σ :=
  fun s => (s, s)
end Slide23a

/-! ## Slide 23 — Two new steps: `get` and `set` -/

namespace Slide23b
-- support
def State (σ : Type) (α : Type) : Type := σ → α × σ

def set (s' : σ) : State σ Unit :=
  fun _ => ((), s')
end Slide23b

/-! ## Slide 24 — Numbering with `do` -/

namespace Slide24
-- support
inductive BinTree (α : Type) where
  | leaf
  | branch (left : BinTree α) (x : α) (right : BinTree α)
  deriving Repr

open BinTree in
def aTree : BinTree String :=
  branch (branch (branch leaf "a" (branch leaf "b" leaf)) "c" leaf)
         "d" (branch leaf "e" leaf)

def State (σ : Type) (α : Type) : Type := σ → α × σ

namespace State
def bind (action : State σ α) (rest : α → State σ β) : State σ β :=
  fun s =>
    let (a, s') := action s
    rest a s'
def pure (a : α) : State σ α := fun s => (a, s)
def get : State σ σ := fun s => (s, s)
def set (s' : σ) : State σ Unit := fun _ => ((), s')
def run (x : State σ α) (s : σ) : α × σ := x s
end State

instance : Monad (State σ) where
  pure := State.pure
  bind := State.bind

def helper : BinTree α → State Nat (BinTree (Nat × α))
  | .leaf => pure .leaf
  | .branch left x right => do
    let left' ← helper left
    let k ← State.get
    State.set (k + 1)
    let right' ← helper right
    pure (.branch left' (k, x) right')
end Slide24

/-! ## Slide 26 — The same function, proved -/

namespace Slide26
-- The two versions compute the same function: a theorem.
#check @Clai.Effects.BinTree.number_eq
-- ∀ {α : Type} (t : BinTree α), t.number = t.numberByHand

#eval Clai.Effects.BinTree.number Clai.Effects.aTree
-- numbers a, b, c, d, e as 0, 1, 2, 3, 4
end Slide26

/-! ## Slide 28 — `StateM` in Lean -/

namespace Slide28
-- In Lean's library, StateM σ α is exactly our State σ α.
example : StateM Nat Nat = (Nat → Nat × Nat) := rfl

-- get, set, modify and run come with it.
def tick : StateM Nat Nat := do
  let k ← get
  set (k + 1)
  pure k

#eval tick.run 41   -- (41, 42)
end Slide28

/-! ## Slide 29 — Steps that can fail -/

namespace Slide29
-- xs[i]? cannot crash: it returns an Option.
#eval [3, 5, 8][0]?  -- some 3
#eval [3, 5, 8][7]?  -- none

-- The first and the third entry, if both exist.
def firstThird (xs : List α) : Option (α × α) :=
  match xs[0]? with
  | none => none
  | some first =>
    match xs[2]? with
    | none => none
    | some third => some (first, third)
end Slide29

/-! ## Slide 30 — `bind` for `Option` -/

namespace Slide30a
def bind
    (action : Option α)
    (rest : α → Option β)
    : Option β :=
  match action with
  | none   => none
  | some a => rest a

def pure (a : α) : Option α :=
  some a
end Slide30a

/-! ## Slide 30 — `bind` for `Option` -/

namespace Slide30b
def firstThird (xs : List α)
    : Option (α × α) := do
  let first ← xs[0]?
  let third ← xs[2]?
  pure (first, third)

#eval firstThird [3, 5, 8]
-- some (3, 8)
#eval firstThird [3, 5]
-- none
end Slide30b

/-! ## Slide 32 — The whole run on two lists -/

namespace Slide32
def firstThirdFifth (xs : List α) : Option (α × α × α) := do
  let first ← xs[0]?
  let third ← xs[2]?
  let fifth ← xs[4]?
  pure (first, third, fifth)

#eval firstThirdFifth [3, 5, 8, 13, 21]   -- some (3, 8, 21)
#eval firstThirdFifth [3, 5]              -- none
end Slide32

/-! ## Slide 33 — Failure with a reason -/

namespace Slide33
def half (n : Nat) : Except String Nat :=
  if n % 2 == 0 then .ok (n / 2) else .error s!"{n} is odd"

def quarter (n : Nat) : Except String Nat := do
  let h ← half n
  half h

#eval quarter 12   -- Except.ok 3
#eval quarter 6    -- Except.error "3 is odd"
end Slide33

/-! ## Slide 36 — Joining the interface -/

namespace Slide36
-- support
structure World where
  input  : List Int
  output : List Int
  deriving Repr, Inhabited

def input : World → Int × World
  | ⟨[],      out⟩ => (0, ⟨[], out⟩)
  | ⟨n :: ns, out⟩ => (n, ⟨ns, out⟩)

def print (n : Int) : World → Unit × World
  | ⟨ins, out⟩ => ((), ⟨ins, n :: out⟩)

def World.printed (w : World) : List Int := w.output.reverse
def World.ofInput (ns : List Int) : World := ⟨ns, []⟩

def Act (α : Type) : Type := World → α × World
namespace Act
def bind (action : Act α) (rest : α → Act β) : Act β :=
  fun w => let (a, w') := action w; rest a w'
def pure (a : α) : Act α := fun w => (a, w)
end Act

def State (σ : Type) (α : Type) : Type := σ → α × σ
namespace State
def bind (action : State σ α) (rest : α → State σ β) : State σ β :=
  fun s => let (a, s') := action s; rest a s'
def pure (a : α) : State σ α := fun s => (a, s)
end State

-- To join the interface, give pure and bind.
instance : Monad Act where
  pure := Act.pure
  bind := Act.bind

instance : Monad (State σ) where
  pure := State.pure
  bind := State.bind

-- Option, Except and IO are instances already.
end Slide36

/-! ## Slide 38 — The laws in Lean -/

namespace Slide38
-- support
variable {m : Type → Type} {α β γ : Type}

-- The laws are a separate class, LawfulMonad.
example [Monad m] [LawfulMonad m] (a : α) (f : α → m β) :
    (pure a >>= f) = f a := pure_bind a f

example [Monad m] [LawfulMonad m] (x : m α) :
    (x >>= pure) = x := bind_pure x

example [Monad m] [LawfulMonad m]
    (x : m α) (f : α → m β) (g : β → m γ) :
    (x >>= f >>= g) = (x >>= fun a => f a >>= g) :=
  bind_assoc x f g
end Slide38

/-! ## Slide 39 — Proving them for our `State` -/

namespace Slide39
-- support
def State (σ : Type) (α : Type) : Type := σ → α × σ
def bind (action : State σ α) (rest : α → State σ β) : State σ β :=
  fun s => let (a, s') := action s; rest a s'
def pure (a : α) : State σ α := fun s => (a, s)
variable {σ α β γ : Type}

-- For our State, all three hold by unfolding the definitions.
theorem left_id (a : α) (f : α → State σ β) :
    bind (pure a) f = f a := rfl

theorem right_id (x : State σ α) :
    bind x pure = x := funext fun _ => rfl

theorem assoc (x : State σ α)
    (f : α → State σ β) (g : β → State σ γ) :
    bind (bind x f) g = bind x (fun a => bind (f a) g) :=
  funext fun _ => rfl
end Slide39

/-! ## Slide 40 — `let mut` and `for` -/

namespace Slide40
def sumList (xs : List Nat) : Nat := Id.run do
  let mut total := 0
  for x in xs do
    total := total + x
  return total

#eval sumList [1, 2, 3]   -- 6
end Slide40

/-! ## Slide 41 — Early `return` -/

namespace Slide41
def firstEven (xs : List Nat) : Option Nat := Id.run do
  for x in xs do
    if x % 2 == 0 then return some x
  return none

#eval firstEven [1, 3, 4, 5]   -- some 4
end Slide41

/-! ## Slide 42 — Two effects in one loop -/

namespace Slide42
-- support
def readInt : IO Int := do
  let line ← (← IO.getStdin).getLine
  return line.trimAscii.toString.toInt!

partial def go (total : Int)
    : IO Unit := do
  let n ← readInt
  if n == 0 then pure ()
  else
    IO.println (total + n)
    go (total + n)
end Slide42

/-! ## Slide 44 — `StateT`: a state on top of another monad -/

namespace Slide44
def StateT (σ : Type) (m : Type → Type) (α : Type) : Type :=
  σ → m (α × σ)
end Slide44

/-! ## Slide 45 — `bind`, one layer up -/

namespace Slide45a
-- support
def State (σ : Type) (α : Type) : Type := σ → α × σ

def bind
    (action : State σ α)
    (rest : α → State σ β)
    : State σ β :=
  fun s =>
    let (a, s') := action s
    rest a s'

def pure (a : α) : State σ α :=
  fun s => (a, s)
end Slide45a

/-! ## Slide 45 — `bind`, one layer up -/

namespace Slide45b
-- support
def StateT (σ : Type) (m : Type → Type) (α : Type) : Type := σ → m (α × σ)
variable {σ α β : Type} {m : Type → Type}

def bind [Monad m]
    (action : StateT σ m α)
    (rest : α → StateT σ m β)
    : StateT σ m β :=
  fun s =>
    action s >>= fun (a, s') =>
    rest a s'

def pure [Monad m] (a : α)
    : StateT σ m α :=
  fun s => Pure.pure (a, s)
end Slide45b

/-! ## Slide 47 — The loop, with the total in the monad -/

namespace Slide47a
-- support
def readInt : IO Int := do
  let line ← (← IO.getStdin).getLine
  return line.trimAscii.toString.toInt!

partial def go (total : Int)
    : IO Unit := do
  let n ← readInt
  if n == 0 then pure ()
  else
    IO.println (total + n)
    go (total + n)
end Slide47a

/-! ## Slide 47 — The loop, with the total in the monad -/

namespace Slide47b
-- support
def readInt : IO Int := do
  let line ← (← IO.getStdin).getLine
  return line.trimAscii.toString.toInt!

partial def go
    : StateT Int IO Unit := do
  let n ← readInt
  if n == 0 then pure ()
  else
    modify (· + n)
    let total ← get
    IO.println total
    go
end Slide47b

/-! ## Slide 47 — The loop, with the total in the monad -/

namespace Slide47c
-- support
def readInt : IO Int := do
  let line ← (← IO.getStdin).getLine
  return line.trimAscii.toString.toInt!

partial def go : StateT Int IO Unit := do
  let n ← readInt
  if n == 0 then pure ()
  else
    modify (· + n)
    let total ← get
    IO.println total
    go

def main : IO Unit := do
  let ((), total) ← go.run 0
  IO.println s!"final: {total}"
end Slide47c

/-! ## Slide 48 — State and failure together -/

namespace Slide48
-- support
variable {M : Type → Type} [Monad M] [MonadStateOf Nat M] [Alternative M]

-- Number labels with a counter; fail on an empty label.
def visit (s : String) : M String := do
  if s.isEmpty then failure
  let k ← get
  set (k + 1)
  pure s!"{k}:{s}"

def walk : M (List String) := do
  let a ← visit "a"
  let b ← visit "b"
  let c ← visit ""     -- fails here
  pure [a, b, c]
end Slide48

/-! ## Slide 49 — The order of the layers matters -/

namespace Slide49
-- support
variable {M : Type → Type} [Monad M] [MonadStateOf Nat M] [Alternative M]

def visit (s : String) : M String := do
  if s.isEmpty then failure
  let k ← get
  set (k + 1)
  pure s!"{k}:{s}"

def walk : M (List String) := do
  let a ← visit "a"
  let b ← visit "b"
  let c ← visit ""
  pure [a, b, c]

-- StateT over Option: a failure loses the counter.
#eval (walk : StateT Nat Option (List String)).run 0
-- none

-- OptionT over StateM: the counter survives the failure.
#eval (walk : OptionT (StateM Nat) (List String)).run.run 0
-- (none, 2)
end Slide49

/-! ## Slide 50 — Towers of layers -/

namespace Slide50
def prog : StateT Nat (ExceptT String IO) Unit := do
  modify (· + 1)
  let k ← get
  if k > 3 then throw "too big"   -- the ExceptT layer
  IO.println k                    -- the IO layer

-- Each .run peels one layer off:
#check (prog.run 0).run   -- IO (Except String (Unit × Nat))
end Slide50

/-! ## Slide 51 — Insertion sort, counting comparisons -/

namespace Slide51
-- Insertion sort that counts its comparisons.
def insertM (x : Nat) : List Nat → StateM Nat (List Nat)
  | []      => pure [x]
  | y :: ys => do
    modify (· + 1)                 -- one comparison
    if x ≤ y then pure (x :: y :: ys)
    else return y :: (← insertM x ys)

def isortM : List Nat → StateM Nat (List Nat)
  | []      => pure []
  | x :: xs => do
    let ys ← isortM xs
    insertM x ys

#eval (isortM [5, 2, 9, 1, 5, 6]).run 0   -- ([1, 2, 5, 5, 6, 9], 10)
end Slide51
