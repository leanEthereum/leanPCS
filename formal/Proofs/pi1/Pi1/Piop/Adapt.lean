-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Piop
public import Pi1.Sound.Chain.Defs

@[expose] public section

/-!
# A round-by-round PIOP read on the chain's words and statements

The PIOP's states (`Pi1.Piop.uniPiopK4`) read a candidate as a stack (`UniSound.Stk`, `ℕ → K`) and a statement as the
public input with the row counts; the chain (`Pi1.Sound.Chain`) opens a commitment as its words
(`Pi1.Sound.Chain.Words`) and names the public input alone, the row counts being round `0`'s first values.

* **`stk w`**: the words as a stack, zero past their end;
* **`RbrPiop.cast`**: a PIOP on equal rounds;
* **`RbrPiop.onWords R cnt`**: `R` on the chain's words, its statement the public input and the counts
  `cnt` reads off round `0`'s values (`countsOf`: the first six, `c0`'s lane); the same states, the same errors.
-/

namespace Pi1.Piop

open LeanVM.Parameters UniSound

/-- **The words as a stack**: word `i`, zero past the end. -/
def stk (w : Pi1.Sound.Chain.Words) : Stk := fun i ↦ if h : i < 2 ^ w.1 then w.2[i] else 0

/-- **The row counts round `0`'s values carry**: the first six, each in limb `0`. -/
def countsOf (vals : List E) : List ℕ := (vals.take 6).map fun x ↦ x.c0.lane.toNat

/-- A round's message on stacks. -/
def mapMsg (m : Option Pi1.Sound.Chain.Words × List E) : Option Stk × List E := (m.1.map stk, m.2)

/-- An opened transcript on stacks. -/
def mapOp (p : Op Pi1.Sound.Chain.Words) : Op Stk := p.map fun x ↦ (mapMsg x.1, x.2)

theorem mapOp_append (p q : Op Pi1.Sound.Chain.Words) : mapOp (p ++ q) = mapOp p ++ mapOp q := List.map_append

theorem length_mapOp (p : Op Pi1.Sound.Chain.Words) : (mapOp p).length = p.length := List.length_map _

/-- **Round `0`'s values** of a transcript `p` before the message `m`: `m`'s when `p` is empty. -/
def vals0 {M : Type} (p : Op M) (m : Option M × List E) : List E :=
  match p with
  | [] => m.2
  | x :: _ => x.1.2

theorem vals0_append {M : Type} (p : Op M) (m : Option M × List E) (c : List E) (m' : Option M × List E) :
    vals0 (p ++ [(m, c)]) m' = vals0 p m := by
  cases p <;> rfl

namespace RbrPiop

variable {St M : Type}

/-- **A PIOP on equal rounds.** -/
def cast {r₁ r₂ : List Compose.RoundSpec} (h : r₁ = r₂) (R : RbrPiop r₁ St M) : RbrPiop r₂ St M where
  pre := R.pre
  post := R.post
  pre_post := R.pre_post
  err := R.err
  sound j s p m hj hp := by
    subst h
    exact R.sound j s p m hj hp

/-- **On the chain's words and statements**: the statement `(publicInput, cnt (round 0's values))`. -/
def onWords {rounds : List Compose.RoundSpec} {S : Type} (R : RbrPiop rounds (S × List ℕ) Stk)
    (cnt : List E → List ℕ) : RbrPiop rounds S Pi1.Sound.Chain.Words where
  pre s p m := R.pre (s, cnt (vals0 p m)) (mapOp p) (mapMsg m)
  post s p m c := R.post (s, cnt (vals0 p m)) (mapOp p) (mapMsg m) c
  pre_post s p m c m' h := by
    rw [vals0_append, mapOp_append] at h
    exact R.pre_post _ _ _ _ _ h
  err := R.err
  sound j s p m hj hp := R.sound j (s, cnt (vals0 p m)) (mapOp p) (mapMsg m) hj (by rw [length_mapOp, hp])

theorem onWords_pre {rounds : List Compose.RoundSpec} {S : Type} (R : RbrPiop rounds (S × List ℕ) Stk)
    (cnt : List E → List ℕ) (s : S) (p : Op Pi1.Sound.Chain.Words) (m : Option Pi1.Sound.Chain.Words × List E) :
    (onWords R cnt).pre s p m = R.pre (s, cnt (vals0 p m)) (mapOp p) (mapMsg m) := rfl

theorem onWords_post {rounds : List Compose.RoundSpec} {S : Type} (R : RbrPiop rounds (S × List ℕ) Stk)
    (cnt : List E → List ℕ) (s : S) (p : Op Pi1.Sound.Chain.Words) (m : Option Pi1.Sound.Chain.Words × List E)
    (c : List E) : (onWords R cnt).post s p m c = R.post (s, cnt (vals0 p m)) (mapOp p) (mapMsg m) c := rfl

theorem onWords_err {rounds : List Compose.RoundSpec} {S : Type} (R : RbrPiop rounds (S × List ℕ) Stk)
    (cnt : List E → List ℕ) : (onWords R cnt).err = R.err := rfl

end RbrPiop

end Pi1.Piop

end
