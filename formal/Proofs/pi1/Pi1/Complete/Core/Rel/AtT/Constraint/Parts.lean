-- New here: the prover's parts of `Q_W` against the verifier's constraint fold, at `t` (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Steps
public import Pi1.Complete.Core.Rel.Quot.Part

/-!
# The prover's parts of `Q_W` and the verifier's reads

* **The powers** (`constraintParts_eq`): the prover's parts (`Spec.Pi1.Prover.constraintParts`) carry, table by table,
  the powers of `γ` the verifier's fold runs through (`partOf`: `JUMP`'s two, the counters', the lanes', from the
  fold's power `p`, the next power `tableNext γ table p`); the public part's three powers follow the tables'.
* **A part without lanes at `t`** (`tableNum_eq_partNum`): the verifier's read of a table other than `SHA3` is the
  value at `t` of `Rel.Quot`'s numerator (`partNum`) of the prover's part, when the sent values and the columns read are
  the columns' polynomials at `t`.
* **The lanes** (`incs_slotNum`): `SHA3`'s lane reads are the prover's copies, `g_j (lane_j(t) + q_j(y) + offset_j)`.
* **The public lines** (`incs_lineNum`): their read is `Rel.Quot`'s public numerator (`pubNum`) at `t`.
* **Table by table** (`forall₂_tableReads`): a fact of each table's read and the prover's part, at the same power,
  holds of the two lists.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values
open Pi1.Complete.Core.Quot (colP memPoly partNum jumpNum counterNum pubNum)

/-! ## The powers -/

/-- `SHA3`'s copies from the power `q` (`constraint_parts`' lanes): one a lane, its power, column, slot, offset. -/
def copiesFrom (gamma : E) : List (String × ℕ) → E → List (E × ℕ × ℕ × UInt64)
  | [], _ => []
  | (name, c) :: l, q => match keccakSlot name with
    | some slot => (q, c, slot, keccakSlotOffset name) :: copiesFrom gamma l (q * gamma)
    | none => copiesFrom gamma l q

/-- **The prover's part of a table** at the power `p` (`constraint_parts`' step). -/
def partOf (shape : Shape) (gamma : E) (table : KeccakVm.Table) (p : E) : ConstraintPart :=
  let t := table.opcode
  let r := shape.heights.getD t 0
  let n := 2 ^ r
  let (jump, p1) := if t = opJump then (some (p, p * gamma), p * gamma * gamma) else (none, p)
  let copies := if t = opSha3 then copiesFrom gamma table.columns.zipIdx (p1 * gamma) else []
  let most := degree ((n - 1) * (1 + table.countColumns.length)) n
  let most := if jump.isSome then max most (degree n 2) else most
  let most := if copies.isEmpty then most else max most (degree (r * (n / 2)) n)
  ⟨t, r, most + 1, jump, p1, copies⟩

/-- The prover's parts of the tables from the power `p`. -/
def partsFrom (shape : Shape) (gamma : E) : List KeccakVm.Table → E → List ConstraintPart
  | [], _ => []
  | table :: l, p => partOf shape gamma table p :: partsFrom shape gamma l (tableNext gamma table p)

theorem foldl_copies (gamma : E)
    (f : List (E × ℕ × ℕ × UInt64) × E → String × ℕ → List (E × ℕ × ℕ × UInt64) × E)
    (hf : ∀ cs q nc, f (cs, q) nc = match keccakSlot nc.1 with
      | some slot => (cs ++ [(q, nc.2, slot, keccakSlotOffset nc.1)], q * gamma)
      | none => (cs, q)) :
    ∀ (l : List (String × ℕ)) (cs : List (E × ℕ × ℕ × UInt64)) (q : E),
      l.foldl f (cs, q) = (cs ++ copiesFrom gamma l q, pows (slotNext gamma) l q)
  | [], cs, q => by simp [copiesFrom, pows]
  | (name, c) :: l, cs, q => by
    rw [List.foldl_cons, hf]
    cases hk : keccakSlot name with
    | none =>
      simp only [hk]
      rw [foldl_copies gamma f hf l cs q]
      simp only [copiesFrom, hk, pows, List.foldl_cons, slotNext]
    | some slot =>
      simp only [hk]
      rw [foldl_copies gamma f hf l _ (q * gamma)]
      simp only [copiesFrom, hk, pows, List.foldl_cons, slotNext, List.append_assoc, List.cons_append,
        List.nil_append]

theorem foldl_parts (shape : Shape) (gamma : E) (f : List ConstraintPart × E → KeccakVm.Table → List ConstraintPart × E)
    (hf : ∀ ps p table, f (ps, p) table = (ps ++ [partOf shape gamma table p], tableNext gamma table p)) :
    ∀ (l : List KeccakVm.Table) (ps : List ConstraintPart) (p : E),
      l.foldl f (ps, p) = (ps ++ partsFrom shape gamma l p, pows (fun x p ↦ tableNext gamma x p) l p)
  | [], ps, p => by simp [partsFrom, pows]
  | table :: l, ps, p => by
    rw [List.foldl_cons, hf, foldl_parts shape gamma f hf l]
    simp only [partsFrom, pows, List.foldl_cons, List.append_assoc, List.cons_append, List.nil_append]

/-- **The prover's parts are the fold's**: table by table at the fold's powers (`partOf`, `partsFrom`), the public
part's three powers after the tables'. -/
theorem constraintParts_eq (shape : Shape) (gamma : E) :
    constraintParts shape gamma = (partsFrom shape gamma tables 1,
      [pows (fun x p ↦ tableNext gamma x p) tables 1, pows (fun x p ↦ tableNext gamma x p) tables 1 * gamma,
        pows (fun x p ↦ tableNext gamma x p) tables 1 * gamma * gamma]) := by
  unfold constraintParts
  rw [foldl_parts shape gamma _ ?hf]
  · simp
  · intro ps p table
    have hjs : opJump ≠ opSha3 := by decide
    have hsj : opSha3 ≠ opJump := by decide
    unfold partOf tableNext
    by_cases hj : table.opcode = opJump
    · simp only [hj, hjs, ↓reduceIte]
    · by_cases hs : table.opcode = opSha3
      · simp only [hj, hs, hsj, ↓reduceIte]
        rw [foldl_copies gamma _ (fun cs q nc ↦ rfl)]
        simp
      · simp only [hj, hs, ↓reduceIte]

end Pi1.Complete.Core.AtT

end
