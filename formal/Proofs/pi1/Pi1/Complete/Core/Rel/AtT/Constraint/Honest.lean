-- New here: the constraint relation among the honest relations at `t`, and its truth (completeness).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Parts
public import Pi1.Complete.Core.Rel.Statement

/-!
# The honest constraint relation

Among the honest relations at `t` (`honestRelations`) is the constraint relation on the tables' parts the verifier
makes from the values at `t` (`mainRelsE`) and the constraint quotient's value it reads (`honestConstraint`,
`honestConstraint_mem`). **`constraint_holds`**: it holds on the honest stacks when each table's read is, at its power,
its prover's part's numerator at `t`, the parts' numerators and the public part's are exact, and the value read is
`Q_W(t)` (the shape valid: the digits, the heights below `r_W`, `1 ≤ r_W`, six parts are this module's).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Polynomial QuotientSecurity

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values
open Membership.Completeness.Novel (nov)

/-- The verifier's main relations at `t` on the honest values (`relationsWith`'s `m`). -/
def honestMain (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E) (beta gamma t : E) :
    MainRels :=
  mainRelsE trace.shape (publicWords trace.publicInput) alphas (UniStatement.eqKernel alphas).toList beta gamma t
    (digitsAt trace.shape t) (valuesAt trace (c1Of trace) (setupOf trace program) c2 alphas beta t)

/-- **The honest constraint relation**: on the verifier's parts and the constraint quotient's value it reads. -/
def honestConstraint (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta gamma t : E) : Relation E :=
  let m := honestMain trace program c2 alphas beta gamma t
  constraintRelationE trace.shape m.parts (publicWords trace.publicInput) gamma t (digitsAt trace.shape t)
    m.constraintValue

theorem mem_foldl_heapBlockStepE (h : ℕ) (active w : List E) (m : MainRels) (x : Relation E) :
    ∀ (l : List (Block × ℕ)) (acc : Array (Relation E) × Array (ℕ × List ℕ)), x ∈ acc.1 →
      x ∈ (l.foldl (heapBlockStepE h active w m) acc).1
  | [], _, hx => hx
  | bi :: l, acc, hx => by
    rw [List.foldl_cons]
    refine mem_foldl_heapBlockStepE h active w m x l _ ?_
    obtain ⟨relations, leafChunks⟩ := acc
    obtain ⟨block, index⟩ := bi
    unfold heapBlockStepE
    simp only
    split <;> simp only <;> exact Array.mem_push_of_mem _ hx

theorem mem_heapRelationsE (shape : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) (x : Relation E) (hx : x ∈ relations) :
    x ∈ (heapRelationsE shape active weights beta w m relations).1 := by
  unfold heapRelationsE
  simp only
  refine Array.mem_push_of_mem _ (mem_foldl_heapBlockStepE _ _ _ _ x _ _ ?_)
  exact Array.mem_push_of_mem _ (Array.mem_push_of_mem _ (Array.mem_push_of_mem _ hx))

theorem mainRelsE_constraint_mem (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E)
    (w vals : List E) :
    constraintRelationE shape (mainRelsE shape publicWords alphas weights beta gamma t w vals).parts publicWords gamma t
        w (mainRelsE shape publicWords alphas weights beta gamma t w vals).constraintValue ∈
      (mainRelsE shape publicWords alphas weights beta gamma t w vals).relations := by
  unfold mainRelsE
  simp only []
  generalize foldReads (mainTableStepE shape.heights weights beta w) tableReadsE tables (#[], #[]) vals = fr
  obtain ⟨parts, relations⟩ := fr
  exact Array.mem_push_self

/-- **The constraint relation is one of the honest relations at `t`.** -/
theorem honestConstraint_mem (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E)
    (beta gamma t : E) :
    honestConstraint trace program c2 alphas beta gamma t ∈ honestRelations trace program c2 alphas beta gamma t := by
  unfold honestRelations relationsWith
  rw [Array.mem_toList_iff]
  exact mem_heapRelationsE _ _ _ _ _ _ _ _ (mainRelsE_constraint_mem _ _ _ _ _ _ _ _ _)

/-! ## The shape's facts -/

theorem foldl_max_ge (l : List ℕ) : ∀ (a : ℕ), a ≤ l.foldl max a := by
  induction l with
  | nil => intro a; exact le_refl a
  | cons x l ih => intro a; exact (le_max_left a x).trans (ih (max a x))

theorem le_foldl_max : ∀ (l : List ℕ) (a : ℕ), ∀ x ∈ l, x ≤ l.foldl max a
  | [], _, _, hx => by simp at hx
  | y :: l, a, x, hx => by
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · exact (le_max_right a x).trans (foldl_max_ge l _)
    · exact le_foldl_max l _ x hx

/-- A table's height is at most `r_W`. -/
theorem height_le_constraintVars (shape : Shape) (op : ℕ) : shape.heights.getD op 0 ≤ shape.constraintVars := by
  unfold Shape.constraintVars
  rcases h : shape.heights[op]? with _ | x
  · simp [List.getD_eq_getElem?_getD, h]
  · rw [List.getD_eq_getElem?_getD, h, Option.getD_some]
    exact le_foldl_max _ _ x (List.mem_of_getElem? h)

/-- `1 ≤ r_W` at a valid shape. -/
theorem one_le_constraintVars (shape : Shape) (hv : shape.validate = true) : 1 ≤ shape.constraintVars := by
  unfold Shape.validate at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact hv.1.1.2.trans (foldl_max_ge _ _)

theorem constraintVars_lt_tDigits (shape : Shape) : shape.constraintVars < tDigits shape := by
  unfold tDigits; omega

theorem size_foldReads_main (heights : List ℕ) (weights : List E) (beta : E) (w : List E) :
    ∀ (l : List KeccakVm.Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E),
      (foldReads (mainTableStepE heights weights beta w) tableReadsE l acc vs).1.size = acc.1.size + l.length
  | [], _, _ => rfl
  | table :: l, acc, vs => by
    simp only [foldReads]
    rw [size_foldReads_main heights weights beta w l]
    simp only [mainTableStepE, Array.size_push, List.length_cons]
    omega

/-- The verifier's main relations hold one part a table. -/
theorem length_parts (shape : Shape) (publicWords alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    (mainRelsE shape publicWords alphas weights beta gamma t w vals).parts.length = tables.length := by
  unfold mainRelsE
  simp only [Array.length_toList]
  rw [size_foldReads_main]
  simp

/-! ## The honest constraint relation holds -/

/-- **The honest constraint relation holds** on the stacks `st` (the honest ones in use) at a valid shape, when each
table's read (on the verifier's parts) is, at its power, its prover's part's numerator (`numOf`) at `t`, every part's
numerator is exact at every power (`Rel.Quot`'s form), the public lines' read is the public part's exact numerator at
`t`, and the constraint quotient's value read is `Q_W(t)`, `Q_W`'s coefficients the parts' sums. -/
theorem constraint_holds (st : Stacks) (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data)
    (alphas : List E) (beta gamma t : E) (N : ℕ) (hv : trace.shape.validate = true)
    (numOf : ConstraintPart → E[X]) (quoOf : ConstraintPart → ℕ → E)
    (hread : ∀ table vpart p, (table, vpart) ∈ tables.zip (honestMain trace program c2 alphas beta gamma t).parts →
      tableNum st trace.shape gamma t (digitsAt trace.shape t) (table, vpart) p =
        (numOf (partOf trace.shape gamma table p)).eval t)
    (hexact : ∀ table ∈ tables, ∀ p, numOf (partOf trace.shape gamma table p) =
      nov 0 N (quoOf (partOf trace.shape gamma table p)) * digitPoly (trace.shape.heights.getD table.opcode 0))
    (pub : E[X]) (qp : ℕ → E)
    (hpublic : incs (lineNum st trace.shape.logMemory (digitsAt trace.shape t) t) (lineNext gamma)
      (publicLines (publicWords trace.publicInput)) ((constraintParts trace.shape gamma).2.headD 0) = pub.eval t)
    (hpub : pub = nov 0 N qp * digitPoly 1)
    (hvalue : (honestMain trace program c2 alphas beta gamma t).constraintValue =
      (nov 0 N fun a ↦ ((constraintParts trace.shape gamma).1.map fun part ↦ quoOf part a).sum + qp a).eval t) :
    RelationHolds st (honestConstraint trace program c2 alphas beta gamma t) := by
  have hlen : tables.length ≤ (honestMain trace program c2 alphas beta gamma t).parts.length := by
    unfold honestMain; rw [length_parts]
  have h := constraint_holds_parts st trace.shape (honestMain trace program c2 alphas beta gamma t).parts
    (publicWords trace.publicInput) gamma t N (n := tDigits trace.shape) (constraintVars_lt_tDigits trace.shape)
    (one_le_constraintVars trace.shape hv) hlen (fun table _ ↦ height_le_constraintVars _ _) numOf quoOf hread hexact
    pub qp hpublic hpub _ hvalue
  exact h

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.honestConstraint_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.honestConstraint_mem

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds
