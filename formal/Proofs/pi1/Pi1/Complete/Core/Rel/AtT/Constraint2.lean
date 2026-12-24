-- New here: the constraint relation holds at `t` from its parts' exactness (completeness, the identities at `t`).
module

public import Pi1.Complete.Core.Rel.AtT.Constraint.Steps

/-!
# The constraint relation holds at `t`

The fold's value is the tables' and the lines' lifts times their reads (`Constraint.Steps`). Each table's read is its
part of `Q_W`'s numerator at `t`; when that part is exact, `N_i(t) = Q_i(t) w_(r_i)(t)`, and the public lines'
`N_p(t) = Q_p(t) w_1(t)`, the lifts make every one `Q_i(t) w_(r_W)(t)` (`lift_mul`), so the fold's value is
`(Σ_i Q_i(t) + Q_p(t)) w_(r_W)(t) = Q_W(t) w_(r_W)(t)`: **`constraint_holds_exact`**, at every `t`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.Core.AtT

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code Pi1.Complete.Core.Values
open Polynomial QuotientSecurity
open Base.Novel (nov)

/-- **The tables' reads**, each with its table's height: `(r_i, tableNum_i)` at the running powers of `γ`. -/
def tableReads (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) :
    List (KeccakVm.Table × TablePart E) → E → List (ℕ × E)
  | [], _ => []
  | x :: l, p => (shape.heights.getD x.1.opcode 0, tableNum st shape gamma t w x p) ::
      tableReads st shape gamma t w l (tableNext gamma x.1 p)

theorem incs_tables (st : Stacks) (shape : Shape) (gamma t : E) (w : List E) :
    ∀ (l : List (KeccakVm.Table × TablePart E)) (p : E),
      incs (fun x p ↦ vanishingRatioE w (shape.heights.getD x.1.opcode 0) shape.constraintVars *
          tableNum st shape gamma t w x p) (fun x p ↦ tableNext gamma x.1 p) l p =
        ((tableReads st shape gamma t w l p).map fun rv ↦ vanishingRatioE w rv.1 shape.constraintVars * rv.2).sum
  | [], _ => rfl
  | x :: l, p => by
    simp only [incs, tableReads, List.map_cons, List.sum_cons]
    rw [incs_tables st shape gamma t w l]

/-- **Exact parts, lifted**: when each read is `Q_i(t) w_(r_i)(t)`, `r_i ≤ m < n`, the lifted reads sum to
`(Σ_i Q_i(t)) w_m(t)`. -/
theorem lifted_sum (t : E) {n m : ℕ} (hm : m < n) :
    ∀ (reads : List (ℕ × E)) (qs : List E),
      List.Forall₂ (fun rv q ↦ rv.2 = q * QuotientSecurity.sq^[rv.1] t) reads qs → (∀ rv ∈ reads, rv.1 ≤ m) →
      ((reads.map fun rv ↦ vanishingRatioE (digitsE t n) rv.1 m * rv.2).sum = qs.sum * QuotientSecurity.sq^[m] t)
  | [], [], _, _ => by simp
  | rv :: reads, q :: qs, .cons h hrest, hle => by
    simp only [List.map_cons, List.sum_cons]
    rw [lifted_sum t hm reads qs hrest (fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)), h,
      show vanishingRatioE (digitsE t n) rv.1 m * (q * QuotientSecurity.sq^[rv.1] t) =
        q * (vanishingRatioE (digitsE t n) rv.1 m * QuotientSecurity.sq^[rv.1] t) by ring,
      lift_mul t (hle rv (List.mem_cons_self ..)) hm]
    ring

/-- The public lines as the verifier folds them. -/
def publicLines (publicWords : List E) : List ((E × E) × ℕ) :=
  [(publicWords[0]!, publicWords[2]!), (publicWords[1]!, publicWords[3]!), ((0 : E), (0 : E))].zipIdx

/-- **The constraint relation holds at `t`** (at the digits of `t`, `r_W < n`) when every table's read is its exact
part `Q_i(t) w_(r_i)(t)` (`r_i ≤ r_W`), the public lines' read is `Q_p(t) w_1(t)`, `1 ≤ r_W`, and the value sent is
`Σ_i Q_i(t) + Q_p(t)`. -/
theorem constraint_holds_exact (st : Stacks) (shape : Shape) (parts : List (TablePart E)) (publicWords : List E)
    (gamma t : E) {n : ℕ} (hn : shape.constraintVars < n) (h1 : 1 ≤ shape.constraintVars) (qs : List E) (qp : E)
    (hparts : List.Forall₂ (fun rv q ↦ rv.2 = q * QuotientSecurity.sq^[rv.1] t)
      (tableReads st shape gamma t (digitsE t n) (tables.zip parts) 1) qs)
    (hle : ∀ rv ∈ tableReads st shape gamma t (digitsE t n) (tables.zip parts) 1, rv.1 ≤ shape.constraintVars)
    (hpublic : incs (lineNum st shape.logMemory (digitsE t n) t) (lineNext gamma) (publicLines publicWords)
      (pows (fun x p ↦ tableNext gamma x.1 p) (tables.zip parts) 1) = qp * QuotientSecurity.sq^[1] t)
    (constraintValue : E) (hvalue : constraintValue = qs.sum + qp) :
    RelationHolds st (constraintRelationE shape parts publicWords gamma t (digitsE t n) constraintValue) := by
  apply constraint_holds_of
  obtain ⟨hT, hP⟩ := tablesStep_value st shape gamma t (digitsE t n) (tables.zip parts) ((0 : E), #[], (1 : E))
  rw [linesStep_value, hT, hP, incs_tables]
  have h0 : accValue st ((0 : E), (#[] : Array (Term E)), (1 : E)) = 0 := by simp [accValue]
  rw [h0, zero_add, lifted_sum t hn _ qs hparts hle]
  change _ + _ * incs (lineNum st shape.logMemory (digitsE t n) t) (lineNext gamma) (publicLines publicWords) _ = _
  rw [hpublic, show vanishingRatioE (digitsE t n) 1 shape.constraintVars * (qp * QuotientSecurity.sq^[1] t) =
      qp * (vanishingRatioE (digitsE t n) 1 shape.constraintVars * QuotientSecurity.sq^[1] t) by ring,
    lift_mul t h1 hn, getElem!_digitsE t hn, hvalue]
  ring

/-! ## From the parts' exact numerators -/

theorem nov_sum (s k : ℕ) : ∀ (fs : List (ℕ → E)),
    nov s k (fun a ↦ (fs.map fun f ↦ f a).sum) = (fs.map fun f ↦ nov s k f).sum
  | [] => by simp [nov]
  | f :: fs => by
    simp only [List.map_cons, List.sum_cons]
    rw [Base.Novel.nov_add, nov_sum s k fs]

theorem eval_sum_map {α : Type} (t : E) (f : α → E[X]) :
    ∀ (l : List α), ((l.map f).sum).eval t = (l.map fun a ↦ (f a).eval t).sum
  | [] => by simp
  | a :: l => by simp only [List.map_cons, List.sum_cons, Polynomial.eval_add, eval_sum_map t f l]

/-- `Forall₂` with `f` in the relation gives `Forall₂` on the mapped list. -/
theorem forall₂_map_right {α β γ : Type} (R : α → γ → Prop) (f : β → γ) :
    ∀ (l : List α) (m : List β), List.Forall₂ (fun a b ↦ R a (f b)) l m → List.Forall₂ R l (m.map f)
  | [], [], _ => .nil
  | _ :: _, _ :: _, .cons h hs => .cons h (forall₂_map_right R f _ _ hs)

/-- **The constraint relation holds at `t`** from its parts' exact numerators (the form `Rel.Quot` proves them in):
each table's read is the value at `t` of a numerator `N_i = nov q_i · w_(r_i)` (`r_i ≤ r_W`), the public lines' read
is that of `N_p = nov q_p · w_1`, and the value sent is `Q_W(t)`, `Q_W`'s coefficients the parts' sums
(`sumParts`). -/
theorem constraint_holds_polys (st : Stacks) (shape : Shape) (parts : List (TablePart E)) (publicWords : List E)
    (gamma t : E) (N : ℕ) {n : ℕ} (hn : shape.constraintVars < n) (h1 : 1 ≤ shape.constraintVars)
    (nums : List (E[X] × (ℕ → E)))
    (hparts : List.Forall₂ (fun rv nq ↦ rv.2 = nq.1.eval t ∧ nq.1 = nov 0 N nq.2 * digitPoly rv.1)
      (tableReads st shape gamma t (digitsE t n) (tables.zip parts) 1) nums)
    (hle : ∀ rv ∈ tableReads st shape gamma t (digitsE t n) (tables.zip parts) 1, rv.1 ≤ shape.constraintVars)
    (pub : E[X]) (qp : ℕ → E)
    (hpublic : incs (lineNum st shape.logMemory (digitsE t n) t) (lineNext gamma) (publicLines publicWords)
      (pows (fun x p ↦ tableNext gamma x.1 p) (tables.zip parts) 1) = pub.eval t)
    (hpub : pub = nov 0 N qp * digitPoly 1)
    (constraintValue : E)
    (hvalue : constraintValue = (nov 0 N fun a ↦ (nums.map fun nq ↦ nq.2 a).sum + qp a).eval t) :
    RelationHolds st (constraintRelationE shape parts publicWords gamma t (digitsE t n) constraintValue) := by
  refine constraint_holds_exact st shape parts publicWords gamma t hn h1
    (nums.map fun nq ↦ (nov 0 N nq.2).eval t) ((nov 0 N qp).eval t) ?_ hle ?_ constraintValue ?_
  · refine forall₂_map_right _ (fun (nq : E[X] × (ℕ → E)) ↦ (nov 0 N nq.2).eval t) _ _ ?_
    refine hparts.imp fun rv nq h ↦ ?_
    rw [h.1, h.2, Polynomial.eval_mul, digitPoly_eval]
  · rw [hpublic, hpub, Polynomial.eval_mul, digitPoly_eval]
  · rw [hvalue, Base.Novel.nov_add, Polynomial.eval_add]
    congr 1
    have h := nov_sum 0 N (nums.map fun nq ↦ nq.2)
    simp only [List.map_map, Function.comp_def] at h
    rw [h, eval_sum_map]

end Pi1.Complete.Core.AtT

end

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds_exact

/-- info: 'Pi1.Complete.Core.AtT.constraint_holds_polys' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.AtT.constraint_holds_polys
