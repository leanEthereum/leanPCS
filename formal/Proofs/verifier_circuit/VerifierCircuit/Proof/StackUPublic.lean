module

public import VerifierCircuit.Proof.WalkOodUForward
public import VerifierCircuit.Proof.WalkForwardMiddle

/-! # The public memory claims of a range

The circuit binds the public input with `publicColumns` at the layout `l` of the largest class, so its claim point is
the challenge followed by zeros up to the memory log of `l`. At a layout whose memory placement has `k` fewer
variables the stock claims are the same with `k` fewer zero coordinates (`publicInputPhase_pad`). Thus the circuit
claims read as the stock claims of the class (`publicColumnsU_stock`, `publicColumnsU_forward`). The present
`publicColumns_stage` is the allocation.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout memory0)

/-- The public input phase at a memory placement of `k` more variables gives the claims with `k` more zero coordinates.
The smaller placement has at least one variable, since at zero variables the stock point still has the challenge as
its one coordinate. -/
theorem publicInputPhase_pad (l l' : Layout) (k : Nat) (digest : Spec.Keccak.Digest256)
    (size : (l'.placement memory0).variableCount = (l.placement memory0).variableCount + k)
    (one : 1 ≤ (l.placement memory0).variableCount) :
    Spec.Verifier.publicInputPhase l' digest = (do
      let cs ← Spec.Verifier.publicInputPhase l digest
      pure (cs.map fun c => { c with point := c.point ++ List.replicate k 0 })) := by
  have point (r : E) : r :: List.replicate ((l'.placement memory0).variableCount - 1) 0 =
      (r :: List.replicate ((l.placement memory0).variableCount - 1) 0) ++ List.replicate k 0 := by
    rw [size, List.cons_append, List.replicate_append_replicate]
    congr 2
    omega
  unfold Spec.Verifier.publicInputPhase
  simp only [point]
  rfl

theorem KeepsUnits.publicColumns (l : Layout) (input : Digest) (before : List ColumnClaim) :
    KeepsUnits (VerifierCircuit.Proof.publicColumns l input before) := by
  unfold VerifierCircuit.Proof.publicColumns
  refine KeepsUnits.sample.bind fun r => ?_
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  exact (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ => (KeepsUnits.lift _).bind fun _ =>
    KeepsUnits.pure _

/-- `ClaimReads` at the stock values of a circuit claim. -/
private def ColumnPads (c d : Spec.Verifier.ColumnClaim) : Prop :=
  c.column = d.column ∧ (d.point.length ≤ c.point.length ∧
    c.point = d.point ++ List.replicate (c.point.length - d.point.length) 0) ∧ c.value = d.value

private theorem claimReads_pads {w : Word → UInt64} {cs : List ColumnClaim} {ds : List Spec.Verifier.ColumnClaim} :
    List.Forall₂ (ClaimReads w) cs ds ↔ List.Forall₂ ColumnPads (cs.map (columnValue w)) ds := by
  rw [List.forall₂_map_left_iff]
  simp only [ColumnPads, columnValue, List.length_map]
  rfl

/-- Claims that read as the claims `before` followed by the stock claims `cs` with `k` more zeros read as `stock`
followed by `cs`. -/
private theorem padded_reads {w : Word → UInt64} {claims before : List ColumnClaim}
    {stock cs : List Spec.Verifier.ColumnClaim} {k : Nat}
    (values : claims.map (columnValue w) =
      before.map (columnValue w) ++ cs.map fun c => { c with point := c.point ++ List.replicate k 0 })
    (rel : List.Forall₂ (ClaimReads w) before stock) : List.Forall₂ (ClaimReads w) claims (stock ++ cs) := by
  rw [claimReads_pads, values]
  refine List.rel_append (claimReads_pads.mp rel) (List.forall₂_map_left_iff.mpr (List.forall₂_same.mpr ?_))
  intro c _
  simp [ColumnPads]

/-- **The extract direction of the public memory claims.** The claims of `publicColumns` at the layout `l` read as the
stock claims of the class `lc`, whose memory placement has `k` fewer variables. -/
theorem publicColumnsU_stock (w : Word → UInt64) (base : BaseWords w) (l lc : Layout) (k : Nat)
    (size : (l.placement memory0).variableCount = (lc.placement memory0).variableCount + k)
    (one : 1 ≤ (lc.placement memory0).variableCount) (input : Digest) (before : List ColumnClaim)
    (stock : List Spec.Verifier.ColumnClaim) (rel : List.Forall₂ (ClaimReads w) before stock) :
    WalkRelU w (publicColumns l input before)
      (do let cs ← Spec.Verifier.publicInputPhase lc (input.map w); pure (stock ++ cs))
      (List.Forall₂ (ClaimReads w)) := by
  let pad := fun (c : Spec.Verifier.ColumnClaim) => { c with point := c.point ++ List.replicate k 0 }
  have present := (publicColumns_stock w base l input before).toU (KeepsUnits.publicColumns l input before)
  rw [publicInputPhase_pad lc l k _ size one, program_bind_assoc] at present
  have inj : Function.Injective fun (cs : List Spec.Verifier.ColumnClaim) =>
      before.map (columnValue w) ++ cs.map pad := by
    intro cs cs' h
    refine List.map_injective_iff.mpr (fun c c' e => ?_) (List.append_cancel_left h)
    obtain ⟨column, point, value⟩ := c
    obtain ⟨column', point', value'⟩ := c'
    simp only [pad, Spec.Verifier.ColumnClaim.mk.injEq, List.append_cancel_right_eq] at e ⊢
    exact e
  intro t
  refine (present t).imp fun (claims, u) front => ?_
  obtain ⟨cs, values, front⟩ := FrontRunU.unmap inj front
  exact ⟨stock ++ cs, front.bind (k := fun cs => Pure.pure (stock ++ cs)) (FrontRunU.pure w u _),
    padded_reads values.symm rel⟩

/-- **The replay of the public memory claims.** The claims of `publicColumns` at the layout `l` replay the stock
claims of the class `lc`, whose memory placement has `k` fewer variables. -/
theorem publicColumnsU_forward {s : Builder} (t : Transcript) (l lc : Layout) (k : Nat)
    (size : (l.placement memory0).variableCount = (lc.placement memory0).variableCount + k)
    (one : 1 ≤ (lc.placement memory0).variableCount) (input : Digest) (before : List ColumnClaim)
    (digest : Spec.Keccak.Digest256) (stock : List Spec.Verifier.ColumnClaim) (hi : Bounded input s)
    (hc : ColumnsBound before s) (named : ∀ w, Agrees w s → input.map w = digest)
    (rel : ∀ w, Agrees w s → List.Forall₂ (ClaimReads w) before stock) :
    ForwardU s t (publicColumns l input before)
      (do let cs ← Spec.Verifier.publicInputPhase lc digest; pure (stock ++ cs)) ColumnsBound
      (fun w claims ds => List.Forall₂ (ClaimReads w) claims ds) := by
  let pad := fun (c : Spec.Verifier.ColumnClaim) => { c with point := c.point ++ List.replicate k 0 }
  have columns : NamedValue s (fun w => List.map (columnValue w)) before (before.map (columnValue (hints s))) :=
    fun w hw => List.map_congr_left fun c hc' => by
      simp only [columnValue, List.map_congr_left fun x hx => eval_agrees ((hc c hc').1 x hx) hw,
        eval_agrees (hc c hc').2 hw]
  have present := ((publicColumns_forward t l input before digest _ hi hc named columns).toU
    (KeepsUnits.publicColumns l input before))
  rw [publicInputPhase_pad lc l k _ size one, program_bind_assoc] at present
  have mapped := (present.unmap_bind (g := fun cs => before.map (columnValue (hints s)) ++ cs.map pad)).map
    (fun cs => stock ++ cs)
  constructor
  intro q q' y sync run
  obtain ⟨claims, u, b, re, pre, sync', hb, hr⟩ := mapped.replay sync run
  refine ⟨claims, u, b, re, pre, sync', hb, fun w hw => ?_⟩
  obtain ⟨cs, rfl, values⟩ := hr w hw
  rw [← columns w (pre.agrees w hw)] at values
  exact padded_reads values (rel w (pre.agrees w hw))

end VerifierCircuit.Proof
