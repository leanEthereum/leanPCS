module

public import VerifierCircuit.Proof.WalkOodU
public import VerifierCircuit.Proof.WalkPublic

open LeanPCS

/-! # The count of the stacked claims of a range

The walk of a range batches the ring claim, the kept claims on columns of the stack and the out-of-domain claim. The
guard of the batch allows at most `maxStackedClaims` of them. The claims before the filter are the five claims of the
bus, one claim for each value of each table and the three public claims (`publicColumns_count`), so the guard holds at
each run, for any hints (`walkU_claims_count`). The scales of the batch have one entry for each batched claim
(`scales_count`), and the out-of-domain point has one coordinate for each value below the top of the stack one-hot
(`oodPoint_length`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

/-- The powers have the count that the call gives. -/
theorem powers_returns (base : Val) (count : Nat) : BuildReturns (powers base count) (·.length = count) := by
  let step := fun (p : Val × Array Val) (_ : Nat) => do
    return (← p.1.mul base, p.2.push p.1)
  have go (xs : List Nat) (v : Val) (arr : Array Val) :
      BuildReturns (xs.foldlM step (v, arr)) (·.2.size = arr.size + xs.length) := by
    induction xs generalizing v arr with
    | nil => exact BuildReturns.pure (by simp)
    | cons x xs ih =>
      simp only [List.foldlM_cons, step, bind_assoc, pure_bind]
      exact BuildReturns.skip _ fun next => (ih next (arr.push v)).imp fun _ h => by simp at h ⊢; omega
  have loop := forIn_fold (m := Build) step (List.range' 0 count) (.constant 1, #[])
  simp only [step, bind_assoc, pure_bind] at loop
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one, loop]
  exact (go _ _ _).bind fun _ h => BuildReturns.pure (by simpa using h)

/-- The public memory claims add three claims. -/
theorem publicColumns_count (l : Spec.Verifier.Layout) (input : Digest) (before : List ColumnClaim) :
    WalkReturns (publicColumns l input before) (·.length = before.length + 3) := by
  unfold publicColumns
  refine WalkReturns.skip _ fun _ => ?_
  simp only [List.zipIdx_cons, List.zipIdx_nil, List.forIn_cons, List.forIn_nil, bind_assoc, pure_bind]
  iterate 3 refine WalkReturns.skip _ fun _ => ?_
  exact WalkReturns.pure (by simp)

private theorem tableColumns_length (rs : List TableEvaluations) :
    (tableColumns rs).length ≤ (rs.map (·.2.length)).sum := by
  unfold tableColumns
  generalize Spec.Verifier.globalColumnBases = bases
  induction bases generalizing rs with
  | nil => simp
  | cons base bases ih =>
    obtain _ | ⟨⟨pt, vs⟩, rs⟩ := rs
    · simp
    · have := ih rs
      simp only [List.zip_cons_cons, List.flatMap_cons, List.length_append, List.length_map, List.length_zipIdx,
        List.map_cons, List.sum_cons] at this ⊢
      omega

/-- The count guard of the stacked batch holds. The ring claim, the kept claims and the out-of-domain claim of each run
of the walk of a range are at most `maxStackedClaims`. The claims before the filter are the claims of the bus, the
column claims of the tables and the public claims, with the counts that each phase returns. -/
theorem walkU_claims_count {bus : BusResult} {ev : List TableEvaluations} {claims : List ColumnClaim}
    {placements : Universal.Placements} {target oodValue : Val} (busCount : bus.claims.length = 5)
    (widths : ev.map (·.2.length) = Spec.Verifier.tableWidths)
    (publicCount : claims.length = (bus.claims ++ tableColumns ev).length + 3) :
    ([target] ++ (claims.filter (placements.commits ·.column)).map (·.value) ++ [oodValue]).length ≤
      Spec.Verifier.maxStackedClaims := by
  have columns := tableColumns_length ev
  rw [widths] at columns
  have kept := List.length_filter_le (placements.commits ·.column) claims
  have room : Spec.Verifier.tableWidths.sum + 10 ≤ Spec.Verifier.maxStackedClaims := by decide +kernel
  simp only [List.length_append, List.length_map, List.length_singleton] at publicCount ⊢
  omega

/-- The out-of-domain point has one coordinate for each value below the top of the stack one-hot. The one-hot needs an
entry, since the mask of a one-hot with no entry has `low` entries and its top is `low - 1`. -/
theorem oodPoint_length (stack : OneHot) (nonempty : stack.entries ≠ []) :
    WalkReturns (oodPoint stack) (·.1.length = stack.high) := by
  have positive := List.length_pos_iff.mpr nonempty
  unfold oodPoint
  refine (BuildReturns.liftWalk (mask_length stack)).bind fun m hm => ?_
  refine WalkReturns.bind ⟨fun run => walkMapM_length _ m _ _ run⟩ fun z hz => ?_
  refine WalkReturns.skip _ fun _ => WalkReturns.pure ?_
  simp only [OneHot.high]
  omega

end VerifierCircuit.Proof
