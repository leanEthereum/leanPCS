-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Ids.Final.Flock
public import Pi1.Rounds.Batch3
import Pi1.Piop.Counts
public import Pi1.Rounds.Pairs
public import Pi1.Sound.Code.Pure

@[expose] public section

/-!
# The batch's sumcheck as the verifier runs it, read by the batch's state

The verifier's paired sumcheck (`Pi1.Sound.Code.sumcheckPairsE`: `np` pair rounds of eight coefficients, then one
plain round of two, the challenges narrow) leaves the point and the last claim that the batch's state reads
(`pointAfter3 cantorBeta1 narrowE np`, `claimAfter3 narrowE np`), on records whose challenges are narrow
(`sumcheckPairsE_eq`).
-/

namespace Pi1.Ids

open Spec.Field Pi1.Rounds Pi1.Sound.Code LeanPcs.Field

/-- Horner's rule from the top is the fold from the right. -/
theorem polyEvalE_eq (c : List E) (p : E) : polyEvalE c p = KeccakVmProofs.UniStatement.polyEval c p := by
  unfold polyEvalE KeccakVmProofs.UniStatement.polyEval
  rw [List.foldl_reverse]

/-- **Spec's `β_1` is the PIOP's.** -/
theorem cantorBeta1_eq : Spec.Pi1.cantorBeta1 = Pi1.Rounds.cantorBeta1 := by
  unfold Spec.Pi1.cantorBeta1 Pi1.Rounds.cantorBeta1
  rw [Pi1.Rounds.epow_eq_pow]
  rfl

/-- **A pair round's polynomial** (`pair_round_poly` at degree `2`, its eight coefficients read) is `pairCoeffs`. -/
theorem pairRoundPolyE_eq (claim : E) (vals : List E) (hv : vals.length = 8) :
    pairRoundPolyE 2 claim vals = pairCoeffs claim vals := by
  have hl : (vals.take 3).length = 3 := by simp [hv]
  have hh : ((vals.drop 3).take 5).length = 5 := by simp [hv]
  have e := pairCoeffs_eq_rust claim (vals.take 3) ((vals.drop 3).take 5) hl hh
  have hv' : vals.take 3 ++ (vals.drop 3).take 5 = vals := by
    rw [show (vals.drop 3).take 5 = vals.drop 3 from List.take_of_length_le (by simp [hv]), List.take_append_drop]
  rw [hv'] at e
  rw [← e]
  rfl

theorem pairPointE_eq (z : E) : [(pairPointE z).1, (pairPointE z).2] = Pi1.Rounds.pairPoint cantorBeta1 z := by
  simp only [pairPointE, Pi1.Rounds.pairPoint, cantorBeta1_eq]

/-- The pair rounds' fold. -/
theorem foldl_pairs (rs : List (List E × List E)) (hrs : ∀ x ∈ rs, x.1.length = 8 ∧ ∃ z, x.2 = [narrowE z])
    (pt ch : Array E) (claim : E) :
    (rs.map fun x ↦ (x.1, x.2.headD 0)).foldl
      (fun (acc : Array E × Array E × E) (vals, z) ↦
        let (point, challenges, claim) := acc
        let message := pairRoundPolyE 2 claim vals
        let (y0, y1) := pairPointE z
        ((point.push y0).push y1, challenges.push z, polyEvalE message z)) (pt, ch, claim) =
      (pt ++ (pointAfterPairs cantorBeta1 narrowE rs).toArray, ch ++ (rs.map fun x ↦ x.2.headD 0).toArray,
        claimAfterPairs narrowE claim rs) := by
  induction rs generalizing pt ch claim with
  | nil => simp [pointAfterPairs, claimAfterPairs]
  | cons x rs ih =>
    obtain ⟨hx8, z, hz⟩ := hrs x (by simp)
    rw [List.map_cons, List.foldl_cons, ih (fun y hy ↦ hrs y (by simp [hy]))]
    simp only [pointAfterPairs, claimAfterPairs, hz, List.headD_cons, Pi1.Piop.narrowE_narrowE, polyEvalE_eq,
      pairRoundPolyE_eq _ _ hx8, ← pairPointE_eq, List.map_cons]
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · simp
    · simp

/-- **The verifier's paired sumcheck on narrow records** leaves the batch state's point and last claim. -/
theorem sumcheckPairsE_eq (np : ℕ) (claim : E) (rs : List (List E × List E)) (hl : rs.length = np + 1)
    (hp : ∀ x ∈ rs.take np, x.1.length = 8 ∧ ∃ z, x.2 = [narrowE z])
    (hlast : ∀ x ∈ rs.drop np, x.1.length = 2 ∧ ∃ z, x.2 = [narrowE z]) :
    sumcheckPairsE claim 2 (2 * np + 1) (rs.map fun x ↦ (x.1, x.2.headD 0)) =
      (pointAfter3 cantorBeta1 narrowE np rs, rs.map (fun x ↦ x.2.headD 0), claimAfter3 narrowE np claim rs) := by
  obtain ⟨xl, hd⟩ := List.length_eq_one_iff.mp (show (rs.drop np).length = 1 by simp [hl])
  obtain ⟨h2, z, hz⟩ := hlast _ (by rw [hd]; exact List.mem_singleton_self _)
  unfold sumcheckPairsE
  simp only [show (2 * np + 1) / 2 = np by omega, show (2 * np + 1) % 2 = 1 by omega, ↓reduceIte,
    ← List.map_take, ← List.map_drop, foldl_pairs (rs.take np) hp, hd]
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp h2
  have hmap : rs.map (fun x ↦ x.2.headD 0) = (rs.take np).map (fun x ↦ x.2.headD 0) ++ [narrowE z] := by
    conv_lhs => rw [← List.take_append_drop np rs, hd]
    simp [hz]
  rw [hmap]
  simp only [pointAfter3, claimAfter3, hd, sumcheckFold, List.map_cons, List.map_nil, List.zip_cons_cons,
    List.zip_nil_left, List.foldl_cons, List.foldl_nil, hz, hab, List.headD_cons, roundPolyE, claimAfterN,
    pointAfterN, Pi1.Piop.narrowE_narrowE, roundCoeffs, polyEvalE_eq, KeccakVmProofs.UniStatement.esum, List.drop_one,
    List.tail_cons, List.foldl_cons, List.foldl_nil, zero_add, List.getD_cons_zero, List.getD_cons_succ]
  simp

end Pi1.Ids

end
