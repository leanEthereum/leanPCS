-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The argument is legacy
-- `formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Final.lean`'s (the batch's terminal read as the sum's value at the
-- batch's point), on the code link's reduction.
module

public import Pi1.Ids.FinalE
public import Pi1.Ids.Weight

@[expose] public section

/-!
# The last link: the batch's state at the end of a completed run

On a completed run whose batch terminal vanishes (`(endOf …).2 = 0`) and whose three openings hold of the
commitments' words (`HoldsW`: `C1`'s `w1`, `C2`'s `w2`, the setup's words), the batch's state at the end holds
(`batch_state`): the sumcheck's last claim is `Σ_k λ^k Ŵ_k(r) Ĉ_k(r)` at its point `r`, given the bridges
`FinalBridges` (each a `Prop` about the code link's definitions):

* `allCommitted`: every commitment has relations (`combineE` returns a claim);
* `batchSmall`, `limbsSmall`: the batch over at most `64` variables, every limb's below `2^62` (so `weightAtE` does
  not read its cache's base id, `weightBase_of_linear weightAtLinear`);
* `weightMle`: a combined claim's weight at the batch's point is the fold of its values on the cube, off `Z_bad`'s
  roots (legacy `WeightMleK`);
* `stackFold`: a zero-extended stack's fold at a point is its multilinear extension at the point's first coordinates
  times the extension's factors `Π_j (1 + r_j)`;
* `layoutVars`: every stack has at most the batch's variables.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound UniStatement Spec Spec.Pi1 Pi1.Sound.Code Pi1.Piop Finset

/-- **A claim holds of words**: as many variables as the point's coordinates, and their multilinear extension
(`multilinearEval`, word `t` at the bits of `t`, bit `0` first) at the point is the value (`LeanPcs.PcsClaim.Holds`). -/
def HoldsW (w : Pi1.Sound.Chain.Words) (pt : List E) (v : E) : Prop :=
  w.1 = pt.length ∧ LeanVM.Protocol.Verifier.multilinearEval (w.2.toList.map ofK) pt = v

/-- The words of a commitment: `C1`'s, `C2`'s, the setup's. -/
noncomputable def wordsFor (D : Dep) (w1 w2 : Pi1.Sound.Chain.Words) : Commitment → Pi1.Sound.Chain.Words
  | .c1 => w1
  | .c2 => w2
  | .setup => ⟨_, setupWords D.program D.shape⟩

theorem stackFor_wordsFor (D : Dep) (w1 w2 : Pi1.Sound.Chain.Words) (c : Commitment) :
    stackFor D (stk w1) (stk w2) c = stk (wordsFor D w1 w2 c) := by
  cases c <;> rfl

/-- The extension's factors `Π_{vars ≤ j < V} (1 + r_j)` (`batch`'s `extension`). -/
def extOf (vars V : ℕ) (r : List E) : E := (List.range' vars (V - vars)).foldl (fun (acc : E) j ↦ acc * (1 + r[j]!)) 1

/-- **The bridges of the last link's batch.** -/
structure FinalBridges (D : Dep) : Prop where
  allCommitted : ∀ s ch fd t vals ρ c, (combineE (relsAt D s ch fd t vals) c ρ).isSome
  batchSmall : batchV D.shape ≤ 64
  limbsSmall : ∀ c, LimbsSmall (layoutOf D.shape c)
  weightMle : ∀ s ch fd t vals ρ (r : List E) c, CountsFit D.shape s.2 → FlockGood D.κ fd → (zb D fd).eval t ≠ 0 →
    r.length = batchV D.shape →
    foldAll (fun u ↦ weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) (bitsE u (batchV D.shape)) 0
      (ringMapAt D.κ fd)) r 0 = weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) r 0 (ringMapAt D.κ fd)
  stackFold : ∀ (w : Pi1.Sound.Chain.Words) (V : ℕ) (r : List E), w.1 ≤ V → r.length = V →
    foldAll (stE (stk w) w.1) r 0 = extOf w.1 V r * LeanVM.Protocol.Verifier.multilinearEval (w.2.toList.map ofK) (r.take w.1)
  layoutVars : ∀ c, (layoutOf D.shape c).vars ≤ batchV D.shape

/-- **The combined claims**, every commitment having relations. -/
theorem combinedOf_eq (D : Dep) (fb : FinalBridges D) (pi : Spec.Bytes) (done : Done) :
    combinedOf D pi done =
      commitments.map fun c ↦ (c, combAt D (sOf pi done) (chOf done) (fdD D.κ done) (tOf D done) (valsOf D done)
        (rhoOf D done) c) := by
  unfold combinedOf combAt
  simp only [commitments, List.filterMap_cons, List.filterMap_nil, List.map_cons, List.map_nil]
  have h := fun c ↦ fb.allCommitted (sOf pi done) (chOf done) (fdD D.κ done) (tOf D done) (valsOf D done)
    (rhoOf D done) c
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (h .c1)
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (h .c2)
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (h .setup)
  simp [ha, hb, hd]

/-- **The batch's end on the three commitments' claims**: their openings at the point cut to each stack, and the
terminal `Σ_k λ^k W_k(r) ext_k v_k + last`. -/
theorem batchEndE_three (S : Shape) (X : Commitment → Combined E) (rm : List E) (l : E) (r : List E) (last : E)
    (v0 v1 v2 : E) :
    batchEndE (commitments.map fun c ↦ (c, X c)) (layoutsOf S) rm l r last [v0, v1, v2] =
      ([(.c1, r.take (layoutOf S .c1).vars, v0), (.c2, r.take (layoutOf S .c2).vars, v1),
          (.setup, r.take (layoutOf S .setup).vars, v2)],
        weightAtE (X .c1) (layoutOf S .c1) r 0 rm * extOf (layoutOf S .c1).vars (batchV S) r * v0 +
          l * weightAtE (X .c2) (layoutOf S .c2) r 10000 rm * extOf (layoutOf S .c2).vars (batchV S) r * v1 +
          l * l * weightAtE (X .setup) (layoutOf S .setup) r 20000 rm * extOf (layoutOf S .setup).vars (batchV S) r *
            v2 + last) := by
  simp only [batchEndE, batchStepE, commitments, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ ?_
  · simp [layoutOf]
  · simp only [layoutOf, extOf, batchV]
    ring

/-- The batch's records in a completed run: `np` pairs of eight values, then a plain round of two. -/
theorem doneFits_batch (np : ℕ) (B : Done)
    (h : DoneFits (List.replicate np ⟨false, 8, 0⟩ ++ [⟨false, 2, 0⟩]) B) :
    B.length = np + 1 ∧ (∀ x ∈ B.take np, x.1.2.length = 8) ∧ ∀ x ∈ B.drop np, x.1.2.length = 2 := by
  obtain ⟨B1, B2, rfl, h1, h2⟩ := doneFits_append_split _ _ _ h
  have l1 := FlockSound.Uni.doneFits_length h1
  have l2 := FlockSound.Uni.doneFits_length h2
  simp only [List.length_replicate, List.length_singleton] at l1 l2
  refine ⟨by simp [l1, l2], ?_, ?_⟩
  · rw [List.take_left' l1]
    intro x hx
    have key : ∀ (n : ℕ) (d : Done), DoneFits (List.replicate n ⟨false, 8, 0⟩) d → ∀ x ∈ d, x.1.2.length = 8 := by
      intro n
      induction n with
      | zero => intro d hd x hx; cases d with
        | nil => exact absurd hx List.not_mem_nil
        | cons _ _ => exact hd.elim
      | succ n ih => intro d hd x hx; cases d with
        | nil => exact hd.elim
        | cons y d =>
          rcases List.mem_cons.mp hx with rfl | hx
          · exact hd.1.2
          · exact ih d hd.2.2 x hx
    exact key np B1 h1 x hx
  · rw [List.drop_left' l1]
    intro x hx
    rcases B2 with _ | ⟨y, _ | ⟨z, B2⟩⟩
    · exact absurd hx List.not_mem_nil
    · rcases List.mem_singleton.mp hx with rfl
      exact h2.1.2
    · exact h2.2.2.elim

/-- **The batch's state at the end of a completed run**, off `Z_bad`'s roots. -/
theorem batch_state (D : Dep) (fb : FinalBridges D) {nV np : ℕ} (hvars : batchV D.shape = 2 * np + 1)
    (pi : Spec.Bytes) (done : Done) (tl : List E) (w1 w2 : Pi1.Sound.Chain.Words)
    (hd : DoneFits (rec4Rounds 7 D.κ nV np) done)
    (hgood : CountsFit D.shape (sOf pi done).2 ∧ FlockGood D.κ (fdD D.κ done))
    (hzb : (zb D (fdD D.κ done)).eval (tOf D done) ≠ 0)
    (hnar : ∀ x ∈ done.drop (30 + D.κ), ∃ z, x.2 = [narrowE z]) (htl : tl.length = 3)
    (hzero : (endOf D pi done tl).2 = 0)
    (hclaims : ∀ op ∈ (endOf D pi done tl).1, HoldsW (wordsFor D w1 w2 op.1) op.2.1 op.2.2) :
    BatchState3 UniStatement.cantorBeta1 narrowE
      (prod D (sOf pi done) (stk w1) (chOf done) (fdD D.κ done) (stk w2) (tOf D done) (valsOf D done)
        (rhoOf D done) (lamOf D done))
      (target D (sOf pi done) (stk w1) (chOf done) (fdD D.κ done) (stk w2) (tOf D done) (valsOf D done)
        (rhoOf D done) (lamOf D done))
      ((done.drop (30 + D.κ)).map fun x ↦ (x.1.2, x.2)) := by
  obtain ⟨x0, M, y, v, B, hdone, hM, -, -, -, -, -, -, -, hB⟩ := rec4_cut done hd
  have hdrop : done.drop (30 + D.κ) = B := by rw [hdone]; exact drop_cut x0 M y v B hM
  obtain ⟨hBl, hB8, hB2⟩ := doneFits_batch np B hB
  set rs := (done.drop (30 + D.κ)).map fun x ↦ (x.1.2, x.2) with hrs
  have hrl : rs.length = np + 1 := by rw [hrs, List.length_map, hdrop, hBl]
  have hp : ∀ x ∈ rs.take np, x.1.length = 8 ∧ ∃ z, x.2 = [narrowE z] := by
    intro x hx
    rw [hrs, hdrop, ← List.map_take] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ⟨hB8 b hb, hnar b (by rw [hdrop]; exact List.mem_of_mem_take hb)⟩
  have hlast : ∀ x ∈ rs.drop np, x.1.length = 2 ∧ ∃ z, x.2 = [narrowE z] := by
    intro x hx
    rw [hrs, hdrop, ← List.map_drop] at hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact ⟨hB2 b hb, hnar b (by rw [hdrop]; exact List.mem_of_mem_drop hb)⟩
  have hcomb := combinedOf_eq D fb pi done
  obtain ⟨v0, v1, v2, rfl⟩ := List.length_eq_three.mp htl
  have hbo : batchOf D pi done = (pointAfter3 UniStatement.cantorBeta1 narrowE np rs, rs.map (fun x ↦ x.2.headD 0),
      claimAfter3 narrowE np (batchTargetE (combinedOf D pi done) (lamOf D done)) rs) := by
    unfold batchOf
    rw [hvars, ← sumcheckPairsE_eq np _ rs hrl hp hlast, hrs, List.map_map]
    rfl
  have hend : endOf D pi done [v0, v1, v2] = batchEndE (commitments.map fun c ↦ (c, combAt D (sOf pi done)
      (chOf done) (fdD D.κ done) (tOf D done) (valsOf D done) (rhoOf D done) c)) (layoutsOf D.shape)
      (ringMapAt D.κ (fdD D.κ done)) (lamOf D done) (batchOf D pi done).1 (batchOf D pi done).2.2 [v0, v1, v2] := by
    unfold endOf
    rw [hcomb]
  rw [batchEndE_three] at hend
  rw [hend] at hzero hclaims
  simp only [hbo] at hzero hclaims
  set pt := pointAfter3 UniStatement.cantorBeta1 narrowE np rs with hpt
  have hptl : pt.length = batchV D.shape := by rw [hpt, length_pointAfter3, hrl, hvars]; omega
  have hc0 := hclaims (.c1, pt.take (layoutOf D.shape .c1).vars, v0) (by simp)
  have hc1 := hclaims (.c2, pt.take (layoutOf D.shape .c2).vars, v1) (by simp)
  have hc2 := hclaims (.setup, pt.take (layoutOf D.shape .setup).vars, v2) (by simp)
  simp only at hc0 hc1 hc2
  have hv : ∀ c, (wordsFor D w1 w2 c).1 = (pt.take (layoutOf D.shape c).vars).length →
      (wordsFor D w1 w2 c).1 = (layoutOf D.shape c).vars := fun c h ↦ by
    rw [h, List.length_take, hptl]; exact min_eq_left (fb.layoutVars c)
  have hB : ∀ c v, HoldsW (wordsFor D w1 w2 c) (pt.take (layoutOf D.shape c).vars) v →
      foldAll (fun u ↦ stE (stackFor D (stk w1) (stk w2) c) (layoutOf D.shape c).vars u) pt 0 =
        extOf (layoutOf D.shape c).vars (batchV D.shape) pt * v := fun c v h ↦ by
    have hw := hv c h.1
    rw [stackFor_wordsFor, ← hw, fb.stackFold _ _ pt (by rw [hw]; exact fb.layoutVars c) hptl,
      show List.take (wordsFor D w1 w2 c).fst pt = List.take (layoutOf D.shape c).vars pt by rw [hw], h.2, hw]
  have htg : batchTargetE (combinedOf D pi done) (lamOf D done) = ∑ k ∈ Finset.range 3, lamOf D done ^ k *
      (combAt D (sOf pi done) (chOf done) (fdD D.κ done) (tOf D done) (valsOf D done) (rhoOf D done) (cm k)).value := by
    rw [hcomb]
    simp only [batchTargetE, commitments, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
      Finset.sum_range_succ, Finset.sum_range_zero, cm, List.getD_cons_zero, List.getD_cons_succ]
    ring
  unfold prod target
  simp only [hgood.1, hgood.2, and_self, ↓reduceIte]
  rw [(batchState3_full_np _ np _ _ _ rs hvars hrl).2, ← htg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, cm, commitments, List.getD_cons_zero,
    List.getD_cons_succ]
  rw [fb.weightMle _ _ _ _ _ _ pt .c1 hgood.1 hgood.2 hzb hptl, fb.weightMle _ _ _ _ _ _ pt .c2 hgood.1 hgood.2 hzb hptl,
    fb.weightMle _ _ _ _ _ _ pt .setup hgood.1 hgood.2 hzb hptl, hB _ _ hc0, hB _ _ hc1, hB _ _ hc2,
    weightBase_of_linear weightAtLinear _ _ pt 10000 _ (by rw [hptl]; exact fb.batchSmall) (fb.limbsSmall .c2),
    weightBase_of_linear weightAtLinear _ _ pt 20000 _ (by rw [hptl]; exact fb.batchSmall) (fb.limbsSmall .setup)] at *
  rw [← sub_eq_zero, CharTwo.sub_eq_add]
  linear_combination hzero

end Pi1.Ids

end
