-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The argument is legacy
-- `formal/legacy/UniKeccakSound/UniKeccakSound/Ids/Final.lean`'s (the batch's terminal read as the sum's value at the
-- batch's point), on the code link's reduction.
module

public import Pi1.Ids.FinalE

@[expose] public section

/-!
# The last link: the batch's state at the end of a completed run

On a completed run whose batch terminal vanishes (`(endOf …).2 = 0`) and whose three openings hold of the
commitments' words (`HoldsW`: `C1`'s `w1`, `C2`'s `w2`, the setup's words), the batch's state at the end holds
(`batch_state`): the sumcheck's last claim is `Σ_k λ^k Ŵ_k(r) Ĉ_k(r)` at its point `r`, given the bridges
`FinalBridges` (each a `Prop` about the code link's definitions):

* `allCommitted`: every commitment has relations (`combineE` returns a claim);
* `weightBase`: `weightAtE` does not read its cache's base id;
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
  w.1 = pt.length ∧ multilinearEval (w.2.toList.map ofK) pt = v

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
  weightBase : ∀ claim L r k rm, weightAtE claim L r k rm = weightAtE claim L r 0 rm
  weightMle : ∀ s ch fd t vals ρ (r : List E) c, CountsFit D.shape s.2 → FlockGood D.κ fd → (zb D fd).eval t ≠ 0 →
    r.length = batchV D.shape →
    foldAll (fun u ↦ weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) (bitsE u (batchV D.shape)) 0
      (ringMapAt D.κ fd)) r 0 = weightAtE (combAt D s ch fd t vals ρ c) (layoutOf D.shape c) r 0 (ringMapAt D.κ fd)
  stackFold : ∀ (w : Pi1.Sound.Chain.Words) (V : ℕ) (r : List E), w.1 ≤ V → r.length = V →
    foldAll (stE (stk w) w.1) r 0 = extOf w.1 V r * multilinearEval (w.2.toList.map ofK) (r.take w.1)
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
  simp only [batchEndE, commitments, List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
    List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil]
  refine Prod.ext ?_ ?_
  · simp [layoutOf]
  · simp only [layoutOf, extOf, batchV]
    ring

end Pi1.Ids

end
