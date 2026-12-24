-- New here: the verifier's end (`finish`: the batch, then the reduction's result) on the honest proof.
module

public import Pi1.Complete.Core.Batch.Inner.Sum
public import Pi1.Complete.Core.Batch.Split

/-!
# The verifier's end on the honest proof

**`finish_honest`**: on the combined claims the verifier's prefix leaves (`CombinedOut`, `reduce_eq`), when each claim
holds of its stack (`InnerHolds`) and each weight table is the claim's weight on the cube (`WeightsOnCube`), the
prover's batch (`batchProve`) writes bytes `B`, and the verifier's `finish` at the reader of `B` returns the
reduction with the openings `(commitment, point cut to the stack's variables, the stack's multilinear extension
there)`, the batch's terminal required zero being `0`.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover UniSound UniStatement Finset
  Pi1.Sound.Code Pi1.Ids

/-- **The honest openings**: each combined claim's commitment, the point cut to its stack's variables, and its
stack's multilinear extension there. -/
def honestOpenings (out : CombinedOut E) (stk : Commitment → Array K) (point : List E) :
    List (Commitment × List E × E) :=
  out.combined.map fun x ↦ (x.1, point.take (layoutOf out.layouts x.1).vars,
    LeanVM.Protocol.Verifier.multilinearEval ((stk x.1).toList.map ofK) (point.take (layoutOf out.layouts x.1).vars))

/-- **The verifier's end on the honest proof.** -/
theorem finish_honest (g : KeccakState → KeccakState) (c : KeccakChannel) (hc : Written c) (out : CombinedOut E)
    (stk : Commitment → Array K)
    (hsize : ∀ x ∈ out.combined, (stk x.1).size = 2 ^ (layoutOf out.layouts x.1).vars)
    (hpos : ∀ x ∈ out.combined, 0 < (layoutOf out.layouts x.1).vars)
    (hV : batchVarsOf out.layouts ≤ 64) (hL : ∀ x ∈ out.combined, LimbsSmall (layoutOf out.layouts x.1))
    (hS : ∀ x ∈ out.combined, SlotsShortIn x.2 (layoutOf out.layouts x.1))
    (hW : WeightsOnCube out.combined out.layouts out.ringMap out.lambda stk)
    (hin : ∀ x ∈ out.combined,
      InnerHolds (batchVarsOf out.layouts) (layoutOf out.layouts x.1) out.ringMap x.2 (stk x.1)) :
    ∃ (point values : List E) (c' : KeccakChannel) (B : Bytes),
      (batchProve (permOf g) out.combined out.layouts out.ringMap out.lambda stk).run c =
        pure (some (point, values), c') ∧
      Written c' ∧ c'.stream.toList = c.stream.toList ++ B ∧ point.length = batchVarsOf out.layouts ∧
      ∀ (rest : Bytes) (Z : Array E),
        runC (finish out : ChannelM Id (Reduced E)) (permOf g) (R c (B ++ rest) Z) =
          pure (.ok ⟨out.roots, out.oods, honestOpenings out stk point, out.relations,
              out.layouts.map fun (c, l) ↦ (c, l.vars)⟩,
            R c' rest (Z.push 0)) := by
  have htarget := htarget_of_inner out.combined out.layouts out.ringMap out.lambda stk hsize hW hin
  obtain ⟨point, values, c', B, hrun, hc', hstr, hpl, hvl, hvals, hread⟩ :=
    batch_sync out.combined out.layouts out.ringMap out.lambda stk g c hc hsize hpos htarget
  obtain ⟨hz, hopen, hmle⟩ := batchEnd_honest out.combined out.layouts out.ringMap out.lambda stk point values hpl
    hvl hsize hvals hV hL hS hW
  have hlist : (out.combined.zip values).map (fun x ↦ (x.1.1, point.take (layoutOf out.layouts x.1.1).vars, x.2)) =
      honestOpenings out stk point := by
    unfold honestOpenings
    apply List.ext_getElem
    · simp [hvl]
    · intro k h1 h2
      have hk : k < out.combined.length := by simpa [hvl] using h1
      simp only [List.getElem_map, List.getElem_zip]
      have := hmle k hk
      rw [List.getD_eq_getElem _ _ (by omega)] at this
      rw [this]
      rfl
  refine ⟨point, values, c', B, hrun, hc', hstr, hpl, fun rest Z ↦ ?_⟩
  unfold finish
  rw [runC_bind, hread rest Z, hz, hopen, hlist]
  rfl

end Pi1.Complete

end

/-- info: 'Pi1.Complete.finish_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.finish_honest
