-- New here: the verifier's end on the honest proof, from its relations.
module

public import Pi1.Complete.Core.Batch.Inner.Finish
public import Pi1.Complete.Core.Batch.Inner.Slot

/-!
# The verifier's end, from the relations

**`finish_of_reads`**: when the verifier's prefix leaves the combined claims of relations `rels` by `ρ`
(`combine` at `E` is `combineE`) and every relation of every commitment is read by the batch on the honest stacks
(`RelReads`: Flock's ring-switch relation with its claim, every other relation holding with its terms reading their
values: column terms by `termReads_column`, slot terms by `termReads_slot`), the prover's batch writes bytes that the
verifier's `finish` reads to the openings of the stacks' multilinear extensions (`honestOpenings`), its terminal
zero, given the weight tables are the weights on the cube (`WeightsOnCube`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover UniSound UniStatement Finset
  Pi1.Sound.Code Pi1.Ids Pi1.Complete.Core

/-- **The verifier's end on the honest proof, from its relations.** -/
theorem finish_of_reads (g : KeccakState → KeccakState) (c : KeccakChannel) (hc : Written c) (out : CombinedOut E)
    (rels : List (Relation E)) (ρ : E)
    (hcomb : out.combined = commitments.filterMap fun c ↦ (combineE rels c ρ).map (c, ·))
    (st : Stacks) (stk : Commitment → Array K)
    (hsize : ∀ x ∈ out.combined, (stk x.1).size = 2 ^ (layoutOf out.layouts x.1).vars)
    (hpos : ∀ x ∈ out.combined, 0 < (layoutOf out.layouts x.1).vars)
    (hV : batchVarsOf out.layouts ≤ 64) (hL : ∀ c, LimbsSmall (layoutOf out.layouts c))
    (hS : ∀ x ∈ out.combined, SlotsShortIn x.2 (layoutOf out.layouts x.1))
    (hW : WeightsOnCube out.combined out.layouts out.ringMap out.lambda stk)
    (hreads : ∀ c, ∀ r ∈ mine rels c,
      RelReads st (layoutOf out.layouts c) out.ringMap (batchVarsOf out.layouts) (stk c) (mergedPoint (mine rels c)) r) :
    ∃ (point values : List E) (c' : KeccakChannel) (B : Bytes),
      (batchProve (permOf g) out.combined out.layouts out.ringMap out.lambda stk).run c =
        pure (some (point, values), c') ∧
      Written c' ∧ c'.stream.toList = c.stream.toList ++ B ∧ point.length = batchVarsOf out.layouts ∧
      ∀ (rest : Bytes) (Z : Array E),
        runC (finish out : ChannelM Id (Reduced E)) (permOf g) (R c (B ++ rest) Z) =
          pure (.ok ⟨out.roots, out.oods, honestOpenings out stk point, out.relations,
              out.layouts.map fun (c, l) ↦ (c, l.vars)⟩,
            R c' rest (Z.push 0)) := by
  refine finish_honest g c hc out stk hsize hpos hV (fun x _ ↦ hL x.1) hS hW fun x hx ↦ ?_
  rw [hcomb] at hx
  exact inner_of_combined st rels ρ (layoutOf out.layouts) stk out.ringMap _ hV hL hreads x hx

end Pi1.Complete

end

/-- info: 'Pi1.Complete.finish_of_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.finish_of_reads
