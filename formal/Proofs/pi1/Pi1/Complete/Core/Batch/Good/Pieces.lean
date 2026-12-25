-- New here: pieces of the glue's `CorePieces`.
module

public import Pi1.Complete.Glue.Main
public import Pi1.Complete.Core.Batch.Good.Honest
public import Pi1.Complete.Glue.Defs
import Pi1.Complete.Core.Batch.Good.Sizes
public import Pi1.Complete.Core.Batch.Good.Twist
import Pi1.Complete.TraceShape
import Pi1.Ids.EvalShapes
public import Pi1.Ids.EvalKinds
import Pi1.Ids.RingIn
import Pi1.Basic

/-!
# The glue's pieces on the honest stages

* **`stackSizes`**: the glue's `StackSizes`, from `proverStacks_size`;
* **`c2Layout_stages`**: on the honest stages, `c2Of`'s chunks are the verifier's (`C2Layout` on the stages);
  **`c2Layout_of`**: `C2Layout`'s statement for a trace whose memory and bytecode heap blocks have a variable (it fails
  for a shape of one memory word or one instruction, where `c2Of`'s leaf count `2^r − 1` is `0` and the verifier's
  `1`).
* **`termsGood_stages`**: the glue's `TermsGood` on the honest stages, given Flock's point's `11 + h_SHA3` coordinates
  and `y_0(t)` neither `t` nor its first coordinate (`Z_bad`'s roots: the glue's `TermsGood` needs these two
  hypotheses).
-/

@[expose] public section

namespace Pi1.Complete.Good

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Pi1.Ids Pi1.Sound.Code Security.Pi1
  Pi1.Complete.Glue Spec.KeccakVm Pi1.Complete.Weights

/-- **The glue's `StackSizes`**: the honest stacks have their layouts' sizes. -/
theorem stackSizes : StackSizes := by
  intro g deployment hs choice _ s c
  have h := proverStacks_size hs s.htrace s.c1 s.f s.hc2 c
  cases c <;> exact h

/-- **`c2Of`'s chunks are the verifier's**, for a trace whose memory and bytecode heap blocks have a variable. -/
theorem c2Layout_of (trace : Trace) (program : Spec.KeccakVm.Program) (z : Array K) (alphas : List E) (beta gamma : E)
    (c2 : C2Data) (h : c2Of trace program z alphas beta gamma = some c2)
    (hr : ∀ bi ∈ trace.shape.heap.blocks.zipIdx, (bi.1.leaves = .memory ∨ bi.1.leaves = .bytecode) → 1 ≤ bi.1.r) :
    c2.constraintChunks = chunks (constraintCount trace.shape) ∧ c2.leafChunks = Pi1.Ids.leafChunksOf trace.shape := by
  obtain ⟨hcc, hlc, -⟩ := c2Of_spec h
  refine ⟨hcc, ?_⟩
  rw [hlc, leafChunks_eq _ hr, leafChunksOf_code, leafChunksOf_eq]

/-- **`C2Layout` on the honest stages**: at a deployment in scope, `c2Of`'s chunks are the verifier's. -/
theorem c2Layout_stages (g : KeccakState → KeccakState) (deployment : Deployment) (hs : deployment.shape ∈ shapes)
    (choice : CompletenessChoice) (s : Stages g deployment choice) :
    s.c2.constraintChunks = chunks (constraintCount s.trace.shape) ∧
      s.c2.leafChunks = Pi1.Ids.leafChunksOf s.trace.shape := by
  obtain ⟨h1, h2, h3⟩ := Pi1.Complete.traceOf_shape s.htrace
  refine c2Layout_of _ _ _ _ _ _ _ s.hc2 ?_
  rw [heap_congr h1 h2 h3]
  exact blocks_r_shapes _ hs

/-- **`TermsGood` on the honest stages**, Flock's point of `11 + h_SHA3` coordinates and `t` off `Z_bad`'s roots. -/
theorem termsGood_stages (hc : slotsCheck = true) (g : KeccakState → KeccakState) (deployment : Deployment)
    (hs : deployment.shape ∈ shapes) (choice : CompletenessChoice) (s : Stages g deployment choice)
    (hpt : s.point.length = 11 + deployment.shape.heights.getD opSha3 0)
    (hy : (yOf s.trace.shape (s.pointDraw.getD 0 0)).getD 0 0 ≠ s.pointDraw.getD 0 0 ∧
      (yOf s.trace.shape (s.pointDraw.getD 0 0)).getD 0 0 ≠ s.point.getD 0 0) :
    ∀ x ∈ s.out.combined, ∀ tm ∈ x.2.terms,
      TermGood x.2 (Pi1.Complete.layoutOf (layoutsOf deployment.shape) x.1) tm := by
  obtain ⟨h1, h2, h3⟩ := Pi1.Complete.traceOf_shape s.htrace
  have hκ : 1 ≤ s.trace.shape.heights.getD opSha3 0 := by
    rw [h3]; exact (evalShape_of ⟨deployment.shape, deployment.program⟩ hs).kappa
  rw [← layoutsOf_congr h1 h2 h3]
  exact termGood_honest hc s.trace.shape hκ _ _ _ _ _ _ _ _ _ _ (by rw [hpt, h3]) hy

end Pi1.Complete.Good

end

/-- info: 'Pi1.Complete.Good.stackSizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.stackSizes

/-- info: 'Pi1.Complete.Good.c2Layout_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.c2Layout_stages

/-- info: 'Pi1.Complete.Good.termsGood_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Good.termsGood_stages
