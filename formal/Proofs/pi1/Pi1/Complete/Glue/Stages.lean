-- New here: the honest run's stages exist for every choice in scope off the degenerate challenges.
module

public import Pi1.Complete.Glue.Main
public import Pi1.Complete.Shapes
public import Pi1.Complete.Residual
import Pi1.Complete.Glue.Writer
import Pi1.Complete.Core.Trace.Some
import Pi1.Complete.TraceShape
import Pi1.Ids.RingIn
import Pi1.Sound.Link.Shapes

/-!
# The honest run's stages exist

At a deployment in scope and a choice in scope, the honest run at `g` reaches the bus's draw (`stagesA_of`: the trace,
`C1`'s and the setup's commitments at `g`, whose shapes are valid at the reference shapes), and off a degenerate bus
draw it reaches the late draw (`stages_of`: Flock's prover, `C2`'s data and commitment, the point draw, the values at
`t`, the late draw), given the pieces.
-/

@[expose] public section

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code

variable {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}

/-! ## The shapes -/

/-- A deployed shape's `C1` shape is valid. -/
theorem c1Shape_valid (hD : deployment.shape ∈ shapes) : (c1Shape deployment.shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [c1Shape_reference]; exact valid_27
  · rw [c1Shape_bench8]; exact valid_23

/-- A deployed shape's setup shape is valid. -/
theorem setupShape_valid (hD : deployment.shape ∈ shapes) : (setupShape deployment.shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [setupShape_reference]; exact valid_23
  · rw [setupShape_bench8]; exact valid_23

/-- A deployed shape's `C2` shape is valid. -/
theorem c2Vars_valid (hD : deployment.shape ∈ shapes) :
    (⟨c2Vars deployment.shape, Spec.Frame.logInvRate⟩ : LeanPcs.Shape).Valid := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h]
  · rw [Pi1.Sound.Link.c2Vars_reference]; decide
  · rw [Pi1.Sound.Link.c2Vars_bench8]; exact valid_23

/-- The shape's validity, at the reference shapes. -/
theorem validate_of (hD : deployment.shape ∈ shapes) : deployment.shape.validate = true := by
  simp only [shapes, List.mem_cons, List.not_mem_nil, or_false] at hD
  rcases hD with h | h <;> rw [h] <;> decide +kernel

/-- **`C2`'s layout is the verifier's**, at the deployment's shape. -/
theorem c2_layout_vars (P : CorePieces) (hD : deployment.shape ∈ shapes) {trace : Trace} {program : Spec.KeccakVm.Program} {z : Array K}
    {alphas : List E} {beta gamma : E} {c2 : C2Data} (hc2 : c2Of trace program z alphas beta gamma = some c2)
    (hlm : trace.shape.logMemory = deployment.shape.logMemory) (hlb : trace.shape.logBytecode = deployment.shape.logBytecode)
    (hh : trace.shape.heights = deployment.shape.heights) :
    (c2Shape deployment.shape c2) = ⟨c2Vars deployment.shape, Spec.Frame.logInvRate⟩ := by
  obtain ⟨h1, h2⟩ := P.c2Layout _ hD trace hlm hlb hh program z alphas beta gamma c2 hc2
  have hheap : trace.shape.heap = deployment.shape.heap := by
    unfold Shape.heap; rw [hlm, hlb, hh]
  have hcv : constraintCount trace.shape = constraintCount deployment.shape := by
    unfold constraintCount; rw [hh, hlm]
  have hlc : Pi1.Ids.leafChunksOf trace.shape = Pi1.Sound.Code.leafChunksOf deployment.shape := by
    rw [Pi1.Ids.leafChunksOf_code]
    unfold Pi1.Sound.Code.leafChunksOf
    rw [hheap]
  unfold c2Shape C2Data.layout c2Vars c2ColumnsOf
  rw [h1, h2, hcv, hlc]

/-! ## The stages -/

/-- **The honest run reaches the bus's draw.** -/
theorem stagesA_of (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment) :
    Nonempty (StagesA g deployment choice) := by
  obtain ⟨hkv, hfit, hpi⟩ := hV
  obtain ⟨_, -, htr0, -, -⟩ := Pi1.Complete.Core.Trace.traceOf_some hkv hfit hpi
  obtain ⟨trace, htr⟩ : ∃ trace, traceOf deployment.shape deployment.program choice.publicInput choice.witness =
    some trace := ⟨_, htr0⟩
  have hvalid : (c1Shape trace.shape).Valid := by
    rw [c1Shape_traceOf htr]; exact c1Shape_valid hD
  obtain ⟨c1, hc1⟩ := commit_some_id hvalid g (c1Words trace (qflockOf trace))
  obtain ⟨f, hf⟩ := commit_some_id (setupShape_valid hD) g (setupWords deployment.program deployment.shape)
  exact ⟨⟨trace, htr, c1, hc1, f, hf, _, rfl, _, _, rfl⟩⟩

/-- **The honest run reaches the late draw**, off a degenerate bus draw, given the pieces. -/
theorem stages_of (P : CorePieces) (hD : deployment.shape ∈ shapes) (hV : choice.Valid deployment)
    (a : StagesA g deployment choice)
    (hb : ¬ BadBeta a.trace deployment.program (busSquares (a.bus.getD 0 0) 4) (a.bus.getD 1 0)) :
    ∃ s : Stages g deployment choice, s.toStagesA = a := by
  obtain ⟨hkv, hfit, -⟩ := hV
  have hTF := P.traceFacts _ _ _ _ _ hkv hfit (validate_of hD) a.htrace
  obtain ⟨hlm, hlb, hh⟩ := traceOf_shape a.htrace
  have hW : Written a.cA := by
    have := (ext_frontA g a.trace a.c1.commitment (KeccakChannel.writer a.seed) (Written.writer _)).1
    rwa [a.hA] at this
  obtain ⟨point, slices, cF, B, zs, hrun, -⟩ := P.flock g a.trace hTF.valid a.cA hW (a.bus.getD 3 0)
  rw [hh] at hrun
  obtain ⟨c2, hc2, -⟩ := P.relations a.trace deployment.program choice.publicInput hTF
    ⟨deployment.shape, hD, hh, hlm, hlb⟩ (a.bus.getD 0 0)
    (a.bus.getD 1 0) (a.bus.getD 2 0) 0 hb
  have hvalid : (c2Shape deployment.shape c2).Valid := by
    rw [c2_layout_vars P hD hc2 hlm hlb hh]; exact c2Vars_valid hD
  obtain ⟨c2c, hc2c⟩ := commit_some_id hvalid g (c2Vector deployment.shape c2)
  exact ⟨⟨a, point, slices, cF, hrun, c2, hc2, c2c, hc2c, _, _, _, rfl⟩, rfl⟩

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.stagesA_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.stagesA_of

/-- info: 'Pi1.Complete.Glue.stages_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.stages_of

/-- info: 'Pi1.Complete.Glue.c2_layout_vars' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.c2_layout_vars
