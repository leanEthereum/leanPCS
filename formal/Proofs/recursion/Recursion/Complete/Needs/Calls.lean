module

public import Recursion.Complete.Needs.Never
public import PcsUse.Cost

/-!
# The honest commitments' and openings' calls

leanPCS's honest commitment of a shape of `16 … 32` variables at leanPCS's rate makes at most `2^30` calls of `π`
(`commitCost`, `PcsUse.commit_cost'`: `5 · 2^27 + 32` at `2^32` words), and its honest opening of a shape of `16 … 28`
variables at most `2^31` (`openCost`, `PcsUse.prove_cost'`: about `2^31` at `2^28` words, the grinds' searches nearly all
of them), each table evaluated (`costs_le`). The recursion's shapes: π1's setup (`2^23` words at both deployments),
π2's `W` and setup (`2^m` words) and `Q` (`2^(m+4)`), `16 ≤ m ≤ 24` (`Pi2.Sound.Facts`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open Pi2.Sound (quotientShape)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-- A commitment's calls: at most `2^30`. -/
abbrev commitMax : ℕ := 2 ^ 30

/-- An opening's calls: at most `2^31`. -/
abbrev openMax : ℕ := 2 ^ 31

set_option maxRecDepth 100000 in
/-- **The tables of the two counts**, evaluated: `commitCost` up to `32` variables, `openCost` up to `28`. -/
theorem costs_le :
    (List.range 17).all (fun k ↦ decide (commitCost ⟨16 + k, Frame.logInvRate⟩ ≤ commitMax)) = true ∧
      (List.range 13).all (fun k ↦ decide (openCost LeanVM.Prover.grindTries ⟨16 + k, Frame.logInvRate⟩ ≤ openMax))
        = true := by
  decide +kernel

theorem commitCost_le {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) : commitCost ⟨n, Frame.logInvRate⟩ ≤ commitMax := by
  have h := List.all_eq_true.mp costs_le.1 (n - 16) (List.mem_range.mpr (by omega))
  rw [show 16 + (n - 16) = n by omega] at h
  exact of_decide_eq_true h

theorem openCost_le {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 28) :
    openCost LeanVM.Prover.grindTries ⟨n, Frame.logInvRate⟩ ≤ openMax := by
  have h := List.all_eq_true.mp costs_le.2 (n - 16) (List.mem_range.mpr (by omega))
  rw [show 16 + (n - 16) = n by omega] at h
  exact of_decide_eq_true h

/-- **An honest commitment** of a valid shape at leanPCS's rate makes at most `2^30` calls. -/
theorem commit_costM {shape : LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Frame.logInvRate)
    (w : Vector K (2 ^ shape.n)) :
    (LeanPcs.Prover.commit Rpm.queryPermutation shape w).QueryCostAtMost Rpm.permutationCallCost commitMax := by
  obtain ⟨n, r⟩ := shape
  dsimp only at hr
  subst hr
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ w) (commitCost_le hv.1 hv.2.1)

/-- **An honest opening** of a shape of at most `28` variables at leanPCS's rate makes at most `2^31` calls. -/
theorem prove_costM {shape : LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Frame.logInvRate)
    (h28 : shape.n ≤ 28) (c : LeanPcs.Prover.Committed shape) (z : Vector E shape.n) :
    (LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax := by
  obtain ⟨n, r⟩ := shape
  dsimp only at hr h28
  subst hr
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hv c z) (openCost_le hv.1 h28)

/-- **An honest commitment recorded**, of a valid shape at leanPCS's rate: at most `2^30` calls. -/
theorem honestCommitment_costM {shape : LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Frame.logInvRate)
    (words : Vector K (2 ^ shape.n)) :
    (Security.Frame.honestCommitment shape words).QueryCostAtMost Rpm.permutationCallCost commitMax :=
  PcsUse.queryCostAtMost_recorded (by
    rw [map_eq_bind_pure_comp]
    exact PcsUse.queryCostAtMost_mono _ (PcsUse.queryCostAtMost_bind _ (b := 0) (commit_costM hv hr words)
      (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega))

/-- **π2's shapes at a deployment's instance**: `W`'s, `Q`'s (at most `28` variables) and the setup's. -/
theorem pi2Shapes_n {inst : Instance} (h : Pi2.Sound.Facts inst) :
    inst.circuit.witnessShape.n ≤ 28 ∧ (quotientShape inst.circuit).n ≤ 28 ∧ inst.circuit.setupShape.n ≤ 28 := by
  have h1 := h.logN_ge
  have h2 := h.logN_le
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Circuit.witnessShape, Circuit.setupShape, stackVars, minLogStack] <;>
    omega

section Tables

variable {inst : Instance} (h : Pi2.Sound.Facts inst)
include h

/-- `W`'s commitment. -/
theorem commitW_cost (w : Vector K (2 ^ inst.circuit.witnessShape.n)) :
    (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).1 rfl w

/-- `Q`'s commitment. -/
theorem commitQ_cost (w : Vector K (2 ^ (quotientShape inst.circuit).n)) :
    (LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape inst.circuit) w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).2.1 rfl w

/-- The setup's commitment (made again by the prover). -/
theorem commitS_cost (w : Vector K (2 ^ inst.circuit.setupShape.n)) :
    (LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).2.2 rfl w

/-- `W`'s opening. -/
theorem proveW_cost (c : LeanPcs.Prover.Committed inst.circuit.witnessShape) (z : Vector E _) :
    (LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).1 rfl (pi2Shapes_n h).1 c z

/-- `Q`'s opening. -/
theorem proveQ_cost (c : LeanPcs.Prover.Committed (quotientShape inst.circuit)) (z : Vector E _) :
    (LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).2.1 rfl (pi2Shapes_n h).2.1 c z

/-- The setup's opening. -/
theorem proveS_cost (c : LeanPcs.Prover.Committed inst.circuit.setupShape) (z : Vector E _) :
    (LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).2.2 rfl (pi2Shapes_n h).2.2 c z

end Tables

end Recursion.Complete

end

/-- info: 'Recursion.Complete.costs_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms Recursion.Complete.costs_le

/-- info: 'Recursion.Complete.commit_costM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.commit_costM

/-- info: 'Recursion.Complete.prove_costM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.prove_costM
