module

public import PcsUse.Cost
public import Chain.Complete.End
public import Chain.Complete.Accept
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import Base.Ntt.Novel
public import PcsUse.Chain
public import PcsUse.Honest
import Base.Facts

/-!
# The honest commitments' and openings' calls

leanPCS's honest commitment of a shape of `16 … 32` variables at leanPCS's rate makes at most `2^30` calls of `π`
(`commitCost`, `PcsUse.commit_cost'`: `5 · 2^27 + 32` at `2^32` words), and its honest opening of a shape of `16 … 28`
variables at most `2^31` (`openCost`, `PcsUse.prove_cost'`: about `2^31` at `2^28` words, the grinds' searches nearly
all of them), each table evaluated (`costs_le`). π2's shapes: `W` and setup (`2^m` words) and `Q` (`2^(m+4)`),
`16 ≤ m ≤ 24` (`Pi2.Sound.Facts`, `pi2Shapes_valid`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

open Spec Spec.Pi2 Spec.Field
open Pi2.Sound (quotientShape)
open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-- **π2's shapes at a deployment's instance are valid** (`Pi2.Sound.Facts`: `16 ≤ log N ≤ 24`). -/
theorem pi2Shapes_valid {inst : Instance} (h : Pi2.Sound.Facts inst) :
    inst.circuit.witnessShape.Valid ∧ (quotientShape inst.circuit).Valid ∧ inst.circuit.setupShape.Valid := by
  have h1 := h.logN_ge
  have h2 := h.logN_le
  refine ⟨shape_valid ?_ ?_, shape_valid ?_ ?_, shape_valid ?_ ?_⟩ <;>
    simp only [stackVars, minLogStack] <;> omega

/-- A commitment's calls: at most `2^30`. -/
abbrev commitMax : ℕ := 2 ^ 30

/-- An opening's calls: at most `2^31`. -/
abbrev openMax : ℕ := 2 ^ 31

/-- **The tables of the two counts**, evaluated: `commitCost` up to `32` variables, `openCost` up to `28`. -/
theorem costs_le :
    (List.range 17).all (fun k ↦ decide (commitCost ⟨16 + k, Frame.logInvRate⟩ ≤ commitMax)) = true ∧
      (List.range 13).all (fun k ↦ decide (openCost Spec.Prover.grindTries ⟨16 + k, Frame.logInvRate⟩ ≤ openMax))
        = true := by
  decide +kernel

theorem commitCost_le {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) : commitCost ⟨n, Frame.logInvRate⟩ ≤ commitMax := by
  have h := List.all_eq_true.mp costs_le.1 (n - 16) (List.mem_range.mpr (by omega))
  rw [show 16 + (n - 16) = n by omega] at h
  exact of_decide_eq_true h

theorem openCost_le {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 28) :
    openCost Spec.Prover.grindTries ⟨n, Frame.logInvRate⟩ ≤ openMax := by
  have h := List.all_eq_true.mp costs_le.2 (n - 16) (List.mem_range.mpr (by omega))
  rw [show 16 + (n - 16) = n by omega] at h
  exact of_decide_eq_true h

/-- **The table of the openings of `29 … 32` variables**, evaluated. -/
theorem openCosts_wide :
    (List.range 4).all (fun k ↦ decide (openCost Spec.Prover.grindTries ⟨29 + k, Frame.logInvRate⟩ ≤ 2 ^ 32)) =
      true := by
  decide +kernel

/-- **An honest opening** of a shape of `16 … 32` variables at leanPCS's rate makes at most `2^32` calls. -/
theorem openCost_le_wide {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) :
    openCost Spec.Prover.grindTries ⟨n, Frame.logInvRate⟩ ≤ 2 ^ 32 := by
  rcases Nat.lt_or_ge n 29 with h | h
  · exact (openCost_le h1 (by omega)).trans (by norm_num)
  · have hk := List.all_eq_true.mp openCosts_wide (n - 29) (List.mem_range.mpr (by omega))
    rw [show 29 + (n - 29) = n by omega] at hk
    exact of_decide_eq_true hk

/-- **An honest commitment** of a valid shape at leanPCS's rate makes at most `2^30` calls. -/
theorem commit_costM {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Frame.logInvRate)
    (w : Vector K (2 ^ shape.n)) :
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation shape w).QueryCostAtMost Rpm.permutationCallCost commitMax := by
  obtain ⟨n, r⟩ := shape
  dsimp only at hr
  subst hr
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.commit_cost' _ w) (commitCost_le hv.1 hv.2.1)

/-- **An honest opening** of a shape of at most `28` variables at leanPCS's rate makes at most `2^31` calls. -/
theorem prove_costM {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate = Frame.logInvRate)
    (h28 : shape.n ≤ 28) (c : Spec.LeanPcs.Prover.Committed shape) (z : Vector E shape.n) :
    (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax := by
  obtain ⟨n, r⟩ := shape
  dsimp only at hr h28
  subst hr
  exact PcsUse.queryCostAtMost_mono _ (PcsUse.prove_cost' hv c z) (openCost_le hv.1 h28)

/-- **An honest commitment recorded**, of a valid shape at leanPCS's rate: at most `2^30` calls. -/
theorem honestCommitment_costM {shape : Spec.LeanPcs.Shape} (hv : shape.Valid) (hr : shape.logInvRate =
    Frame.logInvRate)
    (words : Vector K (2 ^ shape.n)) :
    (Security.Frame.honestCommitment shape words).QueryCostAtMost Rpm.permutationCallCost commitMax :=
  PcsUse.queryCostAtMost_recorded (by
    rw [map_eq_bind_pure_comp]
    exact PcsUse.queryCostAtMost_mono _ (LeanPcs.Complete.free_bind _ (b := 0) (commit_costM hv hr words)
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
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.witnessShape w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).1 rfl w

/-- `Q`'s commitment. -/
theorem commitQ_cost (w : Vector K (2 ^ (quotientShape inst.circuit).n)) :
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation (quotientShape inst.circuit) w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).2.1 rfl w

/-- The setup's commitment (made again by the prover). -/
theorem commitS_cost (w : Vector K (2 ^ inst.circuit.setupShape.n)) :
    (Spec.LeanPcs.Prover.commit Rpm.queryPermutation inst.circuit.setupShape w).QueryCostAtMost
      Rpm.permutationCallCost commitMax := commit_costM (pi2Shapes_valid h).2.2 rfl w

/-- `W`'s opening. -/
theorem proveW_cost (c : Spec.LeanPcs.Prover.Committed inst.circuit.witnessShape) (z : Vector E _) :
    (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).1 rfl (pi2Shapes_n h).1 c z

/-- `Q`'s opening. -/
theorem proveQ_cost (c : Spec.LeanPcs.Prover.Committed (quotientShape inst.circuit)) (z : Vector E _) :
    (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).2.1 rfl (pi2Shapes_n h).2.1 c z

/-- The setup's opening. -/
theorem proveS_cost (c : Spec.LeanPcs.Prover.Committed inst.circuit.setupShape) (z : Vector E _) :
    (Spec.LeanPcs.Prover.prove Rpm.queryPermutation c z).QueryCostAtMost Rpm.permutationCallCost openMax :=
  prove_costM (pi2Shapes_valid h).2.2 rfl (pi2Shapes_n h).2.2 c z

end Tables

end Chain.Complete

end
