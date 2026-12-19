-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from this repository's `formal/EndToEnd/Soundness/PcsF1.lean` (`StackRel`) to v5c's witness table.
import Soundness5.Extractor
import Kc5Circuit.Deployed
import Kc5.Protocol
import WhirBridge.Pcs

/-!
# What a satisfying first message must spell (v5c)

The extractor (`PcsQuotient5.secretOfStack5`) reads a candidate stack (`2^26` words) as `W`: its data at
`h = 1, a = 0` are `ũ`'s and `ṽ`'s novel-basis coefficients, `Domain.values` takes them to the cells, and the input
rows' `V` cells are the secret's bits. **`StackRel5 P readW`**: a stack whose read first message (`readW`, `W`'s
column read as `formal/Kc5`'s `(ũ, ṽ)`) satisfies `Kc5`'s relation for the statement's pinned values
(`Kc5Deployed.stmtOf`) spells a secret of the statement.
-/

namespace Soundness5

attribute [local irreducible] PcsQuotient.membership
set_option linter.deprecated false

open LeanVM.Parameters LeanVM.Protocol WhirBridge WhirBridge.Pcs

/-- **A satisfying first message spells a secret** (v5c). -/
def StackRel5 (P : V5zCore.Kc5.Params K) (readW : Column 26 → Kc5.Msg₁ P) : Prop :=
  ∀ (stmt : PcsQuotient.Statement) (st : Vector K (2 ^ 26)),
    P.Sat (Kc5Deployed.stmtOf stmt) (Kc5.cells P (readW ⟨st⟩).1) →
      PcsQuotient.Relation stmt (PcsQuotient5.secretOfStack5 PcsBridge5.halfCircuit22 st)

theorem ofK_eq_one_iff' (a : K) : ofK a = 1 ↔ a = 1 := by
  rw [← (algebraMap K E).map_one]
  exact (algebraMap K E).injective.eq_iff

theorem size_cellsOfW5 (a : Array K) : (PcsBridge5.cellsOfW5 a).size = 2 ^ 24 := by
  simp [PcsBridge5.cellsOfW5]

theorem idx_cellE_symm (c : ℕ) (hc : c < 2 ^ 24) : Kc5Deployed.idx (Kc5Deployed.cellE.symm ⟨c, hc⟩) = c := by
  unfold Kc5Deployed.idx
  rw [Equiv.apply_symm_apply]

/-- v5c's circuit keeps the inputs (generic in the circuit, so that no kernel check unfolds the membership circuit). -/
theorem inputs_circuitV5c (c : PcsQuotient.Circuit) : (PcsQuotient5.circuitV5c c).inputs = c.inputs := rfl

/-- **At the deployed instance, a reading of `W` whose cells are `cellsOfW5`'s satisfies `StackRel5`**
(`Kc5Deployed.relation_of_sat_deployed5`, the input bits being the same reads of the same cells). -/
theorem stackRel5_of_cells (readW : Column 26 → Kc5.Msg₁ Kc5Deployed.deployedParams5)
    (hcells : ∀ (q : Column 26) (c : V5zCore.Kc5.Cell Kc5Deployed.R5),
      Kc5.cells Kc5Deployed.deployedParams5 (readW q).1 c =
        (PcsBridge5.cellsOfW5 q.values.toArray).getD (Kc5Deployed.idx c) 0) :
    StackRel5 Kc5Deployed.deployedParams5 readW := by
  intro stmt st h
  have hr := Kc5Deployed.relation_of_sat_deployed5 stmt _ h
  have hin : PcsBridge5.halfCircuit22.circuit.inputs = (PcsQuotient.membership 22).inputs :=
    inputs_circuitV5c _
  have e : PcsQuotient5.inputBitsOfStack5 PcsBridge5.halfCircuit22 st =
      Kc5Deployed.inputBits (Kc5.cells Kc5Deployed.deployedParams5 (readW ⟨st⟩).1) := by
    unfold PcsQuotient5.inputBitsOfStack5 Kc5Deployed.inputBits
    rw [hin]
    refine List.map_congr_left fun r _ => ?_
    by_cases hc : 4 * r + 3 < 4 * 2 ^ 22
    · have hc' : 4 * r + 3 < 2 ^ 24 := by omega
      have hw : Kc5Deployed.wIdx (Kc5.cells Kc5Deployed.deployedParams5 (readW ⟨st⟩).1) (4 * r + 3) =
          ofK ((PcsBridge5.cellsOfW5 st.toArray).getD (4 * r + 3) 0) := by
        unfold Kc5Deployed.wIdx
        rw [dif_pos hc, hcells ⟨st⟩, idx_cellE_symm]
      rw [hw]
      simp only [ofK_eq_one_iff']
    · have hw : Kc5Deployed.wIdx (Kc5.cells Kc5Deployed.deployedParams5 (readW ⟨st⟩).1) (4 * r + 3) = 0 := by
        unfold Kc5Deployed.wIdx
        rw [dif_neg hc]
      have hv : (PcsBridge5.cellsOfW5 st.toArray).getD (4 * r + 3) 0 = 0 := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none]
        · rfl
        · rw [size_cellsOfW5]
          omega
      rw [hw, hv]
      simp
  unfold PcsQuotient5.secretOfStack5
  rw [e]
  exact hr

end Soundness5
