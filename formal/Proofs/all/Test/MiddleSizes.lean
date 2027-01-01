module

public import Middle.Proof.SetupSizes

/-!
# A guard of `Middle.Statement.Counts.setup_fits`

A circuit with only the public cells of a bytecode of `2^22` words, the deployed size, has the counts that M's setup
takes, so the hypotheses of `setup_fits` hold together at the deployed bytecode. The counts reject the same circuit at
another bytecode size.
-/

open LeanPCS

@[expose] public section

namespace Test.MiddleSizes

open Spec.Middle Middle.Statement
open LeanPCS.Spec.VerifierCircuit (Circuit)

/-- The four cells of the input and the three limbs of the `22` coordinates and of the value. -/
def publicCircuit : Circuit :=
  { cells := 73, ports := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
    25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72] }

theorem publicCircuit_counts : Counts publicCircuit 22 where
  ports := by decide +kernel
  shuffles := by simp [publicCircuit]
  wellFormed := ⟨by decide +kernel, by simp [publicCircuit], by decide +kernel⟩
  calls := by decide +kernel
  gates := by decide +kernel
  records := by decide +kernel
  packed := by decide +kernel
  constants := by decide +kernel

/-- **The hypotheses of `setup_fits` hold together** at the deployed bytecode of `2^22` words. -/
theorem guard (root : Spec.Bytes) : ∃ s, Setup.new publicCircuit (List.replicate (2 ^ 22) 0) [] root = some s ∧
    SetupFits s ∧ SizesFit s [] ∧ GameSizes s ∧ 16 ≤ s.layout.stacks.getD f 0 :=
  publicCircuit_counts.setup_fits List.length_replicate (by norm_num) (by simp) root

/-- The counts reject the circuit at a bytecode of `2^23` words, which has three more public cells. -/
theorem rejects : ¬ Counts publicCircuit 23 := fun h ↦ absurd h.ports (by decide +kernel)

end Test.MiddleSizes

end
