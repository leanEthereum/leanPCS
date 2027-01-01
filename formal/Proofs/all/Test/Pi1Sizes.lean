module

public import Pi1.Proof.SetupSizes

/-!
# A guard of `Pi1.Statement.Counts.setup_fits`

A circuit with only the public cells of a bytecode of `2^23` words, the deployed size, has the counts that π1's setup
takes, so the hypotheses of `setup_fits` hold together at the deployed bytecode. The counts reject the same circuit at
another bytecode size.
-/

@[expose] public section

namespace Test.Pi1Sizes

open Spec.Pi1 Pi1.Statement
open Spec.VerifierCircuit (Circuit)

/-- The four cells of the input and the three limbs of the `23` coordinates and of the value. -/
def publicCircuit : Circuit :=
  { cells := 76, ports := (List.range 76).toArray }

theorem publicCircuit_counts : Counts publicCircuit 23 where
  ports := by decide +kernel
  shuffles := by simp [publicCircuit]
  wellFormed := ⟨by decide +kernel, by simp [publicCircuit], by decide +kernel⟩
  calls := by decide +kernel
  gates := by decide +kernel
  records := by decide +kernel
  packed := by decide +kernel
  constants := by decide +kernel

/-- **The hypotheses of `setup_fits` hold together** at the deployed bytecode of `2^23` words. -/
theorem guard (root : Spec.Bytes) : ∃ s, Setup.new publicCircuit (List.replicate (2 ^ 23) 0) [] root = some s ∧
    SetupFits s ∧ SizesFit s [] ∧ GameSizes s ∧ 16 ≤ s.layout.stacks.getD f 0 :=
  publicCircuit_counts.setup_fits List.length_replicate (by norm_num) (by simp) root

/-- The counts reject the circuit at a bytecode of `2^22` words, which has three fewer public cells. -/
theorem rejects : ¬ Counts publicCircuit 22 := fun h ↦ absurd h.ports (by decide +kernel)

end Test.Pi1Sizes

end
