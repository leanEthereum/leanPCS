-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Inst.Parts
import Pi1.Sound.Code.ValuesCount
public import Pi1.Sound.Link.Cost
import Pi1.Sound.Code.Link
import Pi1.Sound.Link.Shapes
public import Pi1.Sound.Code.Program
import Pi1.Basic

/-!
# π1's verifier's calls at the reference shapes

`roundsCost` of π1-rec4's rounds at the reference shapes, its rounds' lengths evaluated (`batchVars_*`,
`valuesCount_eq`): at most `2^8` (`roundsCost_le`); so π1's verifier makes at most `2^8 + 2` calls
(`verifierCost`: the contract's IV, the seed, the rounds' draws).
-/

@[expose] public section

namespace Pi1.Sound.Inst

open Spec Spec.Pi1 LeanVM.Parameters UniSound Pi1.Sound.Code Pi1.Sound.Link Security.Pi1

/-- `rounds` at batch variables `b`: round `0`, Flock's, `C2`'s, the values' and the batch's. -/
theorem rounds_eq (S : Shape) (b : ℕ) (hb : batchVars S = b) :
    rounds S = [⟨true, S.heights.length + 1, 3⟩] ++ flockRounds S ++ [⟨true, Spec.Pi1.kBits + 1, 4⟩,
      ⟨false, 118, 3⟩] ++ batchRounds b := by
  rw [rounds, valuesCount_eq, hb]

/-- At the reference shapes π1-rec4's rounds cost at most `2^8` calls. -/
theorem roundsCost_le : ∀ shape ∈ shapes, ∀ pw, roundsCost (layout shape) 0 (prog shape pw).rounds ≤ 2 ^ 8 := by
  intro shape hs pw
  rw [prog_rounds]
  rcases shape_cases hs with rfl | rfl
  · rw [rounds_eq _ _ batchVars_reference]
    decide +kernel
  · rw [rounds_eq _ _ batchVars_bench8]
    decide +kernel

/-- **π1's verifier makes at most `2^8 + 2` calls**, at the reference shapes and the deployed program IV, on public
inputs of 32 bytes. -/
theorem verifierCost : VerifierCost (2 ^ 8 + 2) :=
  verifierCost_of prog layout (fun shape hs pw ↦ reduce_obsEq shape hs pw)
    (fun shape _ pw ↦ by rw [prog_rounds]; exact layout_fits shape) (fun _ hs ↦ heights_length hs) roundsCost_le

end Pi1.Sound.Inst

end

/-- info: 'Pi1.Sound.Inst.verifierCost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Sound.Inst.verifierCost
