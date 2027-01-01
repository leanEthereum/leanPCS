module

public import Pi1.Proof.WitnessShuffle

/-!
# The cells' witness

**`witnessSound`**. A setup of the circuit is made of its parts (`setup_new`), so the hypotheses of `WitnessSound` give
`Tables`. The witness `witnessOf` then has the cells' words, and the gates, the permutations, the shuffles, the pins
and the ports hold on it.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem witnessSound : WitnessSound := by
  intro c bytecode shape root s hwf hnew W ports σ hports S hfixed hlayout hcopy hgate hlanes hkeccak
  obtain ⟨h1, h2, h3, hs⟩ := setup_new c bytecode hnew
  have hroot : s.layout.fixed = root := by rw [hs]; rfl
  have heq : s.layout = layoutOf c bytecode s.layout.fixed := by rw [hroot, hs]; rfl
  have hpacks : s.layout.packs = packsOf c := by
    rw [heq]
    unfold layoutOf
    dsimp only
  have h : Tables c bytecode s.layout W ports σ :=
    { layoutEq := heq, wellFormed := hwf, bytecodeSize := h1, portsSize := h2, shufflesEqual := h3,
      portsLength := hports, fixedWords := by rw [hs] at hfixed; exact hfixed, copyLayout := hlayout,
      copyHolds := hcopy, gateHolds := hgate, lanesHold := hlanes, keccakHolds := hpacks ▸ hkeccak }
  refine ⟨witnessOf c s.layout W ports, Array.size_ofFn, fun i hi ↦ ?_, gates_hold h, permutations_hold h,
    shuffles_hold h, pins_hold h, ports_hold h⟩
  rw [witnessOf, Array.size_ofFn]
  exact hwf.1 i hi

end Pi1.Proof

end
