module

public import LeanPcs.Zk.Masked.Step.RunIdealAnnounce
public import LeanPcs.Zk.Masked.Step.MerkleWalk
public import LeanPcs.Zk.Step.RunIdealSeed
import LeanPcs.Zk.Masked.Step.RunIdealPlant
import LeanPcs.Zk.Step.RunIdealInv

/-!
# The run against the ideal opening: the fresh start of an opening

An opening starts from a seed that the simulator holds, the answer to a seed-like edge
(`SeedAt`). With the invariant of the simulator, every input of `π` with the seed's last nine
lanes and a scalar that no edge has in its lanes `4` to `6` is new and answered by `F`: the
opening starts fresh at that scalar (`freshStart_of_seedAt`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanPcs.Field LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Protocol.Verifier LeanVM.Protocol
open OracleComp OracleSpec


open LeanPcs.Zk.Seed

/-! ## The fresh start -/

/-- **An opening starts fresh from a seed the simulator holds**, with the invariant of the
simulator: at every scalar that no edge has in the lanes `4` to `6` of its input. -/
theorem freshStart_of_seedAt {s : RomSim} {c : RomCache} {seed : KeccakState}
    (hinv : SimInv s c) (hseed : SeedAt s seed) :
    ∀ g, (∀ e ∈ s.edges, secondOf e.1 ≠ g) → FreshStartAt s c seed g := by
  obtain ⟨h1, h2, -, -⟩ := hinv
  obtain ⟨xs, hxs, hes⟩ := hseed
  generalize hy : state320Equiv seed = y at hes
  obtain rfl : seed = state320Equiv.symm y := by rw [← hy, Equiv.symm_apply_apply]
  intro g hg x hlanes hsecond
  have hnone : Common.forwardLookup s.edges x = none := by
    cases hl : Common.forwardLookup s.edges x with
    | none => rfl
    | some y' => exact absurd hsecond (hg (x, y') (mem_of_forwardLookup _ _ _ hl))
  have hxy : x.2 = y.2 ∧ x.1.2[95] = y.1.2[95] := by
    have h := state320_keep (state320Equiv.symm x) (state320Equiv.symm y) (keep_of_lanes hlanes)
    rwa [state320Equiv.apply_symm_apply, state320Equiv.apply_symm_apply] at h
  have hkey : simKey s x = .inr x := simKey_of_lastByte fun r hr hcap ↦ by
    have h3 : lastRate r.1 = lastRate y := h2 xs y hes (Or.inr hxs) r hr (hcap.trans hxy.1)
    exact (lastByte_of_lastRate h3).symm.trans hxy.2.symm
  refine ⟨hnone, hkey, ?_⟩
  by_contra hne
  exact h1 x hne hnone

end LeanPcs.Zk.Masked

end
