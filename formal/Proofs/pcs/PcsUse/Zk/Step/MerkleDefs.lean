module

public import PcsUse.Zk.Hybrids
public import LeanVM.Pcs.Zk.Step.M2Planted
public import LeanVM.Pcs.Zk.Step.MerkleDefs

/-!
# The Merkle-lazy step: its bad events and its parts

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/MerkleDefs.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`rom_close_lazy_of`: the Merkle-lazy step `RomCloseLazy` from three parts, each a statement here.

* `MerkleUntilBad`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest table are one
  run until `H` is asked at the bytes of a planted leaf that is not opened (`M1`) or two planted
  leaves have the same bytes (`M2`), events of the log of `lazyWorldLogged`.
* `M1Le`, `M2Le`: the two events are rare.
-/

@[expose] public section

-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **The Merkle-lazy world on the honest table with its log**: the bit, and the events in
order. -/
noncomputable def lazyWorldLogged (env : Environment) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame false realPick env)).run'
      (Common.SimState.init Common.KState320.zero)).run (∅, [])

/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
def MerkleUntilBad : Prop :=
  ∀ env : Environment,
    Pr{let b ← romWorldE env}[b = true] ≤
        Pr{let b ← lazyWorld false realPick env}[b = true] +
          Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2] ∧
      Pr{let b ← lazyWorld false realPick env}[b = true] ≤
        Pr{let b ← romWorldE env}[b = true] +
          Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2]

/-- **`M1` is rare.** -/
def M1Le : Prop :=
  ∀ (env : Environment) (Q : Nat), env.CallsAtMost Q →
    Pr{let z ← lazyWorldLogged env}[M1 z.2] ≤ ENNReal.ofReal (m1Error Q)

/-- **`M2` is rare.** -/
def M2Le : Prop :=
  ∀ env : Environment,
    Pr{let z ← lazyWorldLogged env}[M2 z.2] ≤ ENNReal.ofReal m2Error

/-- **The Merkle-lazy step from its parts.** -/
theorem rom_close_lazy_of (huntil : MerkleUntilBad) (hm1 : M1Le) (hm2 : M2Le) :
    RomCloseLazy := by
  intro env Q hD
  have hbad : Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2] ≤
      ENNReal.ofReal (lazyError Q) := by
    refine (prEvent_or_le _ _ _).trans ?_
    refine (add_le_add (hm1 env Q hD) (hm2 env)).trans ?_
    rw [← ENNReal.ofReal_add
      (Rat.cast_nonneg.mpr (m1Error_nonneg Q))
      (by unfold m2Error; positivity)]
    exact ENNReal.ofReal_le_ofReal (by unfold lazyError; push_cast; exact le_rfl)
  obtain ⟨h1, h2⟩ := huntil env
  exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

end LeanPcs.Zk.Masked

end
