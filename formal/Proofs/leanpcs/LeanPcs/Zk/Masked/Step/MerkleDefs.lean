module

public import LeanPcs.Zk.Masked.Hybrids
public import LeanPcs.Zk.Step.M2Defs
public import LeanPcs.Zk.Shapes
public import LeanPcs.Zk.Step.MerkleDefs

/-!
# The Merkle-lazy step: its bad events and its parts

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.MerkleDefs`'s, which this module imports.

`rom_close_lazy_of`: the Merkle-lazy step `RomCloseLazy` from three parts, each a statement here.

* `MerkleUntilBad`: hybrid `H1` (`romWorld`) and the Merkle-lazy world on the honest table are one
  run until `H` is asked at the bytes of a planted leaf that is not opened (`M1`) or two planted
  leaves have the same bytes (`M2`), events of the log of `lazyWorldLogged`.
* `M1Le`, `M2Le`: the two events are rare.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **The Merkle-lazy world on the honest table with its log**: the bit, and the events in
order. -/
noncomputable def lazyWorldLogged (env : Environment L) :
    ProbComp (Bool × List LazyEvent) :=
  (fun r ↦ (r.1, r.2.2)) <$>
    ((simulateQ (lazyImpl loggedBase) (lazyGame (realPick L) env)).run'
      (Common.SimState.init Common.KState320.zero)).run (∅, [])

variable (L) in
/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
def MerkleUntilBad : Prop :=
  ∀ env : Environment L,
    Pr{let b ← romWorldE env}[b = true] ≤
        Pr{let b ← lazyWorld (realPick L) env}[b = true] +
          Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2] ∧
      Pr{let b ← lazyWorld (realPick L) env}[b = true] ≤
        Pr{let b ← romWorldE env}[b = true] +
          Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2]

variable (L) in
/-- **`M1` is rare.** -/
def M1Le : Prop :=
  ∀ (env : Environment L) (Q : Nat), env.CallsAtMost Q →
    Pr{let z ← lazyWorldLogged env}[M1 z.2] ≤ ENNReal.ofReal (m1Error L Q)

variable (L) in
/-- **`M2` is rare.** -/
def M2Le : Prop :=
  ∀ env : Environment L,
    Pr{let z ← lazyWorldLogged env}[M2 z.2] ≤ ENNReal.ofReal m2Error

/-- **The Merkle-lazy step from its parts.** -/
theorem rom_close_lazy_of (huntil : MerkleUntilBad L) (hm1 : M1Le L) (hm2 : M2Le L) :
    RomCloseLazy L := by
  intro env Q hD
  have hbad : Pr{let z ← lazyWorldLogged env}[M1 z.2 ∨ M2 z.2] ≤
      ENNReal.ofReal (lazyError L Q) := by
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
