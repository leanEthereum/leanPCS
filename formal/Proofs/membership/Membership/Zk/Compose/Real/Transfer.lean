-- New here: leanPCS's transfer of its tree hash for any game of the transfer's oracles (after leanPCS's
-- `real_close_rom`, `Proofs/leanpcs/LeanPcs/Zk/Masked/Stop/Real.lean`).
module

public import Membership.Zk.Compose.Real.Honest

/-!
# The transfer of leanPCS's hash, for any game

A game of the transfer's oracles (`ZSpec`: coins, SHAKE256-320 a call of `H`, `π`, `π⁻¹`) runs in the
random-permutation model with SHAKE256-320 the sponge over the permutation (`simulateQ toModel`), or in the two-oracle
random-oracle model of the Merkle-lazy games (`runRom (simulateQ (lazyImpl plainBase) (embedZ X))`), where `H` is a
random oracle and the indifferentiability simulator answers `π`, `π⁻¹`.

* `realSide_eq`: the first is `LeanPcs.Common`'s real game of the two-oracle transfer (`zkGame_evalDistEq`'s argument);
* `romSide_eq`: the second is its random-oracle game (`romWorld_eq`'s);
* **`transferZ`**: for a game of at most `q` permutation calls (`zCost`: a call of SHAKE256-320 counted by the blocks
  of its padded input), the two output `true` with probabilities within `q² / 2^508`, both ways
  (`LeanPcs.Common.transfer2_320`).
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.Field Spec.LeanIsa
open LeanPcs LeanPcs.Zk.Masked
open LeanPcs.Zk (D2Spec HFSpec ZSpec cost_advEmbed cost_simulateQ cost_toRSpec embedZ lazyImpl plainBase realGame2_eq
    relabel runRom simulateQ_embedZ_run toModel toRSpec zCost)
open scoped ENNReal

variable {α : Type}

/-- **The transfer game of a game**: nothing before, the game read on bytes as the adversary, nothing after. -/
def transferGame (X : OracleComp ZSpec α) : OracleComp D2Spec α :=
  Common.rpmGame2 (pure ()) (fun _ ↦ simulateQ toRSpec X) (fun _ a ↦ pure a)

/-- **The game in the random-permutation model is the transfer's real game**, in distribution. -/
theorem realSide_eq (X : OracleComp ZSpec α) :
    Common.runWithRandomPermutation (simulateQ toModel X) =ᵈ
      Common.realGame2 Common.padding320 Common.KState320.zero (transferGame X) := by
  have _ : ZkLayout := Membership.Zk.W.wZkLayout
  rw [Common.runWithRandomPermutation, realGame2_eq, transferGame, Common.rpmGame2,
    ← QueryImpl.simulateQ_compose]
  simp only [simulateQ_pure, pure_bind, bind_pure, ← QueryImpl.simulateQ_compose]
  have h := (relabel X []).map Prod.fst
  rw [show LeanPcs.Protocol.Rpm.logMap state320Equiv.symm [] = [] from rfl] at h
  simp only [Functor.map_map] at h
  simpa [StateT.run'_eq] using h.symm

/-- **The transfer's random-oracle game is the game in the Merkle-lazy games' model.** -/
theorem romSide_eq (X : OracleComp ZSpec α) :
    Common.romRun2 (simulateQ Common.hInF (pure ()) >>= fun x ↦
      Common.advS2 Common.padding320 Common.KState320.zero ((fun _ ↦ simulateQ toRSpec X) x) >>= fun a ↦
        (fun _ a ↦ (pure a : OracleComp HFSpec α)) x a) =
      runRom (simulateQ (lazyImpl plainBase) (embedZ X)) := by
  have _ : ZkLayout := Membership.Zk.W.wZkLayout
  simp only [simulateQ_pure, pure_bind, bind_pure, Common.romRun2, Common.advS2, runRom, StateT.run'_eq,
    simulateQ_map, simulateQ_embedZ_run]

/-- The transfer game of a game of at most `q` calls makes at most `q` calls of the two-oracle model. -/
theorem transferGame_cost {X : OracleComp ZSpec α} {q : Nat} (hX : Common.QueryCostAtMost X zCost q) :
    Common.QueryCostAtMost (transferGame X) (Common.queryCost2 (Dg := Common.DigestBytes320) Common.padding320)
      q := by
  have _ : ZkLayout := Membership.Zk.W.wZkLayout
  have hA := cost_simulateQ toRSpec zCost _ cost_toRSpec hX
  have hE := cost_simulateQ Common.advEmbed _ _ cost_advEmbed hA
  simpa [transferGame, Common.rpmGame2] using hE

/-- **The transfer of leanPCS's hash, for any game**: a game of the transfer's oracles of at most `q` permutation
calls outputs `true` in the random-permutation model and in the two-oracle random-oracle model with probabilities
within `q² / 2^508`, both ways. -/
theorem transferZ (X : OracleComp ZSpec Bool) {q : Nat} (hX : Common.QueryCostAtMost X zCost q) :
    Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel X)}[b = true] ≤
        Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ X))}[b = true] + (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (embedZ X))}[b = true] ≤
        Pr{let b ← Common.runWithRandomPermutation (simulateQ toModel X)}[b = true] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  obtain ⟨h1, h2⟩ := Common.transfer2_320 (pure ()) (fun _ ↦ simulateQ toRSpec X) (fun _ a ↦ pure a)
    (fun _ _ ↦ trivial) q (transferGame_cost hX) (· = true)
  rw [romSide_eq] at h1 h2
  rw [(realSide_eq X).prEvent_eq]
  exact ⟨h1, h2⟩

end Membership.Zk.Compose

end
