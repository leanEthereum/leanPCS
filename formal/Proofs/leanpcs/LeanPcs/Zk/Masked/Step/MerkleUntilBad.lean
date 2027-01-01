module

public import LeanPcs.Zk.Masked.Step.MerkleGame
public import VCVio.ProgramLogic.Relational.SimulateQ.Coupling

/-!
# `H1` and the Merkle-lazy world agree until a bad event

`merkleLazy_untilBad`: `romWorld` and the Merkle-lazy world on the honest table output `true`
with probabilities within that of the bad events `M1` or `M2` of the Merkle-lazy world's log.

The real game and the Merkle-lazy game are coupled (`Coupled.game`); the log does not change what
the Merkle-lazy world computes (`relTriple_runS_runL`).
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.KeccakHash
  LeanPcs.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec OracleComp.ProgramLogic.Relational
open scoped ENNReal

/-! ## The log is not read -/

section Erase

variable {α : Type}

/-- **The logged run is the real run with a log**: the two runs of a computation of the game,
from one cache, are coupled with the same value, state of the simulator and cache. -/
theorem relTriple_runS_runL (Y : OracleComp LSpec α) (σ : RomSim)
    (s : RomCache × List LazyEvent) :
    RelTriple (runS Y σ s.1) (runL Y σ s) fun z w ↦ z.1 = w.1 ∧ z.2 = w.2.1 := by
  induction Y using OracleComp.inductionOn generalizing σ s with
  | pure a =>
    rw [runS_pure, runL_pure]
    exact relTriple_pure_pure ⟨rfl, rfl⟩
  | query_bind t k ih =>
    rw [runS_bind, runL_bind]
    refine relTriple_bind (R := fun z w ↦ z.1 = w.1 ∧ z.2 = w.2.1) ?_ fun z w h ↦ ?_
    · rcases t with t | ⟨data, digest⟩ | leaves
      · show RelTriple (runS (liftM (LSpec.query (.inl t))) σ s.1)
          (runL (liftM (LSpec.query (.inl t))) σ s) _
        rw [runS_query_inl, runL_query_inl]
        exact relTriple_simulateQ_run _ _ (fun c s ↦ c = s.1) _ (fun t c s hcs ↦ by
          subst hcs
          rw [loggedBase_oracle_run]
          exact relTriple_map_right (relTriple_post_mono (relTriple_refl _) fun a b hab ↦ by
            cases hab; exact ⟨rfl, rfl⟩)) s.1 s rfl
      · show RelTriple (runS (lazyOps.program data digest) σ s.1)
          (runL (lazyOps.program data digest) σ s) _
        rw [runS_program, runL_program]
        exact relTriple_pure_pure ⟨rfl, rfl⟩
      · show RelTriple (runS (lazyOps.note leaves) σ s.1) (runL (lazyOps.note leaves) σ s) _
        rw [runS_note, runL_note]
        exact relTriple_pure_pure ⟨rfl, rfl⟩
    · obtain ⟨h1, h2⟩ := h
      rw [h1, h2]
      exact ih _ _ _

end Erase

/-! ## The step -/

/-- The empty caches are related. -/
theorem cacheRel_empty : CacheRel [] (∅ : RomCache) (∅, []) where
  other _ := rfl
  same _ _ := rfl
  hidden _ _ := rfl
  touched _ h := absurd rfl h
  opened before after data h := by simp at h

/-- **`H1` and the Merkle-lazy world on the honest table are one run until `M1` or `M2`.** -/
theorem merkleLazy_untilBad [ZkLayoutFacts L] : MerkleUntilBad L := by
  intro env
  set σ₀ : RomSim := Common.SimState.init Common.KState320.zero with hσ₀
  set R := realGameE env with hR
  set Lz := lazyWorldWith lazyOps (realPick L) env with hL
  have hrom : romWorldE env = (fun z ↦ z.1.1) <$> runS R σ₀ ∅ := by
    simp [romWorldE, runRom, runS, StateT.run'_eq, hσ₀, hR]
  have hhyb : lazyWorld (realPick L) env = (fun z ↦ z.1.1) <$> runS Lz σ₀ ∅ := by
    simp [lazyWorld, lazyGame, runRom, runS, StateT.run'_eq, hσ₀, hL]
  have hlog : lazyWorldLogged env =
      (fun w ↦ (w.1.1, w.2.2)) <$> runL Lz σ₀ (∅, []) := by
    simp [lazyWorldLogged, lazyGame, runL, StateT.run'_eq, hσ₀, hL]
  have hcoupled : RelTriple (runS R σ₀ ∅) (runL Lz σ₀ (∅, []))
      fun z w ↦ BadX [] w.2.2 ∨ (z.1.2 = w.1.2 ∧ z.1.1 = w.1.1) :=
    Coupled.game env σ₀ ∅ (∅, []) cacheRel_empty
  have herase : Pr{let z ← runS Lz σ₀ ∅}[z.1.1 = true] =
      Pr{let w ← runL Lz σ₀ (∅, [])}[w.1.1 = true] := by
    have h := relTriple_runS_runL Lz σ₀ (∅, [])
    refine le_antisymm (prEvent_le_of_relTriple h fun z w hzw hz ↦ by rw [← hzw.1]; exact hz)
      (prEvent_le_of_relTriple (relTriple_symm h) fun w z hzw hw ↦ by rw [hzw.1]; exact hw)
  rw [hrom, hhyb, hlog]
  simp only [prEvent_map]
  rw [herase]
  constructor
  · calc Pr{let z ← runS R σ₀ ∅}[z.1.1 = true]
        ≤ Pr{let w ← runL Lz σ₀ (∅, [])}[w.1.1 = true ∨ (M1 w.2.2 ∨ M2 w.2.2)] :=
          prEvent_le_of_relTriple hcoupled fun z w h hz ↦ by
            rcases h with hb | ⟨-, h⟩
            · exact Or.inr ((badX_nil _).mp hb)
            · exact Or.inl (h ▸ hz)
      _ ≤ _ := prEvent_or_le _ _ _
  · calc Pr{let w ← runL Lz σ₀ (∅, [])}[w.1.1 = true]
        ≤ Pr{let w ← runL Lz σ₀ (∅, [])}[M1 w.2.2 ∨ M2 w.2.2] +
            Pr{let w ← runL Lz σ₀ (∅, [])}[w.1.1 = true ∧ ¬ (M1 w.2.2 ∨ M2 w.2.2)] :=
          prEvent_le_prEvent_add_prEvent_and_not _ _ _
      _ ≤ Pr{let w ← runL Lz σ₀ (∅, [])}[M1 w.2.2 ∨ M2 w.2.2] +
            Pr{let z ← runS R σ₀ ∅}[z.1.1 = true] := by
          gcongr
          refine prEvent_le_of_relTriple (relTriple_symm hcoupled) fun w z h hw ↦ ?_
          rcases h with hb | ⟨-, h⟩
          · exact absurd ((badX_nil _).mp hb) hw.2
          · exact h ▸ hw.1
      _ = _ := add_comm _ _

end LeanPcs.Zk.Masked

end
