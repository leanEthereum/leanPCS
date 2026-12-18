-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagT`): `T`'s bad opening in the real world bounded, from the two-call model
-- (`StepWTFlagRom`, `StepWTFlagGen`) and WP-Q's honest algebra (`Completeness5`: `honestClaims5_end`,
-- `card_alphaBad_le`, `card_badS_le`); the coins' independence is `E2ECompleteness`'s (`run_lazy_of_coinsOnly`).
import ZK5End.StepWTFlagGen
import Completeness5.Final

/-!
# `FlagT`, discharged

**`flagT_le_phi`**: `T`'s bad opening in the real world (`flagT`) is at most the flag of the run `phiT` (the coins,
then `psiG`): the distinguisher's calls (where the prover stops) give `false`, and `W`'s and the index's openings
only gate the verdict. **`phiT` is, coins first, the two-call run `flagRunT`** (`psiG_eq_simulateQ`, `psiGH_eq`,
`flagRunT_eqG`), so **`flagT_bound`**: `FlagT good δT` for every `good` met at `T`'s claim off `s ∈ K` (`GoodT`),
given `WiringCheck5` (the evaluated check of WP-Q's completeness), with

  `δT = (2^24 + 4)/2^192 + (5 · 2^23 + 12 + 2^64)/2^192 + 2^-256 + rpmError (2^48)`.

`goodT_n2At`: (N2) (`MaskBad.N2At`) at `T`'s claim point is such a `good` (`N2Claims.tN2`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5 V5zCore
open Common (RandomPermutationOracles queryPermutation runWithRandomPermutation lazyRandomPermutationOracles)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder

namespace V5z.StepWT

noncomputable section

/-! ### Probabilities of runs of the simulator's state -/

section Mono

variable {σ : Type}

theorem run'_bind_eq {α β : Type} (X : StateT σ ProbComp α) (k : α → StateT σ ProbComp β) (s : σ) :
    (X >>= k).run' s = X.run s >>= fun p ↦ (k p.1).run' p.2 := by
  simp only [StateT.run'_eq, StateT.run_bind, map_bind]

/-- **A bind's verdict is monotone in its continuation.** -/
theorem prT_mono {α : Type} (X : StateT σ ProbComp α) (f g : α → StateT σ ProbComp Bool)
    (h : ∀ a s, Pr{let b ← (f a).run' s}[b = true] ≤ Pr{let b ← (g a).run' s}[b = true]) (s : σ) :
    Pr{let b ← (X >>= f).run' s}[b = true] ≤ Pr{let b ← (X >>= g).run' s}[b = true] := by
  rw [run'_bind_eq, run'_bind_eq]
  exact prEvent_bind_mono_of_forall_le _ _ _ _ _ fun p ↦ h p.1 p.2

/-- **A bind's verdict is bounded by its continuation's.** -/
theorem prT_bind_le {α : Type} (X : StateT σ ProbComp α) (k : α → StateT σ ProbComp Bool) {c : ℝ≥0∞}
    (h : ∀ a s, Pr{let b ← (k a).run' s}[b = true] ≤ c) (s : σ) :
    Pr{let b ← (X >>= k).run' s}[b = true] ≤ c := by
  rw [run'_bind_eq]
  exact prEvent_bind_le_of_forall_le _ _ _ fun p ↦ h p.1 p.2

theorem prT_pure_false (s : σ) : Pr{let b ← (pure false : StateT σ ProbComp Bool).run' s}[b = true] = 0 := by
  simp

theorem prT_pure_le (b : Bool) (s : σ) :
    Pr{let x ← (pure b : StateT σ ProbComp Bool).run' s}[x = true] ≤
      Pr{let x ← (pure b : StateT σ ProbComp Bool).run' s}[x = true] := le_rfl

end Mono

/-! ### The flag's run over `π` -/

/-- **The flag's run over `π`**: the padding rows' coins and `W`'s mask, `T`'s mask, then `psiG`. -/
def phiT (good : List E → Prop) (stmt : Statement) (w : Secret) : OracleComp RandomPermutationOracles Bool :=
  preT₀ >>= fun p ↦ sampleWords tLayout.maskDim >>= fun r ↦
    psiG good circuit5 stmt (cells5 w) (RunCoins.ofCoins5 ⟨p.1, p.2, 0⟩) (honestT ⟨p.1, p.2, r⟩)

theorem embed_honestT (p : (Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) (r : Fin tLayout.maskDim → K)
    (dt : MaskKer.TData) : MaskKer.embed 24 dt (RunCoins.ofMaskT r) = honestT ⟨p.1, p.2, r⟩ dt := by
  unfold honestT honestRun
  exact (embedT_coins dt p.1 p.2 r).symm

set_option maxRecDepth 8000 in
/-- **`T`'s bad opening is at most the flag of `phiT`.** -/
theorem flagT_le_phi (good : List E → Prop) (stmt : Statement) (w : Secret) (D : Distinguisher5) :
    Pr{let b ← flagT good stmt w D}[b = true] ≤
      Pr{let b ← (simulateQ progOracle (phiT good stmt w)).run' simS₀}[b = true] := by
  unfold flagT
  rw [flagExpT_eq]
  unfold bodyG phiT
  simp only [liftSim, simulateQ_bind]
  refine prT_mono _ _ _ (fun p s ↦ ?_) _
  refine prT_mono _ _ _ (fun r s ↦ ?_) _
  unfold preT₁ psiG
  simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
  rw [show simulateQ progOracle (commitmentWith queryPermutation circuit5.cellVars circuit5.wiringTable5) = _ from
    commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine prT_mono _ _ _ (fun x s ↦ ?_) _
  rcases x with ⟨it, idx⟩
  dsimp only
  rw [oneCommit_false, bind_map_left, show circuit5.cellVars + 2 = wLayout.n from rfl,
    show simulateQ progOracle (commitmentWith queryPermutation wLayout.n _) = _ from
      commitmentWith_hom (simHom progOracle) queryPermutation _ _]
  refine prT_mono _ _ _ (fun y s ↦ ?_) _
  rcases y with ⟨wt, wc⟩
  dsimp only
  rw [liftSim_preT₂, show simulateQ progOracle (preT queryPermutation circuit5 stmt _ _ _ _ wc) = _ from
    preT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _]
  simp only [bind_assoc]
  refine prT_mono _ _ _ (fun e s ↦ ?_) _
  rcases e with _ | ⟨pt, dt⟩
  · simp only [bind_assoc, pure_bind, simulateQ_pure]
    exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
  · simp only [pure_bind, simulateQ_bind]
    rw [embed_honestT p r dt, oneCommit_false, bind_map_left, show circuit5.cellVars + 4 = tLayout.n from rfl,
      show simulateQ progOracle (commitmentWith queryPermutation tLayout.n _) = _ from
        commitmentWith_hom (simHom progOracle) queryPermutation _ _]
    refine prT_mono _ _ _ (fun z s ↦ ?_) _
    rcases z with ⟨tt, tc⟩
    dsimp only
    rw [liftSim_midT₁, show simulateQ progOracle (midT queryPermutation circuit5 stmt _ _ _ _ _ tc) = _ from
      midT_hom queryPermutation (simHom progOracle) _ _ _ _ _ _ _ _]
    simp only [bind_assoc]
    refine prT_mono _ _ _ (fun o s ↦ ?_) _
    rcases o with _ | ⟨proof, rd⟩
    · simp only [bind_assoc, pure_bind, simulateQ_pure]
      exact (prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s).trans zero_le
    · simp only [pure_bind, simulateQ_pure]
      cases hb : badT good (honestT ⟨p.1, p.2, r⟩ dt) tc rd.commitments.table rd.claims.copy
      · -- Every path ends `false`.
        refine le_of_le_of_eq (prT_bind_le _ _ (c := 0) (fun oW s ↦ ?_) s) (prT_pure_false s).symm
        rcases oW with _ | oW
        · simp only [midT₂, simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
          exact prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s
        · simp only [midT₂, simulateQ_bind, bind_assoc]
          refine prT_bind_le _ _ (fun oσ s ↦ ?_) s
          rcases oσ with _ | oσ
          · simp only [simulateQ_bind, simulateQ_pure, bind_assoc, pure_bind]
            exact prT_bind_le _ _ (fun _ s ↦ (prT_pure_false s).le) s
          · simp only [simulateQ_pure, pure_bind, tailF]
            have h : BadOne tLayout good (honestT ⟨p.1, p.2, r⟩ dt) tc rd.commitments.table
                (clampN 28 rd.claims.copy) = false := hb
            rw [h]
            exact (prT_pure_false s).le
      · simp only [StateT.run'_eq, StateT.run_pure, map_pure]
        simp
end

end V5z.StepWT
