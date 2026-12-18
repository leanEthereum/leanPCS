-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `FlagT`): `T`'s bad opening in the real world bounded, from the two-call model
-- (`StepWTFlagRom`, `StepWTFlagGen`) and WP-Q's honest algebra (`Completeness5`: `honestClaims5_end`,
-- `card_alphaBad_le`, `card_badS_le`); the coins' independence is `E2ECompleteness`'s (`run_lazy_of_coinsOnly`).
import ZK5End.StepWTFlagGen
import Completeness5.Final
import ZK5End.GoodPoints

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
/-! ### Coins first -/

theorem coinsOnly_sampleWords (n : ℕ) : E2ECompleteness.Pcs.CoinsOnly (sampleWords n) := by
  unfold sampleWords
  exact E2ECompleteness.Pcs.CoinsOnly.bind
    (E2ECompleteness.Pcs.coinsOnly_mapM _ (fun _ ↦ E2ECompleteness.Pcs.coinsOnly_coinWord) _)
    fun _ ↦ E2ECompleteness.Pcs.coinsOnly_pure _

theorem coinsOnly_coins (n m l : ℕ) :
    E2ECompleteness.Pcs.CoinsOnly (do
      let x ← sampleWords n
      let y ← sampleWords n
      let c ← sampleWords n
      let mW ← sampleWords m
      let r ← sampleWords l
      return ((fun k : Fin n ↦ (x k, y k, c k), mW), r)) :=
  .bind (coinsOnly_sampleWords _) fun _ ↦ .bind (coinsOnly_sampleWords _) fun _ ↦
    .bind (coinsOnly_sampleWords _) fun _ ↦ .bind (coinsOnly_sampleWords _) fun _ ↦
      .bind (coinsOnly_sampleWords _) fun _ ↦ E2ECompleteness.Pcs.coinsOnly_pure _

/-- The coins of the flag's run. -/
def coinsT : OracleComp RandomPermutationOracles
    (((Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) × (Fin tLayout.maskDim → K)) := do
  let x ← sampleWords padRows
  let y ← sampleWords padRows
  let c ← sampleWords padRows
  let mW ← sampleWords wLayout.maskDim
  let r ← sampleWords tLayout.maskDim
  return ((fun k ↦ (x k, y k, c k), mW), r)

attribute [irreducible] coinsT

theorem coinsOnly_coinsT : E2ECompleteness.Pcs.CoinsOnly coinsT := by
  unfold coinsT
  generalize padRows = n
  generalize wLayout.maskDim = m
  generalize tLayout.maskDim = l
  exact coinsOnly_coins n m l

theorem phiT_eq (good : List E → Prop) (stmt : Statement) (w : Secret) :
    phiT good stmt w = coinsT >>= fun pr ↦
      psiG good circuit5 stmt (cells5 w) (RunCoins.ofCoins5 ⟨pr.1.1, pr.1.2, 0⟩) (honestT ⟨pr.1.1, pr.1.2, pr.2⟩) := by
  unfold phiT coinsT preT₀ preW₀
  simp only [bind_assoc, pure_bind]

/-- **Coins first**: the flag's run over `π` is, in distribution, its coins, then the run for those coins. -/
theorem runWithRandomPermutation_phiT (good : List E → Prop) (stmt : Statement) (w : Secret) :
    runWithRandomPermutation (phiT good stmt w) = runWithRandomPermutation coinsT >>= fun pr ↦
      runWithRandomPermutation
        (psiG good circuit5 stmt (cells5 w) (RunCoins.ofCoins5 ⟨pr.1.1, pr.1.2, 0⟩) (honestT ⟨pr.1.1, pr.1.2, pr.2⟩)) := by
  rw [phiT_eq]
  unfold runWithRandomPermutation
  rw [simulateQ_bind, StateT.run'_eq, StateT.run_bind,
    E2ECompleteness.Pcs.run_lazy_of_coinsOnly _ coinsOnly_coinsT [],
    bind_map_left, map_bind]
  rfl

/-! ### The run for given coins is the two-call run -/

theorem flagRunT_eqG (good : List E → Prop) (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    flagRunT good stmt w coins =
      flagRunG good hc5 stmt (honestW w coins) (honestTData stmt w coins) (honestT coins) (honestVals w coins) :=
  rfl

theorem psiG_flagRunT (good : List E → Prop) (stmt : Statement) (w : Secret)
    (p : (Fin padRows → K × K × K) × (Fin wLayout.maskDim → K)) (r : Fin tLayout.maskDim → K) :
    psiG good circuit5 stmt (cells5 w) (RunCoins.ofCoins5 ⟨p.1, p.2, 0⟩) (honestT ⟨p.1, p.2, r⟩) =
      simulateQ keccakCallsOverQueryPermutation ((·.1) <$> flagRunT good stmt w ⟨p.1, p.2, r⟩) := by
  rw [show circuit5 = hc5 from rfl, psiG_eq_simulateQ, flagRunT_eqG]
  congr 1
  refine psiGH_eq good hc5 stmt (cells5 w) _ _ _ _ _ ?_ (fun α ↦ ?_) (fun s ↦ ?_)
  · rw [padCellsT_rfl p.1 p.2 0 r, witnessTableT_rfl p.1 p.2 0 r]
    rfl
  · rw [padCellsT_rfl p.1 p.2 0 r, Accept5.hc5_cellVars]
    rfl
  · rw [padCellsT_rfl p.1 p.2 0 r]
    rfl

/-! ### `FlagT` -/

/-- **`T`'s bad opening's bound**: the degenerate `α` (`2^24 + 4`), the degenerate `s` and `s ∈ K`
(`5 · 2^23 + 12 + 2^64`), the chain's repeated state, the random permutation against two random oracles. -/
noncomputable def δT : ℝ≥0∞ :=
  ((2 ^ 24 + 4 : ℕ) : ℝ≥0∞) / 2 ^ 192 + ((5 * 2 ^ 23 + 12 + 2 ^ 64 : ℕ) : ℝ≥0∞) / 2 ^ 192 + 1 / 2 ^ 256 +
    rpmError (2 ^ 48)

/-- **`FlagT good δT`**, for every `good` met at `T`'s claim off `s ∈ K`, given WP-Q's evaluated check. -/
theorem flagT_of_goodT (hW : C5.WiringCheck5) {good : List E → Prop} (hG : GoodT good) : FlagT good δT := by
  intro stmt w hrel D
  refine (flagT_le_phi good stmt w D).trans ?_
  rw [← runWithRandomPermutation_eq, runWithRandomPermutation_phiT]
  refine prEvent_bind_le_of_forall_le _ _ _ fun pr ↦ ?_
  rw [psiG_flagRunT]
  unfold runWithRandomPermutation
  rw [simulateQ_map, simulateQ_map, StateT.run'_eq, StateT.run_map, Functor.map_map,
    simulateQ_lazy_keccakCallsOverQueryPermutation, prEvent_map]
  have hb := prEvent_flagRunT_le (honestClaims5_end hW) C5.card_badS_le hG hrel ⟨pr.1.1, pr.1.2, pr.2⟩
  rw [StateT.run'_eq, prEvent_map] at hb
  refine hb.trans ?_
  unfold δT
  gcongr
  exact_mod_cast C5.card_alphaBad_le hW

/-- **`good` at the deployed `goodT`** (`claims_good`). -/
theorem goodT_goodT : GoodT goodT := by
  intro stmt α s c0 c23 r vals nU nV cl h hs
  rw [Accept5.hc5_logRows] at h
  exact (claims_good (stmt := stmt) h hs).2

/-- **`FlagT goodT δT`**, given WP-Q's evaluated check `WiringCheck5`. -/
theorem flagT_goodT (hW : C5.WiringCheck5) : FlagT goodT δT := flagT_of_goodT hW goodT_goodT

end

end V5z.StepWT
