-- New here: on the honest run of `hybT2`, `α` is degenerate but rarely.
module

public import Membership.Zk.Compose.EndClose.AlphaCommit
public import Membership.Completeness.BadS

/-!
# `α` on the honest run

`α` is drawn after `W`'s Merkle-lazy commitment and the label's hash (`alphaE`), so it is a uniform
coordinate except with probability `commitBoundG` and the label's term (`LeanPcs.Zk.Masked.commit_alpha_le`), from
states of the size the run's calls before it give (the first phase's `Q`, the index's commitment).

* `pr_preA_alpha_le`: the decision not constant and `α` in a set `Bad` of uniform probability `δ`;
* `halfError`, **`alphaFresh`**: `AlphaFresh` proved, `α ∈ alphaBadC` within `halfError Q`.
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
  LeanPcs.Field
open LeanPcs hiding Statement
open LeanPcs.Zk.Masked Spec.Membership
open LeanPcs hiding Statement
open LeanPcs.Zk (LSpec LazyCommitted RomCache RomSim Sized callCost chain lazyImpl natCast_div_two_pow plainBase
    runRom runS runS_bind sized_of_mem_support_runS)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

section W

/-- `α`'s chain as the game's calls: the label hashed, `W`'s root and answer absorbed, a challenge. -/
theorem embedE_alphaE_lazy (statement : Statement) (indexCom wCom : Commitment) :
    embedE (alphaE statement indexCom wCom) = Chain.initWith lazyOps.perm (label indexCom statement) >>= fun ch ↦
      (ch.absorb (digestBytes wCom.root)).sampleWith lazyOps.perm := by
  rw [alphaE, embedE_bind',
    Membership.Completeness.initWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_perm]
  exact bind_congr fun ch ↦ embedE_sampleWith_lazy _

/-- **`α` after `W`'s masks, its commitment and the label's hash**: from states of size at most `N`, an event that
implies `P α` has probability at most `commitBoundG`, the label's term and a uniform coordinate's of `P`. -/
theorem pr_wChal_le {γ : Type} {N : Nat} {σ : RomSim} {c : RomCache} (hσ : Sized N σ c) (hok : SimOk σ c)
    (statement : Statement) (indexCom : Commitment)
    (K' : Option (LazyCommitted wDataVars) → E × Chain → OracleComp LSpec γ)
    (Ev : (γ × RomSim) × RomCache → Prop) (P : E → Prop) {δ : ℝ≥0∞}
    (hK : ∀ made ac σ' c', ∀ z ∈ support (runS (K' made ac) σ' c'), Ev z → P ac.1)
    (hB : Pr{let y ← $ᵗ Common.KState320}[P (shakeCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runS (lazyOps.lift (Rpm.liftCoins (uniformTable (wDataVars + 2))) >>=
        fun wMasks ↦ wCommitLazy wMasks >>= fun made ↦
          embedE (alphaE statement indexCom (made.getD (LeanPcs.Zk.LazyCommitted.none wDataVars)).commitment) >>=
            fun ac ↦ K' made ac) σ c}[Ev z] ≤
      commitBoundG (wDataVars - 4 + Spec.Frame.logInvRate) N
          (LeanPcs.Zk.Calls.blocks (label indexCom statement).length) +
        ((LeanPcs.Zk.Calls.blocks (label indexCom statement).length : ℕ) : ℝ≥0∞) *
          (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((N + 2 ^ 33 + LeanPcs.Zk.Calls.blocks (label indexCom statement).length + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          δ) := by
  rw [runS_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun zt hzt ↦ ?_
  obtain ⟨hs1, hs2⟩ := mem_support_runS_liftCoins hzt
  have hsz : Sized N zt.1.2 zt.2 := by rw [hs1, hs2]; exact hσ
  have hok' : SimOk zt.1.2 zt.2 := by rw [hs1, hs2]; exact hok
  refine le_trans ?_ (commit_alpha_le hsz hok' wValidL (fakePick wZkLayout wDataVars) zt.1.1
    (label indexCom statement) P hB)
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun w _ ↦ ?_
  rw [runS_bind, embedE_alphaE_lazy]
  exact pr_bind_le_of_support _ _ _ _ fun v z hz hev ↦ hK _ _ _ _ z hz hev

/-- The calls before `W`'s commitment: the first phase's and the index's commitment. -/
def aCalls (Q : Nat) : Nat := Q + indexCommitCalls

/-- `commitBoundG` grows with the list's length. -/
theorem commitBoundG_mono {h N Kl Kl' : Nat} (hK : Kl ≤ Kl') : commitBoundG h N Kl ≤ commitBoundG h N Kl' := by
  unfold commitBoundG
  gcongr

/-- **`α` on the honest run of `hybT2`**: after a first phase of at most `Q` calls, the decision is not constant and
`α` lies in a set `Bad` (of uniform probability at most `δ`) with probability at most `commitBoundG … (aCalls Q)`, the
label's term, the challenge's and `δ`. -/
theorem pr_preA_alpha_le (start : OracleComp ESpec GoodStart) (Q : Nat)
    (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runS (preAWith wCommitLazy start) (Common.SimState.init Common.KState320.zero) ∅}[
      ¬ IsConst z.1.1.g ∧ Bad z.1.1.m.alpha] ≤
        commitBoundG (wDataVars - 4 + Spec.Frame.logInvRate) (aCalls Q) labelBlocks +
          (labelBlocks : ℝ≥0∞) * (((aCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
          (((aCalls Q + 2 ^ 33 + labelBlocks + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ) := by
  refine pr_preA_le_of_start start Q hQ _ (fun z he ↦ he.1) fun zg hzg hg hc hrel ↦ ?_
  unfold preAFrom midWith padL
  simp only [bind_assoc, pure_bind]
  have hokg : SimOk zg.1.2 zg.2 := simOk_of_mem_support_runS _ simOk_init zg hzg
  have hst : zg.1.1.1.1.resolvedClaim.bytes.length ≤ claimLen := claimSmall _ _ hrel.1 hrel.2
  refine pr_step _ _ _ _ _ fun zi hzi ↦ ?_
  have hi := sized_of_mem_support_runS _ (embedE_cost callCost askE_callCost _ _ indexCommit_cost) hg zi hzi
  have hoki : SimOk zi.1.2 zi.2 := simOk_of_mem_support_runS _ hokg zi hzi
  generalize paddingCount = n
  refine pr_step _ _ _ _ _ fun zp hzp ↦ ?_
  have hp := sized_of_mem_support_runS _ (lift_liftCoins_cost (Security.LeanPcs.draws n Security.LeanPcs.uniformWord))
    hi zp hzp
  have hokp : SimOk zp.1.2 zp.2 := simOk_of_mem_support_runS _ hoki zp hzp
  refine (pr_wChal_le (N := aCalls Q) (hp.mono (by unfold aCalls; omega)) hokp _ _ _ _ Bad
    (fun made ac σ' c' z hz he ↦ ?_) hB).trans ?_
  · have hz' := mem_support_runS_fst hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
    obtain ⟨_, -, _, -, _, -, _, -, he'⟩ := hz'
    rw [he'] at he
    exact he.2
  · have hb := blocks_label_le_one hst (indexComOf zi.1.1)
    gcongr
    exact commitBoundG_mono hb

/-! ## `AlphaFresh` -/

/-- A uniform challenge is a degenerate `α` (`Completeness.alphaBadC`) with probability at most
`(2^24 + 6) / 2^192`. -/
theorem prEvent_shakeCoord_alphaBad_le :
    Pr{let y ← $ᵗ Common.KState320}[shakeCoord (state320Equiv.symm y) ∈ Membership.Completeness.alphaBadC] ≤
      ((2 ^ 24 + 6 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) := by
  refine (prEvent_shakeCoord_mem_le _).trans ?_
  gcongr
  exact Membership.Completeness.card_alphaBadC_le

/-- The error of each of `α`'s and the verifier's statements: a degenerate challenge, below `2^-167`, and the
commitments and calls, `(Q + 2^36) / 2^314`. -/
def halfError (Q : Nat) : Rat := 1 / 2 ^ 167 + ((Q : Rat) + 2 ^ 36) / 2 ^ 314

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **`α`'s bound in closed form**: `commitBoundG` at `W`'s shape, the label's term and a degenerate coordinate are
within `halfError Q`. -/
theorem alphaBound_le (Q : Nat) :
    commitBoundG (wDataVars - 4 + Spec.Frame.logInvRate) (aCalls Q) labelBlocks +
        (labelBlocks : ℝ≥0∞) * (((aCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((aCalls Q + 2 ^ 33 + labelBlocks + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          ((2 ^ 24 + 6 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) ≤ ENNReal.ofReal (halfError Q) := by
  have hN : ((aCalls Q : ℕ) : ℝ) ≤ Q + 2 ^ 22 := by
    unfold aCalls indexCommitCalls
    push_cast
    linarith
  have hL : labelBlocks = 1 := rfl
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  unfold commitBoundG
  rw [hL]
  generalize aCalls Q = N at hN
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc := commitBoundF_le (h := wDataVars - 4 + Spec.Frame.logInvRate) (.inl rfl) N
  have e1 : ((1 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 320) = ENNReal.ofReal (1 / 2 ^ 320) := by
    rw [Nat.cast_one, one_mul, one_div_two_pow]
  have e2 : ((1 : ℕ) : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) =
      ENNReal.ofReal (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512) := by
    rw [Nat.cast_one, one_mul, natCast_div_two_pow]
  have e3 : ((2 ^ 24 + 6 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192) = ENNReal.ofReal (((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow]
  rw [e1, e2, e3, natCast_div_two_pow]
  refine (add_le_add (add_le_add (add_le_add hc le_rfl) le_rfl) le_rfl).trans ?_
  repeat rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  unfold halfError
  push_cast
  linarith

/-- **`α` is degenerate but rarely**: after a first phase in scope of at most `Q` calls, the decision is not constant
and `α` lies in `Completeness.alphaBadC` (the domain's points, the roots of `bPoly`, four more) with probability at most
`halfError Q`. `α` is the indifferentiability simulator's answer at the chain state that absorbs `W`'s root, planted
fresh; the label's calls between the planting and `α`'s call keep `α`'s inputs new (`Label.lean`). -/
def AlphaFresh : Prop :=
  ∀ (start : OracleComp ESpec GoodStart) (Q : Nat), StartBudget start (fun s ↦ s.1.2.2) Q →
    Pr{let x ← runRom (simulateQ (lazyImpl plainBase) (preAWith wCommitLazy start))}[
      ¬ IsConst x.g ∧ x.m.alpha ∈ Membership.Completeness.alphaBadC] ≤ ENNReal.ofReal (halfError Q)

/-- **`AlphaFresh`, proved.** -/
theorem alphaFresh : AlphaFresh := by
  intro start Q hQ
  rw [pr_runRom]
  exact (pr_preA_alpha_le start Q hQ (· ∈ Membership.Completeness.alphaBadC)
    prEvent_shakeCoord_alphaBad_le).trans (alphaBound_le Q)

end W

end Membership.Zk.Compose

end
