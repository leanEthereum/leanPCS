-- New here: on the honest run of `hybT2`, `α` is degenerate but rarely.
module

public import Membership.Zk.Compose.EndClose.AlphaCommit
public import Membership.Completeness.BadS

/-!
# `α` on the honest run

`α` is drawn after `W`'s Merkle-lazy commitment of two attempts and the label's hash (`alphaE`), so it is a uniform
coordinate except with probability `commitBoundG` and the label's term (`LeanPcs.Zk.Masked.commit_alpha_le`), from
states of the size the run's calls before it give (the first phase's `Q`, the index's commitment).

* `pr_preA_alpha_le`: the decision not constant and `α` in a set `Bad` of uniform probability `δ`;
* `halfError`, **`alphaFresh`**: `AlphaFresh` proved, `α ∈ alphaBadC` within `halfError Q`.
-/

@[expose] public section

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (LSpec LazyCommitted RomCache RomSim Sized attemptBound attemptBound_le callCost chain lazyImpl
    length_of_mem_support_draws natCast_div_two_pow oodCoord plainBase prEvent_oodCoord_eq runRom runS runS_bind
    sized_of_mem_support_runS)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

section W

/-- `α`'s chain as the game's calls: the label hashed, `W`'s root and answer absorbed, a challenge. -/
theorem embedE_alphaE_lazy (statement : Statement) (indexCom wCom : Commitment) :
    embedE (alphaE statement indexCom wCom) = Chain.initWith lazyOps.perm (label indexCom statement) >>= fun ch ↦
      (ch.absorbAll [(rootHalves (digestBytes wCom.root)).1, (rootHalves (digestBytes wCom.root)).2,
        wCom.oodValue]).sampleWith lazyOps.perm := by
  rw [alphaE, embedE_bind',
    Membership.Completeness.initWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind', embedE_envOps_perm]
  exact bind_congr fun ch ↦ embedE_sampleWith_lazy _

/-- **`α` after `W`'s masks, its two attempts and the label's hash**: from states of size at most `N`, an event that
implies `P α` has probability at most `commitBoundG`, the label's term and a uniform coordinate's of `P`. -/
theorem pr_wChal_le {γ : Type} {N : Nat} {σ : RomSim} {c : RomCache} (hσ : Sized N σ c) (hok : SimOk σ c)
    (statement : Statement) (indexCom : Commitment)
    (K' : Option (LazyCommitted wDataVars) → E × Chain → OracleComp LSpec γ)
    (Ev : (γ × RomSim) × RomCache → Prop) (P : E → Prop) {δ : ℝ≥0∞}
    (hK : ∀ made ac σ' c', ∀ z ∈ support (runS (K' made ac) σ' c'), Ev z → P ac.1)
    (hB : Pr{let y ← $ᵗ Common.KState320}[P (shakeCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runS (lazyOps.lift (Security.Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2)))) >>=
        fun wMasks ↦ wCommitLazy wMasks >>= fun made ↦
          embedE (alphaE statement indexCom (made.getD (LeanPcs.Zk.LazyCommitted.none wDataVars)).commitment) >>=
            fun ac ↦ K' made ac) σ c}[Ev z] ≤
      commitBoundG wDataVars (wDataVars - 4 + Spec.Frame.logInvRate) N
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
  have hlen : zt.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runS_liftCoins_val hzt)
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, zt.1.1 = [m₁, m₂] := by
    match zt.1.1, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [hm]
  refine le_trans ?_ (commit_alpha_le hsz hok' wValidL (fakePick wZkLayout wDataVars) m₁ m₂
    (label indexCom statement) P hB)
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun w _ ↦ ?_
  rw [runS_bind, embedE_alphaE_lazy]
  exact pr_bind_le_of_support _ _ _ _ fun v z hz hev ↦ hK _ _ _ _ z hz hev

/-- The calls before `W`'s commitment: the first phase's and the index's commitment. -/
def aCalls (Q : Nat) : Nat := Q + commitCalls

/-- `commitBoundG` grows with the list's length. -/
theorem commitBoundG_mono {n h N Kl Kl' : Nat} (hK : Kl ≤ Kl') : commitBoundG n h N Kl ≤ commitBoundG n h N Kl' := by
  unfold commitBoundG attemptBoundG
  gcongr

/-- **`α` on the honest run of `hybT2`**: after a first phase of at most `Q` calls, the decision is not constant and
`α` lies in a set `Bad` (of uniform probability at most `δ`) with probability at most `commitBoundG … (aCalls Q)`, the
label's term, the challenge's two calls' and `δ`. -/
theorem pr_preA_alpha_le (start : OracleComp ESpec GoodStart) (Q : Nat)
    (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) (Bad : E → Prop) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runS (preAWith wCommitLazy start) (Common.SimState.init Common.KState320.zero) ∅}[
      ¬ IsConst z.1.1.g ∧ Bad z.1.1.m.alpha] ≤
        commitBoundG wDataVars (wDataVars - 4 + Spec.Frame.logInvRate) (aCalls Q) labelCalls +
          (labelCalls : ℝ≥0∞) * (((aCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
          (((aCalls Q + 2 ^ 33 + labelCalls + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ) := by
  refine pr_preA_le_of_start start Q hQ _ (fun z he ↦ he.1) fun zg hzg hg hc hrel ↦ ?_
  unfold preAFrom midWith padL
  simp only [bind_assoc, pure_bind]
  have hokg : SimOk zg.1.2 zg.2 := simOk_of_mem_support_runS _ simOk_init zg hzg
  have hst : zg.1.1.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := claimBounded _ _ hrel.1 hrel.2
  refine pr_step _ _ _ _ _ fun zi hzi ↦ ?_
  have hi := sized_of_mem_support_runS _ (embedE_cost callCost askE_callCost _ _ indexCommit_cost) hg zi hzi
  have hoki : SimOk zi.1.2 zi.2 := simOk_of_mem_support_runS _ hokg zi hzi
  generalize paddingCount = n
  refine pr_step _ _ _ _ _ fun zp hzp ↦ ?_
  have hp := sized_of_mem_support_runS _ (lift_liftCoins_cost (Security.LeanPcs.draws n Security.LeanPcs.uniformWord))
    hi zp hzp
  have hokp : SimOk zp.1.2 zp.2 := simOk_of_mem_support_runS _ hoki zp hzp
  refine (pr_wChal_le (N := aCalls Q) (hp.mono (by unfold aCalls commitCalls; omega)) hokp _ _ _ _ Bad
    (fun made ac σ' c' z hz he ↦ ?_) hB).trans ?_
  · have hz' := mem_support_runS_fst hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
    obtain ⟨_, -, _, -, _, -, _, -, he'⟩ := hz'
    rw [he'] at he
    exact he.2
  · have hb := blocks_label_le hst (indexComOf zi.1.1)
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

/-- The error of each of `α`'s and the verifier's statements: `2^-116 + Q / 2^197`. -/
def halfError (Q : Nat) : Rat := 1 / 2 ^ 116 + (Q : Rat) / 2 ^ 197

/-- **`halfError` is at least `1` from `2^197` calls on.** -/
theorem one_le_halfError {Q : Nat} (hbig : 2 ^ 197 ≤ Q) : (1 : ℝ) ≤ (halfError Q : ℝ) := by
  have hQr : (2 : ℝ) ^ 197 ≤ Q := by exact_mod_cast hbig
  have h : (1 : ℝ) ≤ Q / 2 ^ 197 := by rw [le_div_iff₀ (by positivity)]; linarith
  unfold halfError
  push_cast
  have : (0 : ℝ) ≤ 1 / 2 ^ 116 := by positivity
  linarith

/-- **One attempt's bound at `W`'s shape, in closed form**: `attemptBoundG` from states of size `M` with a list of
`L` inputs is at most the attempt's `26 / 2^128 + (M + 2^40) / 2^200`, the family's
`(3 M + 2^22 + 2) / 2^320 + 2^-192` and the list's `27 L / 2^320`. -/
theorem attemptBoundG_w_le (M L : ℕ) :
    attemptBoundG 24 21 M L ≤ ENNReal.ofReal ((24 + 2) / 2 ^ 128 + ((M : ℝ) + 2 ^ 40) / 2 ^ 200) +
      ENNReal.ofReal (((3 * M + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) +
        ENNReal.ofReal (L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320)) := by
  have e : attemptBoundG 24 21 M L = attemptBound 24 21 M +
      ENNReal.ofReal (((3 * M + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) +
        ENNReal.ofReal (L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320)) := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ← natCast_div_two_pow, ← one_div_two_pow,
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ← natCast_div_two_pow]
    unfold attemptBoundG attemptBoundF attemptBound
    ring
  rw [e]
  gcongr
  exact attemptBound_le (by norm_num) (by norm_num)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- **`α`'s bound in closed form**: for a first phase of fewer than `2^197` calls, `commitBoundG` at `W`'s shape, the
label's term and a degenerate coordinate are within `halfError Q`. -/
theorem alphaBound_le {Q : Nat} (hQ : Q < 2 ^ 197) :
    commitBoundG wDataVars (wDataVars - 4 + Spec.Frame.logInvRate) (aCalls Q) labelCalls +
        (labelCalls : ℝ≥0∞) * (((aCalls Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) +
        (((aCalls Q + 2 ^ 33 + labelCalls + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 +
          ((2 ^ 24 + 6 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) ≤ ENNReal.ofReal (halfError Q) := by
  have hh : wDataVars - 4 + Spec.Frame.logInvRate = 21 := rfl
  have hn : wDataVars = 24 := rfl
  rw [hh, hn]
  have hl : (labelCalls : ℝ) ≤ 2 ^ 80 := by
    have : labelCalls ≤ 2 ^ 80 := by
      unfold labelCalls LeanPcs.Zk.Calls.blocks
      norm_num
    exact_mod_cast this
  have hN : ((aCalls Q : ℕ) : ℝ) ≤ Q + 2 ^ 57 := by
    unfold aCalls commitCalls
    push_cast
    linarith
  generalize aCalls Q = N at hN
  generalize labelCalls = L at hl
  have hQr : (Q : ℝ) < 2 ^ 197 := by exact_mod_cast hQ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have a : ∀ M : ℕ, attemptBound 24 21 M ≤ ENNReal.ofReal ((24 + 2) / 2 ^ 128 + ((M : ℝ) + 2 ^ 40) / 2 ^ 200) :=
    fun _ ↦ attemptBound_le (by norm_num) (by norm_num)
  have a1 : attemptBound 24 21 N ≤ 1 := by
    refine (a N).trans (ENNReal.ofReal_le_one.mpr ?_)
    linarith
  have hlab : (L : ℝ≥0∞) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512) =
      ENNReal.ofReal (L * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512)) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, natCast_div_two_pow]
  have hdeg : (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ≥0∞) * (1 / 2 ^ 192)) =
      ENNReal.ofReal (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192) := by
    rw [mul_one_div, natCast_div_two_pow, natCast_div_two_pow, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hY : (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512) ≤ (Q + 2 ^ 82) / 2 ^ 512 := by
    rw [div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    linarith
  have hLN : (L : ℝ) * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512) ≤ 2 ^ 80 * ((Q + 2 ^ 58) / 2 ^ 512) := by
    refine mul_le_mul hl ?_ (by positivity) (by positivity)
    rw [div_le_div_iff_of_pos_right (by positivity)]
    push_cast
    linarith
  unfold commitBoundG
  rw [hlab, hdeg]
  calc attemptBoundG 24 21 N L + attemptBound 24 21 N *
        (attemptBoundG 24 21 (N + 2 ^ 32) L + attemptBound 24 21 (N + 2 ^ 32)) +
        ENNReal.ofReal (L * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512)) +
        ENNReal.ofReal (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192)
      ≤ attemptBoundG 24 21 N L + (attemptBoundG 24 21 (N + 2 ^ 32) L + attemptBound 24 21 (N + 2 ^ 32)) +
          ENNReal.ofReal (L * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512)) +
          ENNReal.ofReal (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192) := by
        gcongr
        exact mul_le_of_le_one_left' a1
    _ ≤ ENNReal.ofReal ((24 + 2) / 2 ^ 128 + ((N : ℝ) + 2 ^ 40) / 2 ^ 200) +
          ENNReal.ofReal (((3 * N + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) +
          ENNReal.ofReal (L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320)) +
          (ENNReal.ofReal ((24 + 2) / 2 ^ 128 + (((N + 2 ^ 32 : ℕ) : ℝ) + 2 ^ 40) / 2 ^ 200) +
            ENNReal.ofReal (((3 * (N + 2 ^ 32) + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) +
            ENNReal.ofReal (L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320)) +
            ENNReal.ofReal ((24 + 2) / 2 ^ 128 + (((N + 2 ^ 32 : ℕ) : ℝ) + 2 ^ 40) / 2 ^ 200)) +
          ENNReal.ofReal (L * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512)) +
          ENNReal.ofReal (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192) := by
        exact add_le_add (add_le_add (add_le_add (attemptBoundG_w_le N L)
          (add_le_add (attemptBoundG_w_le _ L) (a _))) le_rfl) le_rfl
    _ = ENNReal.ofReal ((24 + 2) / 2 ^ 128 + ((N : ℝ) + 2 ^ 40) / 2 ^ 200 +
          (((3 * N + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) + L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320) +
          ((24 + 2) / 2 ^ 128 + (((N + 2 ^ 32 : ℕ) : ℝ) + 2 ^ 40) / 2 ^ 200 +
            (((3 * (N + 2 ^ 32) + 2 * 2 ^ 21 + 2 : ℕ) : ℝ) / 2 ^ 320 + 1 / 2 ^ 192) +
              L * (((24 + 2 + 1 : ℕ) : ℝ) / 2 ^ 320) +
            ((24 + 2) / 2 ^ 128 + (((N + 2 ^ 32 : ℕ) : ℝ) + 2 ^ 40) / 2 ^ 200)) +
          L * (((N + 2 ^ 33 + 1 : ℕ) : ℝ) / 2 ^ 512) +
          (((N + 2 ^ 33 + L + 1 : ℕ) : ℝ) / 2 ^ 512 + ((2 ^ 24 + 6 : ℕ) : ℝ) / 2 ^ 192)) := by
        repeat rw [← ENNReal.ofReal_add]
        all_goals positivity
    _ ≤ ENNReal.ofReal (halfError Q) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold halfError
        push_cast at hLN hY ⊢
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
  by_cases hbig : 2 ^ 197 ≤ Q
  · exact (prEvent_le_one _).trans (ENNReal.one_le_ofReal.mpr (one_le_halfError hbig))
  · exact (pr_preA_alpha_le start Q hQ (· ∈ Membership.Completeness.alphaBadC)
      prEvent_shakeCoord_alphaBad_le).trans (alphaBound_le (not_le.mp hbig))

end W

end Membership.Zk.Compose

end
