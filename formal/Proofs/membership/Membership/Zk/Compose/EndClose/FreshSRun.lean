-- New here: on the honest run of `hybT2`, `s` is in `K` or degenerate but rarely.
module

public import Membership.Zk.Compose.EndClose.FreshS

/-!
# `s` on the honest run

`s` is drawn after `T`'s Merkle-lazy commitment of two attempts (`midWith`), so it is a uniform coordinate except
with probability `commitBoundF` (`LeanPcs.Zk.Masked.commit_chal_le`), from states of the size the run's calls before
it give (the first phase's `Q`, the index's commitment, `W`'s two attempts, `α`'s chain).

* `pr_preA_s_le`: the decision not constant and `s` in a set `Bad α` of uniform probability `δ`, within
  `commitBoundF … (sCalls Q) + δ`; `commitBoundF_s_le`: at most `2^-116 + Q / 2^198` for `Q < 2^123`.
* `freshS`: `FreshS` proved, `s ∈ K` within `runError Q`.
-/

@[expose] public section

-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

section W

attribute [local instance] wZkLayout Membership.Zk.W.w_facts

/-- What the run returns, the computation may return. -/
theorem mem_support_runR_fst {α : Type} {A : OracleComp LSpec α} {σ : RomSim} {c : RomCache}
    {z : (α × RomSim) × RomCache} (hz : z ∈ support (runR A σ c)) : z.1.1 ∈ support A := by
  induction A using OracleComp.inductionOn generalizing σ c with
  | pure a =>
    simp only [runR_pure, support_pure, Set.mem_singleton_iff] at hz
    subst hz
    simp
  | query_bind t k ih =>
    rw [runR_bind, mem_support_bind_iff] at hz
    obtain ⟨w, -, hz⟩ := hz
    rw [mem_support_bind_iff]
    exact ⟨w.1.1, by simp, ih w.1.1 hz⟩

/-- The chain after `α` has a 32-byte state and nothing pending. -/
theorem alphaRun_chain {statement : Statement} {indexCom wCom : Commitment} {σ : RomSim} {c : RomCache}
    {z : ((E × Chain) × RomSim) × RomCache} (hz : z ∈ support (runR (embedE (alphaE statement indexCom wCom)) σ c)) :
    z.1.1.2 = ⟨z.1.1.2.state, []⟩ ∧ z.1.1.2.state.length = 32 := by
  rw [embedE_alphaE_verifier] at hz
  obtain ⟨-, -, hX⟩ := frozen _ σ c z hz
  obtain ⟨H, π, hH, hπ⟩ := exists_ext z.1.2 z.2
  rw [← hX H π hH hπ]
  simp only [hpId_bind, hpId_initWith, hpId_sampleWith]
  exact ⟨rfl, Base.Evm.length_digestBytes _⟩

/-- An environment's chain challenge in the game is the game's. -/
theorem embedE_sampleWith_lazy (ch : Chain) : embedE (ch.sampleWith envOps.perm) = ch.sampleWith lazyOps.perm := by
  rw [Membership.Completeness.sampleWith_natural (fun {_} x ↦ embedE x) embedE_pure' embedE_bind']
  congr 1

/-- `W`'s layout admits its shape. -/
theorem wValidL : ZkLayout.Valid wDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩

/-! ## Steps and events -/

/-- A coin's value is one the coins give. -/
theorem mem_support_runR_liftCoins_val {α : Type} {coins : Rpm.Coins α} {σ : RomSim} {c : RomCache}
    {w : (α × RomSim) × RomCache} (hw : w ∈ support (runR (lazyOps.lift (Rpm.liftCoins coins)) σ c)) :
    w.1.1 ∈ support coins.toProbComp := by
  have h : runR (lazyOps.lift (Rpm.liftCoins coins)) σ c = (fun a ↦ ((a, σ), c)) <$> coins.toProbComp :=
    runS_liftCoins coins σ c
  rw [h, support_map] at hw
  obtain ⟨a, ha, rfl⟩ := hw
  exact ha

/-- **Two attempts of a Merkle-lazy commitment cost at most `2^33` entries.** -/
theorem lazyCommit_two_cost [ZkLayout] {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m₁ m₂ : Vector K (2 ^ (n + 2))) :
    Common.QueryCostAtMost (lazyCommit lazyOps pick logInvRate [m₁, m₂]) callCost (2 ^ 33) := by
  rw [lazyCommit_cons lazyOps pick hv m₁ [m₂]]
  refine ((lazyCommit_callCost hv pick m₁).bind (b := 2 ^ 32) fun res ↦ ?_).mono (by norm_num)
  rcases res with _ | c
  · exact lazyCommit_callCost hv pick m₂
  · exact Common.isWeightBound_pure _ _ _

/-- An event after a step that implies one of the step's. -/
theorem pr_bind_le_of_support {α β : Type} (mx : ProbComp α) (f : α → ProbComp β) (p : α → Prop) (q : β → Prop)
    (h : ∀ a, ∀ b ∈ support (f a), q b → p a) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let a ← mx}[p a] := by
  classical
  rw [prEvent_bind_eq_tsum, prEvent_eq_tsum_ite mx p]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases hp : p a
  · rw [ite_eq_left hp]
    calc Pr{let z ← mx}[z = a] * Pr{let y ← f a}[q y] ≤ Pr{let z ← mx}[z = a] * 1 := by
          gcongr; exact prEvent_le_one _
      _ = _ := mul_one _
  · rw [ite_eq_right hp, prEvent_eq_zero_of_forall_mem_support _ _ fun b hb hq ↦ hp (h a b hb hq), mul_zero]

/-- Events after a first draw, bounded draw by draw. -/
theorem pr_bind_mono_le {α β γ : Type} (mx : ProbComp α) (f : α → ProbComp β) (g : α → ProbComp γ)
    (q : β → Prop) (p : γ → Prop) (h : ∀ a ∈ support mx, Pr{let y ← f a}[q y] ≤ Pr{let y ← g a}[p y]) :
    Pr{let y ← mx >>= f}[q y] ≤ Pr{let y ← mx >>= g}[p y] := by
  rw [prEvent_bind_eq_tsum, prEvent_bind_eq_tsum]
  refine tsum_le_tsum fun a ↦ ?_
  by_cases ha : a ∈ support mx
  · gcongr
    exact h a ha
  · rw [prEvent_eq_zero_of_not_mem_support mx ha, zero_mul, zero_mul]

/-- A uniform coordinate is in `K` with probability at most `2^-128`. -/
theorem prEvent_oodCoord_range_le :
    Pr{let y ← $ᵗ Common.KState320}[oodCoord (state320Equiv.symm y) ∈ Set.range (algebraMap K E)] ≤
      1 / 2 ^ 128 :=
  (prEvent_mono _ _ _ fun _ hy ↦ (LeanPcs.ZkAlg.inK_iff _).mpr hy).trans prEvent_oodCoord_inK

end W

/-! ## `s` after `T`'s commitment -/

section T

attribute [local instance] tZkLayout

/-- `T`'s layout admits its shape. -/
theorem tValidL : ZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩

/-- **`s` after `T`'s masks, its two attempts and the chain state `⟨st, []⟩`**: from states of size at most `N`, an
event that implies `P s` has probability at most `commitBoundF` plus a uniform coordinate's of `P`. -/
theorem pr_tChal_le {γ : Type} {N : Nat} {σ : RomSim} {c : RomCache} (hσ : Sized N σ c) (st : Spec.Bytes)
    (hst : st.length = 32) (K' : Option (LazyCommitted tDataVars) → E × Chain → OracleComp LSpec γ)
    (Ev : (γ × RomSim) × RomCache → Prop) (P : E → Prop) {δ : ℝ≥0∞}
    (hK : ∀ made sc σ' c', ∀ z ∈ support (runR (K' made sc) σ' c'), Ev z → P sc.1)
    (hB : Pr{let y ← $ᵗ Common.KState320}[P (oodCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runR (lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2)))) >>=
        fun tMasks ↦ lazyCommit lazyOps (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate tMasks >>=
        fun made ↦ embedE (((⟨st, []⟩ : Chain).absorbAll
          [(rootHalves (digestBytes (made.getD (LazyCommitted.none tDataVars)).commitment.root)).1,
            (rootHalves (digestBytes (made.getD (LazyCommitted.none tDataVars)).commitment.root)).2,
            (made.getD (LazyCommitted.none tDataVars)).commitment.oodValue]).sampleWith envOps.perm) >>=
        fun sc ↦ K' made sc) σ c}[Ev z] ≤
      commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) N + δ := by
  rw [runR_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun zt hzt ↦ ?_
  have hsz : Sized N zt.1.2 zt.2 := by
    have := sized_of_mem_support_runS _ (lift_liftCoins_cost _) hσ zt hzt
    rwa [Nat.add_zero] at this
  have hlen : zt.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runR_liftCoins_val hzt)
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, zt.1.1 = [m₁, m₂] := by
    match zt.1.1, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [hm]
  refine le_trans ?_ (commit_chal_le hsz tValidL (@fakePick tZkLayout tDataVars) m₁ m₂ hst P hB)
  rw [runS_bind, runR_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun w _ ↦ ?_
  rw [runR_bind, embedE_sampleWith_lazy]
  exact pr_bind_le_of_support _ _ _ _ fun v z hz hev ↦ hK _ _ _ _ z hz hev

end T

/-! ## `s` on the honest run -/

section W2

attribute [local instance] wZkLayout Membership.Zk.W.w_facts

/-- `sized_of_mem_support_runS` on `runR`, for any computation (no unfolding of it). -/
theorem sized_of_mem_runR {α : Type} (X : OracleComp LSpec α) {Q N : Nat} {s : RomSim} {c : RomCache}
    (hX : Common.QueryCostAtMost X callCost Q) (h : Sized N s c) :
    ∀ w ∈ support (runR X s c), Sized (N + Q) w.1.2 w.2 :=
  sized_of_mem_support_runS X hX h

/-- **A step**: an event after it is bounded by its bound after each of the step's results. -/
theorem pr_step {α β : Type} (A : OracleComp LSpec α) (K : α → OracleComp LSpec β) (σ : RomSim) (c : RomCache)
    (E : (β × RomSim) × RomCache → Prop) {ε : ℝ≥0∞}
    (h : ∀ z ∈ support (runR A σ c), Pr{let w ← runR (K z.1.1) z.1.2 z.2}[E w] ≤ ε) :
    Pr{let w ← runR (A >>= K) σ c}[E w] ≤ ε := by
  rw [runR_bind]
  exact prEvent_bind_le_of_forall_le_of_support _ _ _ h

/-- `preAWith` after the first phase's start `g`: the index, the padding, `midWith`, the revealed values and the
verifier. -/
noncomputable def preAFrom (wc : WCommit) (g : GoodStart) : OracleComp LSpec Run := do
  let index ← indexL
  let padding ← padL
  let cols := columnsFrom g.1.2.1 padding.toArray
  let m ← midWith wc g.1.1 index
  let revealed := revealedAt deployedIndex cols.uC cols.vC m.s
  let r ← verifyL g.1.1 index m revealed
  return ⟨g, index, cols, m, revealed, r⟩

/-- `preAWith` is the first phase's start, then `preAFrom`. -/
theorem preAWith_eq (wc : WCommit) (start : OracleComp ESpec GoodStart) :
    preAWith wc start = embedE start >>= preAFrom wc := rfl

/-- The run from a start keeps the start. -/
theorem g_of_mem_runR_preAFrom {wc : WCommit} {g : GoodStart} {σ : RomSim} {c : RomCache}
    {z : (Run × RomSim) × RomCache} (hz : z ∈ support (runR (preAFrom wc g) σ c)) : z.1.1.g = g := by
  have hz' := mem_support_runR_fst hz
  simp only [preAFrom, midWith, padL, bind_assoc, pure_bind, mem_support_bind_iff, support_pure,
    Set.mem_singleton_iff] at hz'
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, _, -, he'⟩ := hz'
  rw [he']

/-- **The honest run of `hybT2`, from its start**: an event that holds only where the decision is not constant has
probability at most `ε`, if it has from every start of the first phase's run that is not constant, whose statement is
in the relation and well-formed, from the states of size `Q` that run leaves. -/
theorem pr_preA_le_of_start (start : OracleComp ESpec GoodStart) (Q : Nat)
    (hQ : StartBudget start (fun s ↦ s.1.2.2) Q) (Ev : (Run × RomSim) × RomCache → Prop)
    (hEv : ∀ z, Ev z → ¬ IsConst z.1.1.g) {ε : ℝ≥0∞}
    (h : ∀ zg ∈ support (runR (embedE start) (Common.SimState.init Common.KState320.zero) ∅),
      Sized Q zg.1.2 zg.2 → ¬ IsConst zg.1.1 →
      Relation zg.1.1.1.1 zg.1.1.1.2.1 ∧ Security.Membership.WellFormed zg.1.1.1.1 →
        Pr{let z ← runR (preAFrom wCommitLazy zg.1.1) zg.1.2 zg.2}[Ev z] ≤ ε) :
    Pr{let z ← runR (preAWith wCommitLazy start) (Common.SimState.init Common.KState320.zero) ∅}[Ev z] ≤ ε := by
  rw [preAWith_eq]
  refine pr_step _ _ _ _ _ fun zg hzg ↦ ?_
  have hg : Sized Q zg.1.2 zg.2 := by
    have := sized_of_mem_runR _ (embedE_cost callCost askE_callCost _ Q (hQ none).of_bind) sized_init zg hzg
    rwa [Nat.zero_add] at this
  by_cases hc : IsConst zg.1.1
  · refine (le_of_eq (prEvent_eq_zero_of_forall_mem_support _ _ fun z hz he ↦ hEv z he ?_)).trans zero_le
    rw [g_of_mem_runR_preAFrom hz]
    exact hc
  refine h zg hzg hg hc ?_
  rcases zg.1.1.2 with h | h
  · exact h
  · exact absurd h hc

/-- The calls before `s`: the first phase's, the index's commitment, `W`'s two attempts and `α`'s chain. -/
def sCalls (Q : Nat) : Nat := Q + commitCalls + 2 ^ 33 + (labelCalls + 2)

/-- **`s` on the honest run of `hybT2`**: after a first phase of at most `Q` calls, the decision is not constant and
`s` lies in a set `Bad α` (of uniform probability at most `δ` at every `α`) with probability at most
`commitBoundF … (sCalls Q) + δ`. -/
theorem pr_preA_s_le (start : OracleComp ESpec GoodStart) (Q : Nat) (hQ : StartBudget start (fun s ↦ s.1.2.2) Q)
    (Bad : E → E → Prop) {δ : ℝ≥0∞}
    (hB : ∀ a, Pr{let y ← $ᵗ Common.KState320}[Bad a (oodCoord (state320Equiv.symm y))] ≤ δ) :
    Pr{let z ← runR (preAWith wCommitLazy start) (Common.SimState.init Common.KState320.zero) ∅}[
      ¬ IsConst z.1.1.g ∧ Bad z.1.1.m.alpha z.1.1.m.s] ≤
        commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (sCalls Q) + δ := by
  refine pr_preA_le_of_start start Q hQ _ (fun z he ↦ he.1) fun zg hzg hg hc hrel ↦ ?_
  unfold preAFrom midWith padL
  simp only [bind_assoc, pure_bind]
  have hst : zg.1.1.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := claimBounded _ _ hrel.1 hrel.2
  refine pr_step _ _ _ _ _ fun zi hzi ↦ ?_
  have hi := sized_of_mem_runR _ (embedE_cost callCost askE_callCost _ _ indexCommit_cost) hg zi hzi
  generalize paddingCount = n
  refine pr_step _ _ _ _ _ fun zp hzp ↦ ?_
  have hp := sized_of_mem_runR _ (lift_liftCoins_cost (LeanPcs.draws n LeanPcs.uniformWord)) hi zp hzp
  refine pr_step _ _ _ _ _ fun zw hzw ↦ ?_
  have hw := sized_of_mem_runR _
    (lift_liftCoins_cost (draws zkAttempts (uniformTable (wDataVars + 2)))) hp zw hzw
  have hlen : zw.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runR_liftCoins_val hzw)
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, zw.1.1 = [m₁, m₂] := by
    match zw.1.1, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  refine pr_step _ _ _ _ _ fun zc hzc ↦ ?_
  have hcm := sized_of_mem_runR _
    (show Common.QueryCostAtMost (wCommitLazy zw.1.1) callCost (2 ^ 33) by
      rw [hm]; exact lazyCommit_two_cost wValidL _ m₁ m₂) hw zc hzc
  refine pr_step _ _ _ _ _ fun za hza ↦ ?_
  have ha := sized_of_mem_runR _ (embedE_cost callCost askE_callCost _ _ (alphaE_cost _ _ _)) hcm za hza
  obtain ⟨hac, hst32⟩ := alphaRun_chain hza
  have hsz : Sized (sCalls Q) za.1.2 za.2 := ha.mono (by
    have := blocks_label_le hst (indexComOf zi.1.1)
    unfold sCalls commitCalls
    omega)
  rw [hac]
  refine pr_tChal_le hsz _ hst32 _ _ (Bad za.1.1.1) (fun made sc σ' c' z hz he ↦ ?_) (hB _)
  have hz' := mem_support_runR_fst hz
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
  obtain ⟨_, -, he'⟩ := hz'
  rw [he'] at he
  exact he.2

/-! ## `FreshS` -/

set_option exponentiation.threshold 400 in
/-- **`T`'s `commitBoundF` in closed form**: for a first phase of fewer than `2^123` calls, at most
`2^-116 + Q / 2^198`. -/
theorem commitBoundF_s_le {Q : Nat} (hQ : Q < 2 ^ 123) :
    commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (sCalls Q) ≤
      ENNReal.ofReal (1 / 2 ^ 116 + Q / 2 ^ 198) := by
  have hh : tDataVars - 4 + Spec.Frame.logInvRate = 23 := rfl
  have hn : tDataVars = 26 := rfl
  rw [hh, hn]
  have hl : (labelCalls : ℝ) ≤ 2 ^ 80 := by
    have : labelCalls ≤ 2 ^ 80 := by
      unfold labelCalls Calls.blocks
      norm_num
    exact_mod_cast this
  have hN : ((sCalls Q : ℕ) : ℝ) ≤ Q + 2 ^ 81 := by
    unfold sCalls commitCalls
    push_cast
    linarith
  generalize sCalls Q = N at hN
  have hQr : (Q : ℝ) < 2 ^ 123 := by exact_mod_cast hQ
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have e : ∀ M, attemptBoundF 26 23 M =
      attemptBound 26 23 M + ((2 * M + 2 ^ 23 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
    intro M
    unfold attemptBoundF attemptBound
    ring
  have a : ∀ M, attemptBound 26 23 M ≤ ENNReal.ofReal (attemptErrorTight 26 M) := fun _ ↦
    attemptBound_le (by norm_num) (by norm_num)
  have a1 : attemptBound 26 23 N ≤ 1 := by
    refine (a N).trans (ENNReal.ofReal_le_one.mpr ?_)
    unfold attemptErrorTight
    push_cast
    linarith
  unfold commitBoundF
  calc attemptBoundF 26 23 N + attemptBound 26 23 N *
        (attemptBoundF 26 23 (N + 2 ^ 32) + attemptBound 26 23 (N + 2 ^ 32))
      ≤ attemptBoundF 26 23 N + (attemptBoundF 26 23 (N + 2 ^ 32) + attemptBound 26 23 (N + 2 ^ 32)) := by
        gcongr
        exact mul_le_of_le_one_left' a1
    _ ≤ ENNReal.ofReal (attemptErrorTight 26 N) + ENNReal.ofReal (((2 * N + 2 ^ 23 + 1 : ℕ) : ℝ) / 2 ^ 320) +
          (ENNReal.ofReal (attemptErrorTight 26 (N + 2 ^ 32)) +
            ENNReal.ofReal (((2 * (N + 2 ^ 32) + 2 ^ 23 + 1 : ℕ) : ℝ) / 2 ^ 320) +
            ENNReal.ofReal (attemptErrorTight 26 (N + 2 ^ 32))) := by
        rw [e, e, natCast_div_two_pow, natCast_div_two_pow]
        gcongr <;> exact a _
    _ = ENNReal.ofReal (attemptErrorTight 26 N + ((2 * N + 2 ^ 23 + 1 : ℕ) : ℝ) / 2 ^ 320 +
          (attemptErrorTight 26 (N + 2 ^ 32) + ((2 * (N + 2 ^ 32) + 2 ^ 23 + 1 : ℕ) : ℝ) / 2 ^ 320 +
            attemptErrorTight 26 (N + 2 ^ 32))) := by
        have t0 : ∀ M, 0 ≤ attemptErrorTight 26 M := fun M ↦ by unfold attemptErrorTight; positivity
        have d0 : ∀ M : ℕ, (0 : ℝ) ≤ (M : ℝ) / 2 ^ 320 := fun M ↦ by positivity
        rw [← ENNReal.ofReal_add (t0 _) (d0 _), ← ENNReal.ofReal_add (t0 _) (d0 _),
          ← ENNReal.ofReal_add (add_nonneg (t0 _) (d0 _)) (t0 _),
          ← ENNReal.ofReal_add (add_nonneg (t0 _) (d0 _)) (add_nonneg (add_nonneg (t0 _) (d0 _)) (t0 _))]
    _ ≤ ENNReal.ofReal (1 / 2 ^ 116 + Q / 2 ^ 198) := by
        refine ENNReal.ofReal_le_ofReal ?_
        unfold attemptErrorTight
        push_cast
        linarith

/-- `1 / 2^k` as a real. -/
theorem one_div_two_pow (k : Nat) : (1 : ℝ≥0∞) / 2 ^ k = ENNReal.ofReal (1 / 2 ^ k) := by
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_ofNat]

/-- **`s`'s bound for `FreshS`**: for a first phase of fewer than `2^122` calls, `commitBoundF` at `T`'s shape and a
coordinate in `K` are within `runError Q`. -/
theorem sBound_le {Q : Nat} (hQ : Q < 2 ^ 122) :
    commitBoundF tDataVars (tDataVars - 4 + Spec.Frame.logInvRate) (sCalls Q) + 1 / 2 ^ 128 ≤
      ENNReal.ofReal (runError Q) := by
  refine (add_le_add (commitBoundF_s_le (hQ.trans (by norm_num))) (one_div_two_pow 128).le).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hsq : 0 ≤ ((Q : ℝ) + 2 ^ 33) ^ 2 / 2 ^ 198 := by positivity
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  unfold runError Security.Membership.proofCalls
  push_cast
  linarith

/-- **`FreshS`, proved**: `s` is in `K` but rarely, within `runError Q`, with no hypothesis. -/
theorem freshS : FreshS := by
  intro start Q hQ
  rw [pr_preL_sInK, pr_runRom]
  by_cases hbig : 2 ^ 122 ≤ Q
  · refine (prEvent_le_one _).trans (ENNReal.one_le_ofReal.mpr ?_)
    have hQr : (2 : ℝ) ^ 122 ≤ Q := by exact_mod_cast hbig
    have hsq : 0 ≤ ((Q : ℝ) + 2 ^ 33) ^ 2 / 2 ^ 198 := by positivity
    unfold runError Security.Membership.proofCalls
    push_cast
    linarith
  · exact (pr_preA_s_le start Q hQ (fun _ s ↦ s ∈ Set.range (algebraMap K E))
      fun _ ↦ prEvent_oodCoord_range_le).trans (sBound_le (not_le.mp hbig))

end W2

/-- info: 'Membership.Zk.Compose.pr_tChal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pr_tChal_le

/-- info: 'Membership.Zk.Compose.commitBoundF_s_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms commitBoundF_s_le

/-- info: 'Membership.Zk.Compose.sBound_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms sBound_le

end Membership.Zk.Compose

end
