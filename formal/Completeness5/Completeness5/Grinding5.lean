-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsGrinding.lean` (today's protocol) to v5z; leanerVM
-- (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0,
-- `lean_vm/LeanVM/Protocol/Compile/Rom/Complete.lean`): the proof-of-work potential `powPot` and its step
-- (`powPot_stepF`, `powPot_append_inl`), the logged random oracle and its potential engine
-- (`prEvent_run_loggedRO_le_of_freshStepBound`, `prEvent_run_randomOracle_eq_loggedRO`), the bridge from a logged run
-- to the run at the log's answers (`simulateQ_look_of_mem_support`, `simulateQ_id_of_look`).
import Completeness5.Accept5
import E2ECompleteness.PcsGrinding
import E2ECompleteness.Regular

/-!
# v5c's grinding at non-degenerate challenges

**`rejectGood5_of_honest`**: in the two-call random-oracle model, v5c's staged run (`stagedRun5`) is rejected while
its challenges avoid the degenerate ones (`¬ BadV A S`: `α ∉ A`, and `s ∉ S α` when `T` is committed) with
probability at most `2^-304 + 2^-144`, from the block count `2^48` and the honest algebra (`HonestClaims5 A S`).

**The conic's `t`** (v5c) is drawn after `s` and must avoid `1 + s` (`1 + t + s ≠ 0`, the verifier's `Degenerate`):
a rejection at good `α, s` is a failed proof of work or this one value. It is charged on the log, as the proofs of
work are: a hash entry `(m, u)` with `m` the third challenge's input at some `s₂` and `1 + chal u + chal s₂ = 0`
(`tBadPot` counts them); a fresh hash query is such an entry with probability at most `2^64 / 2^256`, so the
potential rises by at most that per query, `2^48 · 2^-192 = 2^-144` in all (`εT5`), more than the `2^-192` the
chain's argument would give (`Chain5.lean`: it cannot see the third challenge's query inside the prover's tail).

A rejected run at non-degenerate challenges (`one_le_powPot_of_rejected5`): at the log's answers (`Ht`, `Ft`) the
stages ran (`StagesAt5`); off `α ∈ A` stage B did not fail (`stageB5_some`), so `T` was committed and `s` drawn; the
prover's reduction returned claims (`tailReduces5`); were the prover's tail to return a proof, the verifier would
accept it (`tailAccepts5`); so one of the three openings failed at its `17`-bit proof of work, every nonce below
`2^25` failing in the log (`one_le_powPot_of_proveClaim`): mumbai's potential is at least `1`, which happens with
probability at most `2^48 · (1 − 2^-17)^(2^25) ≤ 2^-304` (`grinding_le`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Rpm LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open LeanVM.Protocol.KeccakHash LeanVM.Protocol.Compile LeanVM.Protocol.Compile.Rom
open LeanVM.Protocol.Rom
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open E2ECompleteness (runAt grinding_le isTotalQueryBound_of_queryCostAtMost ro)
open E2ECompleteness.Pcs (look_bind look_pure look_callKeccak256 one_le_powPot_of_proveClaim)
open scoped ENNReal

set_option autoImplicit false

-- The membership circuit is a closed term of `2^22` rows: never evaluate it.
attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState

/-! ## The third challenge's bad entries -/

open Accept5

section TBad

variable (w : Secret) (coins : V5zCore.Coins5)

/-- **A bad hash entry**: the input is the third challenge's at some digest `d` (`tQuery5`) and its answer makes
`1 + t + s = 0` for `s = chal d`, `t = chal u`. -/
def TBadE (x : Bytes) (u : Digest) : Prop :=
  ∃ d, x = tQuery5 w coins d ∧ 1 + challengeOf u + challengeOf d = 0

open Classical in
/-- **The number of bad entries** in a log's hash queries. -/
noncomputable def tBadPot (ℓ : Log) : ℝ≥0∞ :=
  (((leftOf ℓ).countP fun e ↦ decide (TBadE w coins e.1 e.2) : ℕ) : ℝ≥0∞)

theorem tQuery5_inj {d d' : Digest} (h : tQuery5 w coins d = tQuery5 w coins d') : d = d' := by
  unfold tQuery5 at h
  have := List.append_inj h (by rw [E2ECompleteness.length_digestBytes, E2ECompleteness.length_digestBytes])
  exact E2ECompleteness.digestBytes_injective this.1

open Classical in
/-- The input of the third challenge's query at `d` has `d` as its digest, whatever the rest. -/
noncomputable def tDefault (x : Bytes) : Digest :=
  if h : ∃ d, x = tQuery5 w coins d then Classical.choose h else default

theorem tDefault_tQuery5 (d : Digest) : tDefault w coins (tQuery5 w coins d) = d := by
  have h : ∃ d', tQuery5 w coins d = tQuery5 w coins d' := ⟨d, rfl⟩
  simp only [tDefault, h, ↓reduceDIte]
  exact (tQuery5_inj w coins (Classical.choose_spec h)).symm

theorem tBadPot_nil : tBadPot w coins [] = 0 := by
  simp [tBadPot]

open Classical in
theorem tBadPot_append_inl (ℓ : Log) (e : Bytes × Digest) :
    tBadPot w coins (ℓ ++ [.inl e]) = (if TBadE w coins e.1 e.2 then 1 else 0) + tBadPot w coins ℓ := by
  simp only [tBadPot, leftOf_append, leftOf_inl, List.countP_append, List.countP_singleton]
  by_cases h : TBadE w coins e.1 e.2 <;> simp [h, add_comm]

theorem tBadPot_append_inr (ℓ : Log) (e : KeccakState × KeccakState) :
    tBadPot w coins (ℓ ++ [.inr e]) = tBadPot w coins ℓ := by
  simp [tBadPot, leftOf_append]

open Classical in
/-- **At most `2^64` answers make an entry bad.** -/
theorem card_tBad_le (x : Bytes) :
    ((Finset.univ.filter fun u : Digest ↦ TBadE w coins x u).card : ℝ≥0∞) ≤ 2 ^ 64 := by
  by_cases hx : ∃ d, x = tQuery5 w coins d
  · obtain ⟨d, rfl⟩ := hx
    have hsub : (Finset.univ.filter fun u : Digest ↦ TBadE w coins (tQuery5 w coins d) u) ⊆
        Finset.univ.filter fun u : Digest ↦ challengeOf u = 1 + challengeOf d := by
      intro u hu
      obtain ⟨d', hd', h0⟩ := (Finset.mem_filter.mp hu).2
      have := tQuery5_inj w coins hd'
      subst this
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
      linear_combination h0 - (1 + challengeOf d) * h2
    exact_mod_cast (Finset.card_le_card hsub).trans (E2ECompleteness.challengeOf_regular _)
  · have : (Finset.univ.filter fun u : Digest ↦ TBadE w coins x u) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun u _ ⟨d, hd, _⟩ ↦ hx ⟨d, hd⟩
    rw [this]
    simp

/-- A uniform average of a function plus a constant. -/
theorem avg_add_const_gen {R : Type} [Fintype R] [Nonempty R] (f : R → ℝ≥0∞) (c : ℝ≥0∞) :
    (∑ u, (f u + c)) / (Fintype.card R : ℝ≥0∞) = (∑ u, f u) / (Fintype.card R : ℝ≥0∞) + c := by
  have h0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : (Fintype.card R : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ENNReal.add_div]
  congr 1
  rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm (Fintype.card R : ℝ≥0∞)⁻¹, ENNReal.mul_inv_cancel h0 hT,
    one_mul]

/-- A uniform average of a constant plus a function. -/
theorem avg_const_add_gen {R : Type} [Fintype R] [Nonempty R] (c : ℝ≥0∞) (f : R → ℝ≥0∞) :
    (∑ u, (c + f u)) / (Fintype.card R : ℝ≥0∞) = c + (∑ u, f u) / (Fintype.card R : ℝ≥0∞) := by
  simp only [add_comm c]
  rw [avg_add_const_gen, add_comm]

/-- **The bad entries' potential at a hash query**: it rises by at most `2^64 / 2^256` in expectation. -/
theorem tBadPot_step_inl (w : Secret) (coins : V5zCore.Coins5) (ℓ : Log) (x : Bytes) :
    (∑ u : Digest, tBadPot w coins (ℓ ++ [.inl (x, u)])) / (Fintype.card Digest : ℝ≥0∞) ≤
      tBadPot w coins ℓ + 2 ^ 64 / 2 ^ 256 := by
  classical
  simp only [tBadPot_append_inl]
  rw [avg_add_const_gen, Finset.sum_boole, add_comm]
  refine add_le_add_right ?_ _
  rw [E2ECompleteness.card_digest_ennreal]
  exact ENNReal.div_le_div_right (card_tBad_le w coins x) _

/-- A hash answer in the log that is the third challenge's input at `d` with `1 + t + s = 0` is a bad entry. -/
theorem tBad_pos {ℓ : Log} {d u : Digest} (hu : lookH ℓ (tQuery5 w coins d) = some u)
    (h0 : 1 + challengeOf u + challengeOf d = 0) : 1 ≤ tBadPot w coins ℓ := by
  classical
  obtain ⟨i, hi, hmem, -⟩ := (pairLookup_eq_some_iff _ _ _).mp hu
  have hin : (tQuery5 w coins d, u) ∈ leftOf ℓ := by
    rw [← hmem]; exact List.getElem_mem hi
  have hpos : 0 < (leftOf ℓ).countP fun e ↦ decide (TBadE w coins e.1 e.2) :=
    List.countP_pos_iff.mpr ⟨_, hin, by simpa using ⟨d, rfl, h0⟩⟩
  unfold tBadPot
  exact Nat.one_le_cast.mpr hpos

/-- The hash function a log determines, with the third challenge's input answered by its own digest off the log. -/
noncomputable def htOf (ℓ : Log) : Bytes → Digest := fun x ↦ (lookH ℓ x).getD (tDefault w coins x)

theorem htOf_of_look {ℓ : Log} {x : Bytes} {u : Digest} (h : lookH ℓ x = some u) : htOf w coins ℓ x = u := by
  simp [htOf, h]

/-- **The third challenge is fine, or the log has its bad entry.** -/
theorem tOk_or_bad (ℓ : Log) (d : Digest) :
    TOk5 w coins (htOf w coins ℓ) d ∨ 1 ≤ tBadPot w coins ℓ := by
  by_cases hq : ∃ u, lookH ℓ (tQuery5 w coins d) = some u
  · obtain ⟨u, hu⟩ := hq
    by_cases h0 : 1 + challengeOf u + challengeOf d = 0
    · exact Or.inr (tBad_pos w coins hu h0)
    · left
      unfold TOk5
      rw [htOf_of_look w coins hu]
      exact h0
  · left
    have hn : lookH ℓ (tQuery5 w coins d) = none := by
      cases h : lookH ℓ (tQuery5 w coins d) with
      | none => rfl
      | some u => exact absurd ⟨u, h⟩ hq
    unfold TOk5
    have e : htOf w coins ℓ (tQuery5 w coins d) = d := by
      simp only [htOf, hn, Option.getD_none]
      exact tDefault_tQuery5 w coins d
    rw [e]
    intro h0
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    exact one_ne_zero (show (1 : E) = 0 by linear_combination h0 - challengeOf d * h2)

end TBad

set_option maxHeartbeats 1600000 in
/-- **A run rejected at non-degenerate challenges puts the potential at one**: a proof of work failed, or the third
challenge is the one bad value (a bad entry in the log). -/
theorem one_le_powPot_of_rejected5 {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    {ℓ : Log} {zz : Bool × (E × Option E)}
    (hz : simulateQ (lookImpl ℓ) (stagedRun5 stmt w coins) = some zz)
    (hrej : zz.1 = false) (hgood : ¬ BadV A S zz.2) :
    1 ≤ powPot Whir.queryGrindingBits nonceFuel ℓ + tBadPot w coins ℓ := by
  have hfuel : nonceFuel ≤ 2 ^ 64 := by norm_num [nonceFuel]
  have hfuel0 : nonceFuel ≠ 0 := by norm_num [nonceFuel]
  let Ht : Bytes → Digest := htOf w coins ℓ
  let Ft : KeccakState → KeccakState := fun s ↦ (lookF ℓ s).getD default
  have hHt : ∀ x u, lookH ℓ x = some u → Ht x = u := fun x u hx ↦ htOf_of_look w coins hx
  have hFt : ∀ s u, lookF ℓ s = some u → Ft s = u := fun s u hs ↦ by simp [Ft, hs]
  have hid : ∀ {β : Type} (oa : OracleComp KeccakCalls β) (r : β),
      simulateQ (lookImpl ℓ) oa = some r → runAt Ht Ft oa = r :=
    fun oa r h ↦ simulateQ_id_of_look ℓ Ht Ft hHt hFt oa r h
  unfold stagedRun5 stagedV at hz
  obtain ⟨x, hx, hz⟩ := look_bind hz
  obtain ⟨s₁, hs₁, hz⟩ := look_bind hz
  obtain ⟨o, ho, hz⟩ := look_bind hz
  have hB := hid _ _ ho
  rcases o with _ | y
  · -- Stage B failed: `α ∈ A`, against `hgood`.
    obtain rfl := look_pure hz
    exfalso
    obtain ⟨y, hy⟩ := stageB5_some hH hrel coins Ht Ft x.1 s₁ fun h ↦ hgood (Or.inl h)
    rw [hy] at hB
    cases hB
  obtain ⟨s₂, hs₂, hz⟩ := look_bind hz
  obtain ⟨v, hv, hz⟩ := look_bind hz
  obtain rfl := look_pure hz
  have hα : challengeOf s₁ ∉ A := fun h ↦ hgood (Or.inl h)
  have hs : challengeOf s₂ ∉ S (challengeOf s₁) := fun h ↦ hgood (Or.inr ⟨_, rfl, h⟩)
  have hst : StagesAt5 stmt w coins Ht Ft x s₁ y s₂ :=
    ⟨hid _ _ hx, hHt _ _ (look_callKeccak256 hs₁), hB, hHt _ _ (look_callKeccak256 hs₂)⟩
  rcases tOk_or_bad w coins ℓ s₂ with hT | hbad
  swap
  · exact le_trans hbad le_add_self
  · refine le_trans ?_ le_self_add
    unfold stageC5 at hv
    obtain ⟨o, ho, hv⟩ := look_bind hv
    rcases o with _ | π
    · -- The prover's tail failed: at an opening, the reduction returning claims.
      unfold proverTail5 at ho
      obtain ⟨o₀, h₀, ho⟩ := look_bind ho
      rcases o₀ with _ | r
      · exfalso
        obtain ⟨r, hr⟩ := tailReduces5 hH hrel coins Ht Ft hst hα hs hT
        rw [hid _ _ h₀] at hr
        cases hr
      obtain ⟨o₁, h₁, ho⟩ := look_bind ho
      rcases o₁ with _ | p₁
      · exact one_le_powPot_of_proveClaim hfuel hfuel0 h₁
      obtain ⟨o₂, h₂, ho⟩ := look_bind ho
      rcases o₂ with _ | p₂
      · exact one_le_powPot_of_proveClaim hfuel hfuel0 h₂
      obtain ⟨o₃, h₃, ho⟩ := look_bind ho
      rcases o₃ with _ | p₃
      · exact one_le_powPot_of_proveClaim hfuel hfuel0 h₃
      cases look_pure ho
    · -- The prover's tail returned a proof: the verifier accepts it, against `hrej`.
      exfalso
      have hver := hid _ _ hv
      have hacc := tailAccepts5 hH hrel coins Ht Ft hst hα hs hT π (hid _ _ ho)
      have hvt : v = true := hver.symm.trans hacc
      simp only at hrej
      rw [hvt] at hrej
      cases hrej

/-- **The grinding at non-degenerate challenges** (v5c): the staged run is rejected while its challenges avoid the
degenerate ones (`BadV A S`) with probability at most `εpow`. -/
def RejectGood5 (A : Finset E) (S : E → Finset E) (εpow : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ coins : V5zCore.Coins5,
    Pr{let z ← (simulateQ ro (stagedRun5 stmt w coins)).run' ∅}[z.1 = false ∧ ¬ BadV A S z.2] ≤ εpow

/-- **The third challenge's error**: `2^48` queries, each a bad entry with probability at most `2^64 / 2^256`. -/
theorem εT5_le : ((2 ^ 48 : ℕ) : ℝ≥0∞) * (2 ^ 64 / 2 ^ 256) ≤ (2 : ℝ≥0∞)⁻¹ ^ 144 := by
  have e1 : (2 : ℝ≥0∞) ^ 64 / 2 ^ 256 = 2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by
    rw [div_eq_mul_inv, ENNReal.inv_pow]
  rw [e1, Nat.cast_pow, Nat.cast_ofNat]
  refine le_of_eq ?_
  calc (2 : ℝ≥0∞) ^ 48 * (2 ^ 64 * (2 : ℝ≥0∞)⁻¹ ^ 256) = 2 ^ 112 * (2 : ℝ≥0∞)⁻¹ ^ 256 := by ring
    _ = (2 : ℝ≥0∞)⁻¹ ^ 144 := E2ECompleteness.two_pow_mul_inv_pow 112 144

set_option maxHeartbeats 1600000 in
/-- **`RejectGood5 A S (2^-304 + 2^-144)`**, from the block count `2^48` of the staged run and the honest algebra. -/
theorem rejectGood5_of_honest {A : Finset E} {S : E → Finset E}
    (hcost : ∀ stmt w coins, Common.QueryCostAtMost (stagedRun5 stmt w coins) hashBlocks (2 ^ 48))
    (hH : HonestClaims5 A S) : RejectGood5 A S ((2 : ℝ≥0∞)⁻¹ ^ 304 + (2 : ℝ≥0∞)⁻¹ ^ 144) := by
  intro stmt w hrel c
  have hfuel : nonceFuel ≤ 2 ^ 64 := by norm_num [nonceFuel]
  have hstep : LogFreshStepBound (fun ℓ ↦ powPot Whir.queryGrindingBits nonceFuel ℓ + tBadPot w c ℓ)
      (missProb Whir.queryGrindingBits ^ nonceFuel + 2 ^ 64 / 2 ^ 256) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x hx ↦ ?_, fun ℓ s hs' ↦ ?_⟩
    · simp only [powPot_append_inl]
      rw [avg_const_add_gen]
      have h := tBadPot_step_inl w c ℓ x
      refine le_trans (add_le_add le_rfl h) ?_
      rw [← add_assoc]
      exact add_le_add le_rfl le_add_self
    · simp only [tBadPot_append_inr]
      rw [avg_add_const_gen]
      have h := powPot_stepF (bits := Whir.queryGrindingBits) (fuel := nonceFuel) (by decide) (by decide) hfuel
        ((lookR_eq_none_iff ℓ s).mpr hs')
      refine le_trans (add_le_add h le_rfl) ?_
      rw [add_right_comm]
      exact add_le_add le_rfl le_self_add
  have e : Pr{let z ← (simulateQ ro (stagedRun5 stmt w c)).run' ∅}[z.1 = false ∧ ¬ BadV A S z.2] =
      Pr{let z ← (simulateQ loggedRO (stagedRun5 stmt w c)).run []}[
        z.1.1 = false ∧ ¬ BadV A S z.1.2] := by
    rw [StateT.run'_eq, prEvent_map]
    exact prEvent_run_randomOracle_eq_loggedRO _
      (fun (z : Bool × (E × Option E)) _ ↦ z.1 = false ∧ ¬ BadV A S z.2)
  rw [e]
  refine (prEvent_run_loggedRO_le_of_freshStepBound hstep _ (2 ^ 48)
    (isTotalQueryBound_of_queryCostAtMost (hcost stmt w c)) []
    (fun (z : Bool × (E × Option E)) _ ↦ z.1 = false ∧ ¬ BadV A S z.2)
    fun z hz hev ↦ ?_).trans ?_
  · have hlook := (simulateQ_look_of_mem_support _ [] z hz).2 z.2 (List.prefix_refl _)
    exact one_le_powPot_of_rejected5 hH hrel c hlook hev.1 hev.2
  · rw [powPot_nil, tBadPot_nil, zero_add, zero_add, mul_add]
    exact add_le_add grinding_le εT5_le

/-! ## Axioms -/

/-- info: 'PcsQuotient5.one_le_powPot_of_rejected5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.one_le_powPot_of_rejected5

/-- info: 'PcsQuotient5.rejectGood5_of_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.rejectGood5_of_honest

end PcsQuotient5
