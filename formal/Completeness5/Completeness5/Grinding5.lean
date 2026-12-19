-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsGrinding.lean` (today's protocol) to v5z; leanerVM
-- (https://github.com/Verified-zkEVM/leanerVM, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0,
-- `lean_vm/LeanVM/Protocol/Compile/Rom/Complete.lean`): the proof-of-work potential `powPot` and its step
-- (`powPot_stepF`, `powPot_append_inl`), the logged random oracle and its potential engine
-- (`prEvent_run_loggedRO_le_of_freshStepBound`, `prEvent_run_randomOracle_eq_loggedRO`), the bridge from a logged run
-- to the run at the log's answers (`simulateQ_look_of_mem_support`, `simulateQ_id_of_look`).
import Completeness5.Accept5
import E2ECompleteness.PcsGrinding

/-!
# v5z's grinding at non-degenerate challenges

**`rejectGood5_of_honest`**: in the two-call random-oracle model, v5z's staged run (`stagedRun5`) is rejected while
its challenges avoid the degenerate ones (`¬ BadV A S`: `α ∉ A`, and `s ∉ S α` when `T` is committed) with
probability at most `2^-304`, from the block count `2^48` and the honest algebra (`HonestClaims5 A S`).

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

/-- **A run rejected at non-degenerate challenges puts the potential at one.** -/
theorem one_le_powPot_of_rejected5 {A : Finset E} {S : E → Finset E} (hH : HonestClaims5 A S)
    {stmt : Statement} {w : Secret} (hrel : Relation stmt w) (coins : V5zCore.Coins5)
    {ℓ : Log} {zz : Bool × (E × Option E)}
    (hz : simulateQ (lookImpl ℓ) (stagedRun5 stmt w coins) = some zz)
    (hrej : zz.1 = false) (hgood : ¬ BadV A S zz.2) :
    1 ≤ powPot Whir.queryGrindingBits nonceFuel ℓ := by
  have hfuel : nonceFuel ≤ 2 ^ 64 := by norm_num [nonceFuel]
  have hfuel0 : nonceFuel ≠ 0 := by norm_num [nonceFuel]
  let Ht : Bytes → Digest := fun x ↦ (lookH ℓ x).getD default
  let Ft : KeccakState → KeccakState := fun s ↦ (lookF ℓ s).getD default
  have hHt : ∀ x u, lookH ℓ x = some u → Ht x = u := fun x u hx ↦ by simp [Ht, hx]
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
  unfold stageC5 at hv
  obtain ⟨o, ho, hv⟩ := look_bind hv
  rcases o with _ | π
  · -- The prover's tail failed: at an opening, the reduction returning claims.
    unfold proverTail5 at ho
    obtain ⟨o₀, h₀, ho⟩ := look_bind ho
    rcases o₀ with _ | r
    · exfalso
      obtain ⟨r, hr⟩ := tailReduces5 hH hrel coins Ht Ft hst hα hs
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
    have hacc := tailAccepts5 hH hrel coins Ht Ft hst hα hs π (hid _ _ ho)
    have hvt : v = true := hver.symm.trans hacc
    simp only at hrej
    rw [hvt] at hrej
    cases hrej

/-- **The grinding at non-degenerate challenges** (v5z): the staged run is rejected while its challenges avoid the
degenerate ones (`BadV A S`) with probability at most `εpow`. -/
def RejectGood5 (A : Finset E) (S : E → Finset E) (εpow : ℝ≥0∞) : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ coins : V5zCore.Coins5,
    Pr{let z ← (simulateQ ro (stagedRun5 stmt w coins)).run' ∅}[z.1 = false ∧ ¬ BadV A S z.2] ≤ εpow

/-- **`RejectGood5 A S 2^-304`**, from the block count `2^48` of the staged run and the honest algebra. -/
theorem rejectGood5_of_honest {A : Finset E} {S : E → Finset E}
    (hcost : ∀ stmt w coins, Common.QueryCostAtMost (stagedRun5 stmt w coins) hashBlocks (2 ^ 48))
    (hH : HonestClaims5 A S) : RejectGood5 A S ((2 : ℝ≥0∞)⁻¹ ^ 304) := by
  intro stmt w hrel c
  have hfuel : nonceFuel ≤ 2 ^ 64 := by norm_num [nonceFuel]
  have hstep : LogFreshStepBound (powPot Whir.queryGrindingBits nonceFuel)
      (missProb Whir.queryGrindingBits ^ nonceFuel) := by
    rw [logFreshStepBound_iff]
    refine ⟨fun ℓ x _ ↦ ?_, fun ℓ s hs' ↦ ?_⟩
    · simp only [powPot_append_inl]
      exact (avg_le_of_le fun _ ↦ le_rfl).trans le_self_add
    · exact powPot_stepF (by decide) (by decide) hfuel ((lookR_eq_none_iff ℓ s).mpr hs')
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
  · rw [powPot_nil, zero_add]
    exact grinding_le

/-! ## Axioms -/

/-- info: 'PcsQuotient5.one_le_powPot_of_rejected5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.one_le_powPot_of_rejected5

/-- info: 'PcsQuotient5.rejectGood5_of_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.rejectGood5_of_honest

end PcsQuotient5
