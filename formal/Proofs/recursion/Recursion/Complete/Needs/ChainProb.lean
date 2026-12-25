module

public import Recursion.Complete.Needs.ChainGame
public import Recursion.Complete.Needs.ChainReads
public import Recursion.Complete.Needs.ChainV
public import Recursion.Complete.Needs.Bound
import Pi2.Sound.ChainGame
import PcsUse.Games
import PcsUse.Basic

/-!
# The chain's degenerate events, bounded

Before π2's prover (`pre0`), the record starts with π1's setup commitment's facts and the claim is π2's
(`alwaysR_pre0`); after it, the chain's degenerate events are hits (`alwaysR_after0`), and a hit is a capacity
collision or a fresh answer in `rBad` (`hitV_hit`, `hit_bad`): `always_chain`. With at most `2^157 + (2N + 1) · 2^64`
bad answers at `N = Q + 2^35` calls (`card_rBad_le`, `card_alphaBad_le`), **`chainNeeds_of`**: `ChainNeeds` from
`Deployed` and the staged experiment's calls (`CostN`).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics
open PcsUse (Always FreshBad)
open Security.Frame (recorded)
open Security.Recursion
open LeanVM (PermutationTranscript)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw mergeE)

/-- **The degenerate `α`s are at most `2^26`** at `2^24` positions and public terms at most. -/
theorem card_alphaBad_le {c : Circuit} (h24 : c.logN ≤ 24) (hj : c.publicTerms.length ≤ 2 ^ 24) :
    (Pi2.Complete.alphaBad c).card ≤ 2 ^ 26 := by
  unfold Pi2.Complete.alphaBad
  have hn : 2 ^ c.logN ≤ 2 ^ 24 := Nat.pow_le_pow_right (by norm_num) h24
  have hpt : (VerifierSpec.of c).portTerms =
      (c.publicTerms.filter fun t ↦ !t.value.isZero).map fun t ↦ (⟨t.tag, t.value⟩ : PortTerm) := rfl
  refine ((Finset.card_union_le _ _).trans (add_le_add ((Finset.card_union_le _ _).trans
    (add_le_add Finset.card_image_le Finset.card_image_le)) (List.toFinset_card_le _))).trans ?_
  rw [Finset.card_range, List.length_map, hpt, List.length_map]
  have := (List.length_filter_le (fun t : PublicTerm ↦ !t.value.isZero) c.publicTerms).trans hj
  omega

variable (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)

/-- **What the run holds before π2's prover**: a stop not the chain's, or a claim of π2's form and π1's setup
commitment's facts at a prefix of the record. -/
def PreR (r : Except NOut B0) (T : PermutationTranscript) : Prop :=
  (∀ e, r = .error e → ¬ ChainEv d program e) ∧
    ∀ b, r = .ok b → Spec.Pi2.publicInputOf (claimOf b.2.1).bytes = some b.2.2.2 ∧
      ∃ Tc, Tc <+: T ∧
        Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) b.1.pi1 Tc

theorem preR_error {e : NOut} {s : Stop} (hs : e.stop = some s) (hv : s ≠ .verify) (T : PermutationTranscript) :
    PreR d program (.error e) T := by
  refine ⟨fun e' he' ⟨_, _, h⟩ ↦ ?_, fun b hb ↦ by cases hb⟩
  cases he'
  rcases h with h | ⟨h, -⟩
  · exact hv (Option.some.inj (hs.symm.trans h))
  · rw [hs] at h
    cases h

theorem preR_ok {b : B0} {T Tc : PermutationTranscript}
    (hp : Spec.Pi2.publicInputOf (claimOf b.2.1).bytes = some b.2.2.2) (hpre : Tc <+: T)
    (hc : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) b.1.pi1
      Tc) : PreR d program (.ok b) T := by
  refine ⟨fun _ he ↦ (by cases he), fun _ hb ↦ ?_⟩
  cases hb
  exact ⟨hp, Tc, hpre, hc⟩

/-- **Before π2's prover, recorded.** -/
theorem alwaysR_pre0 (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysR (pre0 d program adversary) (PreR d program) := by
  unfold pre0
  refine alwaysR_lift_bind (R := fun z T ↦ ∀ st, z = some st → ∃ Tc, Tc <+: T ∧
      Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) st.pi1 Tc)
    _ ?_ fun z T hz ↦ ?_
  · refine (Pi2.Sound.always_recorded_setup_pi1 d program
      (Pi2.Sound.always_honestCommitment_facts _ _)).mono fun p hp st hst ↦ ?_
    obtain ⟨L1, L2, hL, hc⟩ := hp st hst
    refine ⟨LeanPcs.commitQueries L1, ?_, hc st.pi1 rfl⟩
    rw [hL, PcsUse.commitQueries_append]
    exact List.prefix_append _ _
  rcases z with _ | st
  · exact alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun _ _ _ ↦
      alwaysR_throw _ (preR_error d program rfl (by decide) _)
  · dsimp only
    refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun choice T1 _ ↦ ?_
    refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun o T2 _ ↦ ?_
    rcases o with _ | pi1
    · exact alwaysR_throw _ (preR_error d program rfl (by decide) _)
    · dsimp only
      split
      · exact alwaysR_throw _ (preR_error d program rfl (by decide) _)
      · rename_i publicInput hpi
        obtain ⟨Tc, hpre, hc⟩ := hz st rfl
        exact alwaysR_pure _ (preR_ok d program (b := (st, choice, pi1, publicInput)) hpi
          (hpre.trans (List.prefix_append _ _)) hc)

theorem HitV.mono {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hV : HitV T c) : HitV T' c :=
  let ⟨lab, P, reads, wc, qc, w, d0, d1, d2, d3, d0', sts, hreads, h0, h1, h2, h3, h0', hch, hv⟩ := hV
  ⟨lab, P, reads, wc, qc, w, d0, d1, d2, d3, d0', sts, hreads, h0.mono h, h1.mono h, h2.mono h, h3.mono h,
    h0'.mono h, hch.mono h, hv⟩

/-- **The staged experiment's chain events are capacity collisions or fresh bad answers of its record.** -/
theorem alwaysR_chain (hd : Deployed .values) (hdd : d ∈ deployments .values)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    AlwaysR (expN d program adversary) fun r T ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad T ∨ FreshBad (rBad d program) T := by
  unfold expN
  refine alwaysR_bind (alwaysR_pre0 d program adversary) (fun e T h hc ↦ absurd hc (h.1 e rfl))
    fun b T hb ↦ ?_
  obtain ⟨hP, Tc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts d hdd b.1
  have hr : (instOf d b).spec.reads = [.hash, .hash, .hash] := hd.reads d hdd b.1.pi1
  have hf : (instOf d b).spec.fold = .values := hd.fold d hdd b.1.pi1
  have hl : (instOf d b).spec.logRow = 3 := hd.logRow d hdd b.1.pi1
  have hreads : (readsOf d b).length = 120 := plan_reads_length _ _ (hd.reads d hdd b.1.pi1)
  have hl3 : (instOf d b).circuit.logRow = 3 := hl
  have hcirc : (instOf d b).circuit = Security.Recursion.circuitAt d b.1.pi1 := rfl
  refine (alwaysR_after0 d program b hr hf hl hreads hP).mono fun r T' h hch ↦ ?_
  by_contra hno
  rw [not_or] at hno
  have sub : ∀ e ∈ T', e ∈ T ++ T' := fun _ he ↦ List.mem_append_right _ he
  have hit : HitA (T ++ T') (instOf d b).circuit ∨ HitT (T ++ T') (instOf d b).circuit := by
    rcases h hch with hV | hA
    · exact hitV_hit (d := d) (program := program) hfacts.shape hfacts.logN_ge hfacts.logN_le hl3 hno.1 hno.2
        (hV.mono sub)
    · exact Or.inl (hA.mono sub)
  rw [hcirc] at hit
  rcases hit_bad d program hc (hpre.trans (List.prefix_append _ _)) hit with h' | h'
  · exact hno.1 h'
  · exact hno.2 h'

/-- **The staged experiment's chain events, recorded.** -/
theorem always_chain (hd : Deployed .values) (hdd : d ∈ deployments .values)
    (adversary : Setup → Rpm.Comp CompletenessChoice) :
    Always (recorded (gameN d program adversary)) fun p ↦ ChainEv d program p.1 →
      PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ FreshBad (rBad d program) (LeanPcs.commitQueries p.2) := by
  rw [PcsUse.recorded_map]
  exact PcsUse.always_map (alwaysR_chain d program hd hdd adversary)

/-- **The staged experiment's calls**: at most `Q + 2^35` for an adversary of `Q`. -/
def CostN : Prop :=
  ∀ d ∈ deployments .values, ∀ (program : Spec.KeccakVm.Program) (adversary : Setup → Rpm.Comp CompletenessChoice)
    (Q : ℕ), Budget adversary Q → (gameN d program adversary).QueryCostAtMost Rpm.permutationCallCost (Q + 2 ^ 35)

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The chain's arithmetic. -/
theorem chainArith (q : ℚ) (hq : 0 ≤ q) :
    q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 157 + (2 * q + 1) * 2 ^ 64) / 2 ^ 320 + q ^ 2 / 2 ^ 508) ≤
      q / 2 ^ 160 + q ^ 2 / 2 ^ 250 := by
  have e : q * (2 * q) / 2 ^ 512 + q ^ 2 / 2 ^ 508 + (q * (2 ^ 157 + (2 * q + 1) * 2 ^ 64) / 2 ^ 320 +
      q ^ 2 / 2 ^ 508) = q * (1 / 2 ^ 163 + 1 / 2 ^ 256) + q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 2 / 2 ^ 256) := by
    ring
  rw [e]
  have h1 : q * (1 / 2 ^ 163 + 1 / 2 ^ 256) ≤ q / 2 ^ 160 := by
    rw [div_eq_mul_one_div q (2 ^ 160)]
    exact mul_le_mul_of_nonneg_left (by norm_num) hq
  have h2 : q ^ 2 * (2 / 2 ^ 512 + 2 / 2 ^ 508 + 2 / 2 ^ 256) ≤ q ^ 2 / 2 ^ 250 := by
    rw [div_eq_mul_one_div (q ^ 2) (2 ^ 250)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (sq_nonneg q)
  linarith

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- **`ChainNeeds`**, from `Deployed` and the staged experiment's calls: capacity collisions (`PcsUse.capBad_le`) and
fresh answers in `rBad` (`PcsUse.fresh_le`). -/
theorem chainNeeds_of (hd : Deployed .values) (hcost : CostN) : ChainNeeds := by
  intro d hdd program adversary Q hb
  have hA : ∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26 := fun s ↦
    have hf := hd.facts d hdd ⟨s, default, default⟩
    card_alphaBad_le hf.logN_le hf.pubJ_le
  have hc := hcost d hdd program adversary Q hb
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_chain d program hd hdd adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨ FreshBad (rBad d program) (LeanPcs.commitQueries p.2))
    fun p hp hm ↦ hp hm).trans ?_
  refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ hc)
    (PcsUse.fresh_le _ hc (rBad d program) (b := 2 ^ 157 + (2 * (Q + 2 ^ 35) + 1) * 2 ^ 64) fun L m hL ↦ ?_)).trans ?_)
  · refine (card_rBad_le d program hA L m).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ ?_) _)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hL.le) 1
  · refine le_of_eq_of_le ?_ (chainArith ((Q : ℚ) + 2 ^ 35) (by positivity))
    push_cast
    ring

end Recursion.Complete

end
