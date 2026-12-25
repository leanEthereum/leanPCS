module

public import Recursion.Complete.Needs.ChainGame
public import Recursion.Complete.Needs.ChainReads
public import Recursion.Complete.Needs.ChainV
public import Recursion.Complete.Needs.Bound
import Pi2.Sound.ChainGame
import PcsUse.Games
import PcsUse.Basic

/-!
# The chain's degenerate events: what each fold gives

Before π2's prover (`pre0`), the record starts with π1's setup commitment's facts and the claim is π2's
(`alwaysR_pre0`). **`ChainFold`**: what the chain's bound takes of a fold: its bad answers, at most
`2^exp + (mul · |H| + add) · 2^64` given `|H|` evaluations before, and after π1's proof the chain's degenerate events
leaving a capacity collision or a fresh bad answer in the record. **`chainValues`**: D8t's, with `rBad`
(`2^157 + (2N + 1) · 2^64`, `card_rBad_le`, `card_alphaBad_le`): its degenerate events are hits (`alwaysR_after0`), a
hit a capacity collision or a fresh answer in `rBad` (`hitV_hit`, `hit_bad`). The block fold's is `chainBlock`
(`Needs.ChainBlockProb`), the bound from either `Needs.ChainNeeds`.
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 Spec.Field Spec.LeanIsa
open PcsUse (Always FreshBad)
open Security.Frame (recorded)
open Security.Recursion
open LeanPcs (PermutationTranscript)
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
def PreR (r : Except NOut B0) (T : LeanPcs.PermutationTranscript) : Prop :=
  (∀ e, r = .error e → ¬ ChainEv d program e) ∧
    ∀ b, r = .ok b → Spec.Pi2.publicInputOf (claimOf b.choice).bytes = some b.publicInput ∧
      ∃ Tc, Tc <+: T ∧
        Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) b.setup.pi1 Tc

theorem preR_error {e : NOut} {s : Stop} (hs : e.stop = some s) (hv : s ≠ .verify) (T : LeanPcs.PermutationTranscript) :
    PreR d program (.error e) T := by
  refine ⟨fun e' he' ⟨_, _, h⟩ ↦ ?_, fun b hb ↦ by cases hb⟩
  cases he'
  rcases h with h | ⟨h, -⟩
  · exact hv (Option.some.inj (hs.symm.trans h))
  · rw [hs] at h
    cases h

theorem preR_ok {b : B0} {T Tc : LeanPcs.PermutationTranscript}
    (hp : Spec.Pi2.publicInputOf (claimOf b.choice).bytes = some b.publicInput) (hpre : Tc <+: T)
    (hc : Pi2.Sound.CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) b.setup.pi1
      Tc) : PreR d program (.ok b) T := by
  refine ⟨fun _ he ↦ (by cases he), fun _ hb ↦ ?_⟩
  cases hb
  exact ⟨hp, Tc, hpre, hc⟩

/-- **Before π2's prover, recorded.** -/
theorem alwaysR_pre0 (adversary : Setup → Security.Rpm.Comp CompletenessChoice) :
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
      next publicInput hpi =>
        obtain ⟨Tc, hpre, hc⟩ := hz st rfl
        exact alwaysR_pure _ (preR_ok d program (b := ⟨st, choice, pi1, publicInput⟩) hpi
          (hpre.trans (List.prefix_append _ _)) hc)

theorem HitV.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hV : HitV T c) : HitV T'
    c :=
  let ⟨lab, P, reads, wc, qc, w, d0, d1, d2, d3, d0', sts, hreads, h0, h1, h2, h3, h0', hch, hv⟩ := hV
  ⟨lab, P, reads, wc, qc, w, d0, d1, d2, d3, d0', sts, hreads, h0.mono h, h1.mono h, h2.mono h, h3.mono h,
    h0'.mono h, hch.mono h, hv⟩

open Classical in
/-- **What the chain's bound takes of a fold**: its bad answers `rBad`, at most `2^exp + (mul · |H| + add) · 2^64` after
`|H|` evaluations (the exponent at most `159`, `mul ≤ 3`, `add ≤ 2`) when the degenerate `α`s are at most `2^26`, and,
on every recorded path after π1's proof from a run before it (`PreR`), a chain event leaving a capacity collision or a
fresh bad answer in the record. -/
structure ChainFold (F : Fold) where
  /-- The bad answers. -/
  rBad : Spec.Recursion.Deployment → Spec.KeccakVm.Program → PcsUse.BadSet
  /-- Their number's exponent, `|H|`'s factor and the extra answers. -/
  exp : ℕ
  mul : ℕ
  add : ℕ
  exp_le : exp ≤ 159
  mul_le : mul ≤ 3
  add_le : add ≤ 2
  card : ∀ (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program),
    (∀ s, (Pi2.Complete.alphaBad (Security.Recursion.circuitAt d s)).card ≤ 2 ^ 26) →
    ∀ (H : PcsUse.Evals) (m : Bytes),
      Fintype.card {e // rBad d program H m e} ≤ 2 ^ exp + (mul * H.length + add) * 2 ^ 64
  after : Deployed F → WitnessNonzero F → ∀ d ∈ deployments F, ∀ (program : Spec.KeccakVm.Program) (b : B0)
    (T : LeanPcs.PermutationTranscript), PreR d program (.ok b) T →
    AlwaysR (after0 d b) fun r T' ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad (T ++ T') ∨ FreshBad (rBad d program) (T ++ T')

/-- **D8t's chain after π1's proof**: a chain event is a capacity collision or a fresh bad answer of the record. -/
theorem alwaysR_after0_values (hd : Deployed .values) (hdd : d ∈ deployments .values) (b : B0)
    (T : LeanPcs.PermutationTranscript) (hb : PreR d program (.ok b) T) :
    AlwaysR (after0 d b) fun r T' ↦
      ChainEv d program (mergeE r) → PcsUse.CapBad (T ++ T') ∨ FreshBad (rBad d program) (T ++ T') := by
  obtain ⟨hP, Tc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts d hdd b.setup
  have hr : (instOf d b).spec.reads = [.hash, .hash, .hash] := hd.reads d hdd b.setup.pi1
  have hf : (instOf d b).spec.fold = .values := hd.fold d hdd b.setup.pi1
  have hl : (instOf d b).spec.logRow = 3 := hd.logRow d hdd b.setup.pi1
  have hreads : (readsOf d b).length = 120 := plan_reads_length _ _ (hd.reads d hdd b.setup.pi1)
  have hl3 : (instOf d b).circuit.logRow = 3 := hl
  have hcirc : (instOf d b).circuit = Security.Recursion.circuitAt d b.setup.pi1 := rfl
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

/-- **D8t's chain**: `rBad`, at most `2^157 + (2 |H| + 1) · 2^64`. -/
def chainValues : ChainFold .values where
  rBad := rBad
  exp := 157
  mul := 2
  add := 1
  exp_le := by norm_num
  mul_le := by norm_num
  add_le := by norm_num
  card := card_rBad_le
  after hd _ d hdd program := alwaysR_after0_values d program hd hdd

end Recursion.Complete

end
