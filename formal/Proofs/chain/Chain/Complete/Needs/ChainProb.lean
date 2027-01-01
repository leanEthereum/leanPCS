module

public import Chain.Complete.Needs.ChainGame
public import Chain.Sound.Openings
import Pi2.Sound.ChainGame
import PcsUse.Games
import PcsUse.Basic
public import Chain.Complete.Needs.ChainReads
public import Chain.Complete.Needs.ChainV
public import Chain.Complete.End
public import Chain.Complete.Needs.ChainRuns

/-!
# The chain's degenerate events at a target for each fold

The degenerate `α`s are at most `2^26` (`card_alphaBad_le`). `ChainFold` is what the chain's bound takes of a fold, and
`chainValues` gives it at the values fold.
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

section

open Spec Spec.Pi2
open PcsUse (Always FreshBad)
open LeanPCS.Security.Frame (recorded)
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

theorem HitV.mono {T T' : LeanPcs.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {c : Circuit} (hV : HitV T c) : HitV T'
    c :=
  let ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d0', sts, hreads, h0, h1, h3, h0', hch, hv⟩ := hV
  ⟨lab, P, reads, wc, qc, w, d0, r1, d3, d0', sts, hreads, h0.mono h, h1.mono h, h3.mono h, h0'.mono h, hch.mono h,
    hv⟩

end

open Spec Spec.Pi2
open PcsUse (Always FreshBad)
open LeanPCS.Security.Frame (recorded)
open Security.Middle
open LeanPCS.Security.Recursion (Setup)
open LeanPcs (PermutationTranscript)
open PcsUse.Honest (AlwaysR alwaysR_bind alwaysR_lift_bind alwaysR_pure alwaysR_throw mergeE)

variable (T : Target)

theorem preR_error {e : NOut} {s : Stop} (hs : e.stop = some s) (hv : s ≠ .verify)
    (R : LeanPcs.PermutationTranscript) : PreR T (.error e) R := by
  refine ⟨fun e' he' ⟨_, h⟩ ↦ ?_, fun b hb ↦ by cases hb⟩
  cases he'
  rcases h with h | ⟨h, -⟩
  · exact hv (Option.some.inj (hs.symm.trans h))
  · rw [hs] at h
    cases h

theorem preR_ok {b : B0} {R Rc : LeanPcs.PermutationTranscript} (hp : PreOk b) (hcf : ClaimFacts b.claim)
    (hpre : Rc <+: R) (hc : Pi2.Sound.CommitFacts T.shape T.words b.setup.fixed Rc) : PreR T (.ok b) R := by
  refine ⟨fun _ he ↦ (by cases he), fun _ hb ↦ ?_⟩
  cases hb
  exact ⟨hp, hcf, Rc, hpre, hc⟩

/-- Before π2's prover, recorded. -/
theorem alwaysR_pre0 (d : Deployment) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    AlwaysR (pre0 d T base a) (PreR T) := by
  unfold pre0
  refine alwaysR_lift_bind (R := fun z R ↦ ∀ st, z = some st → ∃ Rc, Rc <+: R ∧
      Pi2.Sound.CommitFacts T.shape T.words st.fixed Rc) _ ?_ fun z R hz ↦ ?_
  · refine (T.always_recorded_setup_split (Pi2.Sound.always_honestCommitment_facts _ _)).mono
      fun p hp st hst ↦ ?_
    obtain ⟨-, L1, L2, hL, hc⟩ := hp st hst
    refine ⟨LeanPcs.commitQueries L1, ?_, hc st.fixed rfl⟩
    rw [hL, PcsUse.commitQueries_append]
    exact List.prefix_append _ _
  rcases z with _ | st
  · exact alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun _ _ _ ↦
      alwaysR_throw _ (preR_error T rfl (by decide) _)
  · dsimp only
    refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun c R1 _ ↦ ?_
    split
    · exact alwaysR_throw _ (preR_error T rfl (by decide) _)
    · split
      · exact alwaysR_throw _ (preR_error T rfl (by decide) _)
      · refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun o R2 _ ↦ ?_
        rcases o with _ | proof
        · exact alwaysR_throw _ (preR_error T rfl (by decide) _)
        · refine alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun _ R3 _ ↦
            alwaysR_lift_bind (R := fun _ _ ↦ True) _ (PcsUse.Chain.always_true _) fun _ R4 _ ↦ ?_
          split
          · exact alwaysR_throw _ (preR_error T rfl (by decide) _)
          · split
            · exact alwaysR_throw _ (preR_error T rfl (by decide) _)
            · next publicInput hpi =>
              obtain ⟨Rc, hpre, hc⟩ := hz st rfl
              exact alwaysR_pure _ (preR_ok T (b := ⟨st, claimOf d c.1, proof, publicInput⟩) hpi
                (claimOf_facts d c.1) (hpre.trans (List.prefix_append _ _)) hc)

open Classical in
/-- What the chain's bound takes of a fold. Its bad answers `rBad` are at most
`2^exp + mul · |H| + add` after `|H|` evaluations when the degenerate `α`s are at most `2^26`. On every recorded path
after M's proof from a run before it (`PreR`), a chain event leaves a capacity collision or a fresh bad answer in the
record. -/
structure ChainFold (F : Fold) where
  /-- The bad answers. -/
  rBad : Target → PcsUse.BadSet
  /-- Their number's exponent, `|H|`'s factor and the extra answers. -/
  exp : ℕ
  mul : ℕ
  add : ℕ
  exp_le : exp ≤ 159
  mul_le : mul ≤ 6
  add_le : add ≤ 2
  card : ∀ T : Target, (∀ s, (Pi2.Complete.alphaBad (T.circuitAt s)).card ≤ 2 ^ 26) →
    ∀ (H : PcsUse.Evals) (m : Bytes), Fintype.card {e // rBad T H m e} ≤ 2 ^ exp + (mul * H.length + add)
  after : ∀ T : Target, T.fold = F → Deployed T → WitnessNonzero T → ∀ (b : B0) (R : LeanPcs.PermutationTranscript),
    PreR T (.ok b) R → AlwaysR (after0 T b) fun r R' ↦
      ChainEv (mergeE r) → PcsUse.CapBad (R ++ R') ∨ FreshBad (rBad T) (R ++ R')

/-- D8t's chain after M's proof. A chain event is a capacity collision or
a fresh bad answer of the record. -/
theorem alwaysR_after0_values (hF : T.fold = .values) (hd : Deployed T) (b : B0) (R : LeanPcs.PermutationTranscript)
    (hb : PreR T (.ok b) R) :
    AlwaysR (after0 T b) fun r R' ↦
      ChainEv (mergeE r) → PcsUse.CapBad (R ++ R') ∨ FreshBad (rBad T) (R ++ R') := by
  obtain ⟨hP, hcf, Rc, hpre, hc⟩ := hb.2 b rfl
  have hfacts := hd.facts b.setup
  have hr : (instOf T b).spec.reads = [.hash, .hash, .hash] := hd.reads b.setup.fixed
  have hf : (instOf T b).spec.fold = .values := (hd.fold b.setup.fixed).trans hF
  have hl : (instOf T b).spec.logRow = 3 := (hd.logRow b.setup.fixed).trans (by rw [hF]; rfl)
  have hreads : (readsOf T b).length = 120 := plan_reads_length _ _ (hd.reads b.setup.fixed)
  have hl3 : (instOf T b).circuit.logRow = 3 := hl
  have hcirc : (instOf T b).circuit = T.circuitAt b.setup.fixed := rfl
  refine (alwaysR_after0 T b hr hf hl hreads hP hcf).mono fun r R' h hch ↦ ?_
  by_contra hno
  rw [not_or] at hno
  have sub : ∀ e ∈ R', e ∈ R ++ R' := fun _ he ↦ List.mem_append_right _ he
  have hit : HitA (R ++ R') (instOf T b).circuit ∨ Chain.Complete.HitT (R ++ R') (instOf T b).circuit := by
    rcases h hch with hV | hA
    · exact hitV_hit (T := T) hfacts.shape hfacts.logN_ge hfacts.logN_le hl3 hno.1 hno.2 (hV.mono sub)
    · exact Or.inl (hA.mono sub)
  rw [hcirc] at hit
  rcases hit_bad T hc (hpre.trans (List.prefix_append _ _)) hit with h' | h'
  · exact hno.1 h'
  · exact hno.2 h'

/-- D8t's chain, `rBad`, at most `2^157 + 2 |H| + 1`. -/
def chainValues : ChainFold .values where
  rBad := rBad
  exp := 157
  mul := 2
  add := 1
  exp_le := by norm_num
  mul_le := by norm_num
  add_le := by norm_num
  card := card_rBad_le
  after T hF hd _ := alwaysR_after0_values T hF hd

end Chain.Complete

end
