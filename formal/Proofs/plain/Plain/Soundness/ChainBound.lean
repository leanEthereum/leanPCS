-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Adapted from
-- `Proofs/membership/Membership/Soundness/ChainBound.lean`, for v5p at `2^23` rows and any circuit.
module

public import Plain.Soundness.ChainWords
public import Membership.Soundness.ChainBound
public import PcsUse.Budget

/-!
# The chain's bound

**`chain_le`**: a challenge in its bad set (`ChainHit`) is, in the recorded capped experiment's transcript, a capacity
collision (`PcsUse.CapBad`), a bad answer (`allBad`) or a bad rate answer (`wideBad`; `chainHit_bad`): the challenges
are the answers to the four chain calls the verifier made (`always_experimentC`; `t`, `r` the last one's rate), each
born after the one before (`PcsUse.TranscriptChain.born_before`, `chain_born_order`); at the birth of the challenge's
message, the evaluations before it find the earlier messages (`PcsUse.TranscriptChain.prevOf_eq`), name the statement
(`stOfLabel_label`, the plain label), the roots (membership's `rootAt_msg`, `oodAt_msg`) and the stream
(`streamOf_msg`), so the bad sets read the chain's context (`ctxA_born` to `ctxT_born`), and the words the extractor
reads under the commitments are the sole survivors there (`mem_survOf`, off the late fits `lateBad`); so `α`'s or
`s`'s answer is in `chainBad`, the last step's first rate answer in `wideBad`. `PcsUse.capBad_le`, `PcsUse.fresh_le`
with `card_allBad_le`, `PcsUse.fresh_budget_le` with `card_lateBad_le` and the potential `PcsUse.Ood.latePot`, and
`PcsUse.Rate.freshRate_le` with `card_wideBad_le`, on at most `gameCalls Q` calls, give `chainTerm Q + stateTerm Q`
and some of `modelTerm Q`, at the bad sets' sizes.
-/

@[expose] public section

open Security

namespace Plain.Soundness

open PcsUse.Chain (Born born_of_answer not_bad_of_born)
open PcsUse.TranscriptChain (ChainRun stateOf chalOf born_before prevOf_eq)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol LeanPcs.Field Spec.Plain
open Membership.Soundness (length_msg take_msg take_msg_tagged rootAt oodAt streamOf survOf rootAt_msg oodAt_msg
  streamOf_msg answersOf_of_chainRun commitQueries_prefix length_halvesRoot length_iv memNamed chainCountOf wideCountOf)
open PcsUse (FreshBad answersOf)
open Spec.LeanPcs (Digest320)
open Security.Membership (badT badR oodCount)
open Plain.Model (gameCalls badAlpha badS chainCount chainTerm stateTerm)

/-! ## The statement a plain label names -/

/-- **The statement a plain label names is the statement.** -/
theorem stOfLabel_label (index : Spec.LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    stOfLabel (plainLabel index st) = st := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hm, hp⟩, -⟩ := h
  obtain ⟨msg, piop⟩ := st
  dsimp only at hm hp
  set P : Bytes := plainName ++ iv index ++ [piop.length.toUInt8, msg.length.toUInt8] with hPdef
  have hP : P.length = 60 := by
    simp [hPdef, length_name, length_iv]
  have e : plainLabel index ⟨msg, piop⟩ = P ++ (piop ++ msg) := by
    simp only [plainLabel, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, hPdef,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [stOfLabel, e]
  congr 1
  · rw [show 92 = 60 + 32 by rfl, ← List.drop_drop, List.drop_left' hP, List.drop_left' hp,
      List.take_of_length_le hm.le]
  · rw [List.drop_left' hP, List.take_left' hp]

/-! ## The contexts at the chain's messages -/

section Ctx

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshBad (allBad bad₁ bad₂) T)
include hf

/-- **The chain's messages are born in order**: the label's, `α`'s, `s`'s and the last step's, each starting with
the state of the one before. -/
theorem chain_born_order {xℓ wB tB xs : Bytes} {d0 dα ds dt : Digest320} {k0 kα ks kt : ℕ}
    (b0 : Born T (xℓ ++ [LeanPcs.chainTag]) d0 k0) (bα : Born T (stateOf d0 ++ wB ++ [LeanPcs.chainTag]) dα kα)
    (bs : Born T (stateOf dα ++ tB ++ [LeanPcs.chainTag]) ds ks)
    (bt : Born T (stateOf ds ++ xs ++ [LeanPcs.chainTag]) dt kt) : k0 < kα ∧ kα < ks ∧ ks < kt := by
  have l40 : ∀ (d : Digest320) (b : Bytes), 40 ≤ (stateOf d ++ b).length :=
    fun d b ↦ by rw [length_msg]; omega
  exact ⟨born_before hf allBad_of_state b0 bα (l40 _ _) (take_msg _ _),
    born_before hf allBad_of_state bα bs (l40 _ _) (take_msg _ _),
    born_before hf allBad_of_state bs bt (l40 _ _) (take_msg _ _)⟩

/-- A message born at `k` with an answer in the chain's bad set at the evaluations before it is a bad answer: none on
a transcript with no bad answer. -/
theorem not_chalBad_of_born {x : Bytes} {d : Digest320} {k : ℕ} (b : Born T (x ++ [LeanPcs.chainTag]) d k)
    (h : ChalBad bad₁ bad₂ (LeanPcs.pcsEvaluations (T.take k)) x (chalOf d)) : False := by
  refine not_bad_of_born hf b (Or.inl ?_)
  show ChalBad bad₁ bad₂ _ (x ++ [LeanPcs.chainTag]).dropLast (chalOf d)
  rwa [List.dropLast_concat]

/-- **`α`'s context**, after the label's message `xℓ` is born: the statement it names and the root `α`'s message
names. -/
theorem ctxA_born {xℓ : Bytes} {d0 : Digest320} {k0 j : ℕ}
    (b0 : Born T (xℓ ++ [LeanPcs.chainTag]) d0 k0) (h0 : k0 < j) {wB : Bytes} {rW : Digest320}
    (hrW : rootAt (stateOf d0 ++ wB) = some rW) :
    ctxA (LeanPcs.pcsEvaluations (T.take j)) (stateOf d0 ++ wB) =
      some ⟨stOfLabel xℓ, rW, oodAt (stateOf d0 ++ wB), 0, rW, oodAt (stateOf d0 ++ wB), 0, []⟩ := by
  simp only [ctxA, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state b0 h0, hrW,
    List.dropLast_concat]
  rfl

/-- **`s`'s context**, after the label's and `α`'s messages are born: the statement, `W`'s root, `α`, and the root
`s`'s message names. -/
theorem ctxS_born {xℓ wB tB : Bytes} {d0 dα : Digest320} {k0 kα j : ℕ}
    (b0 : Born T (xℓ ++ [LeanPcs.chainTag]) d0 k0)
    (bα : Born T (stateOf d0 ++ wB ++ [LeanPcs.chainTag]) dα kα) (h0 : k0 < j) (hα : kα < j)
    {rW rT : Digest320} (hrW : rootAt (stateOf d0 ++ wB) = some rW) (hrT : rootAt (stateOf dα ++ tB) = some rT) :
    ctxS (LeanPcs.pcsEvaluations (T.take j)) (stateOf dα ++ tB) =
      some ⟨stOfLabel xℓ, rW, oodAt (stateOf d0 ++ wB), chalOf dα, rT, oodAt (stateOf dα ++ tB), 0, []⟩ := by
  simp only [ctxS, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state bα hα,
    take_msg_tagged, prevOf_eq hf allBad_of_state b0 h0, List.dropLast_concat, hrW, hrT]
  rfl

/-- **The last step's context**, after the label's, `α`'s and `s`'s messages are born: the statement, the roots,
`α`, `s` and the stream the three messages carry. -/
theorem ctxT_born {xℓ wB tB xs : Bytes} {d0 dα ds : Digest320} {k0 kα ks j : ℕ}
    (b0 : Born T (xℓ ++ [LeanPcs.chainTag]) d0 k0)
    (bα : Born T (stateOf d0 ++ wB ++ [LeanPcs.chainTag]) dα kα)
    (bs : Born T (stateOf dα ++ tB ++ [LeanPcs.chainTag]) ds ks) (h0 : k0 < j) (hα : kα < j)
    (hs : ks < j) {rW rT : Digest320} (hrW : rootAt (stateOf d0 ++ wB) = some rW)
    (hrT : rootAt (stateOf dα ++ tB) = some rT) :
    ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ xs) =
      some ⟨stOfLabel xℓ, rW, oodAt (stateOf d0 ++ wB), chalOf dα, rT, oodAt (stateOf dα ++ tB), chalOf ds,
        streamOf (stateOf d0 ++ wB) (stateOf dα ++ tB) (stateOf ds ++ xs)⟩ := by
  simp only [ctxT, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state bs hs,
    take_msg_tagged, prevOf_eq hf allBad_of_state bα hα, prevOf_eq hf allBad_of_state b0 h0,
    List.dropLast_concat, hrW, hrT]
  rfl

end Ctx

/-! ## A challenge in its bad set is a bad answer -/

section Main

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop}

/-- **A challenge in its bad set is a capacity collision, a bad answer, or a bad rate answer** of the transcript of
the setup's, the adversary's and the verifier's calls: `α`'s and `s`'s on digests (`allBad`), the last step's `t` and
`r` on its rate answer (`wideBad`). -/
theorem chainHit_bad {o : TraceOutcome} {Lv : Rpm.Log} (hr : VerifierRuns (LeanPcs.commitQueries Lv) o)
    (h : ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r o) :
    PcsUse.CapBad (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      FreshBad (allBad bad₁ bad₂) (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      FreshBad lateBad (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      PcsUse.Rate.FreshRateBad (wideBad bad₃t bad₃r) (LeanPcs.commitQueries (o.log ++ Lv)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hc, hf, hl, hwb⟩ := hno
  obtain ⟨hacc, v, W, Tw, hv, hW, hTw, hbad⟩ := h
  obtain ⟨v', hv', hi, hin, -, hrd, hcl, -⟩ := view_of_accepted hacc
  rw [hv] at hv'
  cases hv'
  obtain ⟨input, hin', hcr, -, -⟩ := hr v.index v.reads hi hrd
  rw [hin] at hin'
  cases hin'
  obtain ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, wRoot, tRoot, hp, hwr, htr, d0, dα, ds, a, h0, hα, hs,
    hwide, hch⟩ := hcr
  obtain ⟨-, -, hwf, w0', w1', wOod', t0', t1', tOod', x', c', sum', nU', nV', wRoot', tRoot', hs', -, hw, ht', hcm⟩ :=
    claimsOfInput_spec hcl
  rw [hp] at hs' hwf
  simp only [List.cons.injEq] at hs'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hs'
  obtain rfl : wRoot = wRoot' := Option.some.inj (hwr.symm.trans hw)
  obtain rfl : tRoot = tRoot' := Option.some.inj (htr.symm.trans ht')
  have hwf' : st.wellFormed = true := hwf
  have hw40 := length_halvesRoot hwr
  have ht40 := length_halvesRoot htr
  set xs : Bytes := [x, c, sum, nU, nV].flatMap elementBytes
  -- the transcript and the four calls' answers
  set T := LeanPcs.commitQueries (o.log ++ Lv)
  have ans : ∀ {y : Bytes} {d : Digest320}, ChainRun (LeanPcs.commitQueries Lv) y d →
      answersOf T (y ++ [LeanPcs.chainTag]) = some d := answersOf_of_chainRun hc hf
  obtain ⟨k0, b0⟩ := born_of_answer hf (ans h0)
  obtain ⟨kα, bα⟩ := born_of_answer hf (ans hα)
  obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs)
  obtain ⟨kt, bt⟩ := born_of_answer hf (ans hwide.chainRun)
  obtain ⟨o0, o1, o2⟩ := chain_born_order hf b0 bα bs bt
  obtain ⟨hlog, htc⟩ := commitQueries_prefix o.log Lv
  -- the roots and the words
  have hrootα := rootAt_msg d0 hw40 wOod
  have hroots := rootAt_msg dα ht40 tOod
  rw [hcm] at hW hTw
  have hlen : ∀ (d : Digest320) {r : Bytes}, r.length = 40 → ∀ u : E,
      (stateOf d ++ (r ++ elementBytes u)).length = 104 :=
    fun d r hr u ↦ by rw [length_msg, List.length_append, hr, Base.Keccak.length_elementBytes]
  have memW : ∀ j, kα ≤ j → j ≤ T.length →
      W ∈ survOf shapeW (LeanPcs.pcsEvaluations (T.take j)) (Spec.LeanPcs.digestOfBytes wRoot)
        (oodAt (stateOf d0 ++ (wRoot ++ elementBytes wOod))) :=
    fun j h1 h2 ↦ mem_survOf hf hl (by simpa [List.append_assoc] using bα) (hlen d0 hw40 wOod) (by simp [memShapes])
      hrootα h1 h2 hlog htc (by rw [oodAt_msg d0 hw40]; exact hW)
  have memT : ∀ j, ks ≤ j → j ≤ T.length →
      Tw ∈ survOf shapeT (LeanPcs.pcsEvaluations (T.take j)) (Spec.LeanPcs.digestOfBytes tRoot)
        (oodAt (stateOf dα ++ (tRoot ++ elementBytes tOod))) :=
    fun j h1 h2 ↦ mem_survOf hf hl (by simpa [List.append_assoc] using bs) (hlen dα ht40 tOod) (by simp [memShapes])
      hroots h1 h2 hlog htc (by rw [oodAt_msg dα ht40]; exact hTw)
  have hstream := streamOf_msg d0 dα ds (wOod := wOod) (tOod := tOod) (x := x) (c' := c) (sum := sum) (nU := nU)
    (nV := nV) hwr htr
  have ctxT_eq : ∀ j, kt ≤ j → ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ xs) =
      some ⟨st, Spec.LeanPcs.digestOfBytes wRoot, oodAt (stateOf d0 ++ (wRoot ++ elementBytes wOod)), chalOf dα,
        Spec.LeanPcs.digestOfBytes tRoot, oodAt (stateOf dα ++ (tRoot ++ elementBytes tOod)), chalOf ds,
        [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩ := fun j hj ↦ by
    rw [ctxT_born hf b0 bα bs ((o0.trans o1).trans o2 |>.trans_le hj) ((o1.trans o2).trans_le hj) (o2.trans_le hj)
      hrootα hroots, stOfLabel_label v.index hwf', hstream]
  -- the challenges
  rw [hch] at hbad
  have hpar : v.parsed = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) := hp
  rw [hpar] at hbad
  dsimp only at hbad
  rcases hbad with h1 | h2 | h34
  · exact not_chalBad_of_born hf bα (Or.inl ⟨hlen d0 hw40 wOod,
      ⟨st, Spec.LeanPcs.digestOfBytes wRoot, oodAt (stateOf d0 ++ (wRoot ++ elementBytes wOod)), 0,
        Spec.LeanPcs.digestOfBytes wRoot, oodAt (stateOf d0 ++ (wRoot ++ elementBytes wOod)), 0, []⟩,
      by rw [ctxA_born hf b0 o0 hrootα, stOfLabel_label v.index hwf'], W, memW kα le_rfl bα.lt.le, h1⟩)
  · refine not_chalBad_of_born hf bs (Or.inr ⟨hlen dα ht40 tOod,
      ⟨st, Spec.LeanPcs.digestOfBytes wRoot, oodAt (stateOf d0 ++ (wRoot ++ elementBytes wOod)), chalOf dα,
        Spec.LeanPcs.digestOfBytes tRoot, oodAt (stateOf dα ++ (tRoot ++ elementBytes tOod)), 0, []⟩,
      by rw [ctxS_born hf b0 bα (o0.trans o1) o1 hrootα hroots, stOfLabel_label v.index hwf'], W,
      memW ks o1.le bs.lt.le, Tw, memT ks le_rfl bs.lt.le, h2⟩)
  · -- the last step: its first rate answer is the wide run's, in `wideBad`
    set m : Bytes := stateOf ds ++ xs ++ [LeanPcs.chainTag]
    obtain ⟨t, ht, rfl⟩ := hwide
    have hrun : PcsUse.Rate.rateAnswersOf T m = some t.1 :=
      PcsUse.Rate.rateAnswersOf_of_run hc (ht.mono fun _ hp ↦ PcsUse.FwdIn.mono
        (fun _ ↦ PcsUse.mem_commitQueries_append_right) hp)
    have hafter := bt.after
    rw [PcsUse.Rate.answersOf_eq_map] at hafter
    obtain ⟨a', ha', -⟩ := Option.map_eq_some_iff.mp hafter
    have e : a' = t.1 := Option.some.inj ((PcsUse.Rate.rateAnswersOf_take_le ha').symm.trans hrun)
    subst e
    have hbefore := bt.before
    rw [PcsUse.Rate.answersOf_eq_map, Option.map_eq_none_iff] at hbefore
    refine hwb ⟨kt, bt.lt, m, t.1, ha', hbefore, by simp [m], ?_, ?_⟩
    · rw [List.dropLast_concat, length_msg]
      simp [xs, Base.Keccak.length_elementBytes]
    · have hctx := ctxT_eq kt le_rfl
      rw [PcsUse.Rate.pcsEvaluations_eq_map] at hctx
      have hm : m.dropLast = stateOf ds ++ xs := List.dropLast_concat
      refine ⟨_, hm ▸ hctx, ?_⟩
      rw [← PcsUse.Rate.pcsEvaluations_eq_map]
      exact ⟨W, memW kt (o1.trans o2).le bt.lt.le, Tw, memT kt o2.le bt.lt.le, h34⟩

end Main

/-! ## The bound -/

/-- The rounds' count is `chainCount`: `α`'s and `s`'s on digests, `t`'s and `r`'s on the rate. -/
theorem chainCountOf_deployed :
    chainCountOf badAlpha badS +
      wideCountOf badT badR = chainCount := by
  unfold chainCountOf wideCountOf chainCount
  ring

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
/-- The chain's arithmetic: `fresh_le`'s, `fresh_budget_le`'s and `freshRate_le`'s linear terms are the chain's and
the states'. -/
theorem chain_arith (Q : ℕ) :
    ((gameCalls Q : ℕ) : ℚ) *
        (((chainCountOf badAlpha badS + 4 * 3655) * 2 ^ 128 +
          (7 * gameCalls Q + 2) : ℕ) : ℚ) / 2 ^ 320 +
      ((gameCalls Q : ℕ) : ℚ) * ((2 * (2 * 86 * 2 ^ 128 * 28) : ℕ) : ℚ) / 2 ^ 320 +
      ((gameCalls Q : ℕ) : ℚ) *
        ((wideCountOf badT badR * 2 ^ 896 : ℕ) : ℚ) / 2 ^ 1088 =
      chainTerm Q + stateTerm Q := by
  rw [chainTerm, ← chainCountOf_deployed]
  unfold stateTerm oodCount
  push_cast
  ring

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 2048 in
open Classical in
/-- **The chain's bound**, for bad sets of `badAlpha`, `badS`, `badT` and `badR` values. -/
theorem chain_le (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop)
    (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ badAlpha)
    (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ badS)
    (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ badT)
    (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ badR)
    (sigma : Array Nat) (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentT sigma adversary)) (ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r) ≤
      chainTerm Q + stateTerm Q +
        ((((gameCalls Q : ℕ) : ℚ) * ((2 * gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          ((gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
          3 * (((gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) := by
  refine (Pr_capped sigma adversary _ fun o h ↦ h.1).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_experimentC sigma adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (allBad bad₁ bad₂) (LeanPcs.commitQueries p.2) ∨
      FreshBad lateBad (LeanPcs.commitQueries p.2) ∨
      PcsUse.Rate.FreshRateBad (wideBad bad₃t bad₃r) (LeanPcs.commitQueries p.2)) fun p hp hm ↦ ?_).trans ?_
  · obtain ⟨Lv, hL, hr⟩ := hp
    rw [hL]
    exact chainHit_bad hr hm
  · have h1 := PcsUse.fresh_le _ (experimentC_cost sigma hb) (allBad bad₁ bad₂)
      (b := (chainCountOf badAlpha badS + 4 * 3655) * 2 ^ 128 +
        (7 * gameCalls Q + 2)) fun L m hL ↦ by
        refine (card_allBad_le h₁ h₂ L m).trans ?_
        have : L.length ≤ gameCalls Q := hL.le
        omega
    have h2 := PcsUse.fresh_budget_le _ (experimentC_cost sigma hb) lateBad
      (fun H m ↦ PcsUse.Ood.lateCap memNamed memShapes (2 * 86 * 2 ^ 128) (H.map Prod.fst) m)
      (PcsUse.Ood.latePot memNamed memShapes (2 * 86 * 2 ^ 128)) (2 * (2 * 86 * 2 ^ 128 * 28)) card_lateBad_le
      (by simp [PcsUse.Ood.latePot])
      (fun H m hm ↦ PcsUse.Ood.lateCap_add_latePot_le memNamed memShapes memNamed_shape _ hm)
      (fun ks m _ ↦ PcsUse.Ood.latePot_cons_le memNamed memShapes memNamed_shape _ m ks)
    have h3 := PcsUse.Rate.freshRate_le _ (experimentC_cost sigma hb) (wideBad bad₃t bad₃r)
      (b := wideCountOf badT badR * 2 ^ 896)
      fun L m _ ↦ card_wideBad_le h₃ h₄ L m
    have h0 := PcsUse.capBad_le _ (experimentC_cost sigma hb)
    have e := chain_arith Q
    refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add h0 ((PcsUse.Pr_run_or_le _ _ _).trans
      (add_le_add h1 ((PcsUse.Pr_run_or_le _ _ _).trans (add_le_add h2 h3))))).trans (le_of_eq ?_))
    rw [← e]
    ring

end Plain.Soundness

end
