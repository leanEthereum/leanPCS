module

public import Membership.Soundness.ChainWords
public import Membership.Soundness.OodCount
public import PcsUse.Budget

/-!
# The chain's bound

**`chain_le`**: a challenge in its bad set (`ChainHit`) is, in the recorded capped experiment's transcript, a capacity
collision (`PcsUse.CapBad`) or a bad answer (`allBad`, `chainHit_bad`): the challenges are the answers to the five
SHAKE256-320 calls the verifier made (`always_experimentC`), each born after the one before
(`PcsUse.ShakeChain.born_before`, `chain_born_order`); at the birth of the challenge's message, the evaluations before
it find the earlier messages (`PcsUse.ShakeChain.prevOf_eq`), name the statement (`stOfLabel_label`), the roots
(`rootAt_pend`) and the stream (`streamOf_pend`), so the bad sets read the chain's context (`ctxA_born` to
`ctxR_born`), and the words the extractor reads under the commitments are the sole survivors there (`mem_survOf`,
off the late fits `lateBad`); so the answer is in `chainBad`. `PcsUse.capBad_le`, `PcsUse.fresh_le` with
`card_allBad_le` and `PcsUse.fresh_budget_le` with `card_lateBad_le` and the potential `latePot`, on at most
`gameCalls Q` calls, give `chainTerm Q + stateTerm Q` and some of `modelTerm Q`, at the deployed bad sets' sizes.
-/

@[expose] public section

open Security

namespace Membership.Soundness

open PcsUse.Chain (Born born_of_answer not_bad_of_born)
open PcsUse.ShakeChain (SRun stateOf chalOf length_stateOf born_before prevOf_eq)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol LeanPcs.Field
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)
open Security.Membership (proofCalls)

/-! ## A chain message's bytes -/

theorem take_pend (xs : List E) (i : ℕ) (hi : i < xs.length) :
    ((pend xs).drop (8 + 32 * i)).take 24 = elementBytes xs[i] := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    have hx : (List.replicate 8 (0 : UInt8) ++ elementBytes x).length = 32 := by simp
    have hp : pend (x :: xs) = (List.replicate 8 (0 : UInt8) ++ elementBytes x) ++ pend xs := by
      simp [pend]
    rw [hp]
    rcases i with _ | i
    · simp
    · rw [show 8 + 32 * (i + 1) = 32 + (8 + 32 * i) by ring, ← List.drop_drop, List.drop_left' hx]
      exact ih i (by simpa using hi)

theorem scalarAt_pend {st : Bytes} (hst : st.length = 40) (xs : List E) (i : ℕ) (hi : i < xs.length) :
    scalarAt (st ++ pend xs) i = xs[i] := by
  unfold scalarAt
  rw [show 48 + 32 * i = 40 + (8 + 32 * i) by ring, ← List.drop_drop, List.drop_left' hst, take_pend xs i hi]
  exact Base.Keccak.elementOfBytes_elementBytes _

theorem rootAt_pend {st : Bytes} (hst : st.length = 40) (w0 w1 : E) (rest : List E) :
    rootAt (st ++ pend (w0 :: w1 :: rest)) = (halvesRoot (w0, w1)).map Spec.LeanPcs.digestOfBytes := by
  unfold rootAt
  rw [scalarAt_pend hst _ 0 (by simp), scalarAt_pend hst _ 1 (by simp)]
  rfl

theorem streamOf_pend {a b c : Bytes} (ha : a.length = 40) (hb : b.length = 40) (hc : c.length = 40)
    (w0 w1 wOod t0 t1 tOod x c' sum nU nV : E) :
    streamOf (a ++ pend [w0, w1, wOod]) (b ++ pend [t0, t1, tOod]) (c ++ pend [x, c', sum, nU, nV]) =
      [w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV] := by
  simp [streamOf, scalarAt_pend ha, scalarAt_pend hb, scalarAt_pend hc]

/-- A chain message is `40 + 32 · |xs|` bytes long. -/
theorem length_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).length = 40 + 32 * xs.length := by
  rw [List.length_append, length_stateOf, length_pend]

/-- The first `40` bytes of a chain message are the state. -/
theorem take_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).take 40 = stateOf d :=
  List.take_left' (length_stateOf d)

/-- Appending the SHAKE tag keeps the first `40` bytes. -/
theorem take_tagged {x : Bytes} (hx : 40 ≤ x.length) : (x ++ [LeanPcs.shakeTag]).take 40 = x.take 40 :=
  List.take_append_of_le_length hx

/-- **The statement a label names is the statement.** -/
theorem stOfLabel_label (index : Spec.LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    stOfLabel (label index st) = st := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hy, hr⟩, hp⟩, -⟩ := h
  obtain ⟨y, root, piop⟩ := st
  dsimp only at hy hr hp
  set P : Bytes := name ++ Spec.LeanPcs.digestBytes index.root ++ elementBytes index.oodValue ++
    [piop.length.toUInt8, (y ++ root).length.toUInt8] with hPdef
  have hP : P.length = 80 := by
    simp [hPdef, length_name, LeanPcs.digestBytes_length]
  have e : label index ⟨y, root, piop⟩ = P ++ (piop ++ (y ++ root)) := by
    simp only [label, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, Statement.msg, hPdef,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [stOfLabel, e]
  congr 1
  · rw [show 112 = 80 + 32 by rfl, ← List.drop_drop, List.drop_left' hP, List.drop_left' hp, List.take_left' hy]
  · rw [show 136 = 80 + (32 + 24) by rfl, ← List.drop_drop, List.drop_left' hP, ← List.drop_drop,
      List.drop_left' hp, List.drop_left' hy, List.take_of_length_le hr.le]
  · rw [List.drop_left' hP, List.take_left' hp]

/-! ## The contexts at the chain's messages -/

/-- A chain message, tagged, starts with its state. -/
theorem take_msg_tagged (d : Digest320) (xs : List E) :
    (stateOf d ++ pend xs ++ [LeanPcs.shakeTag]).take 40 = stateOf d := by
  rw [take_tagged (by rw [length_msg]; omega), take_msg]

/-- A SHAKE256-320 call the verifier ran is answered at the end of a transcript with no capacity
collision and no bad answer that extends it. -/
theorem answersOf_of_sRun {X : BadSet} {L Lv : Rpm.Log}
    (hc : ¬ PcsUse.CapBad (LeanPcs.commitQueries (L ++ Lv)))
    (hf : ¬ FreshBad X (LeanPcs.commitQueries (L ++ Lv))) {y : Bytes} {d : Digest320}
    (hk : SRun (LeanPcs.commitQueries Lv) y d) :
    answersOf (LeanPcs.commitQueries (L ++ Lv)) (y ++ [LeanPcs.shakeTag]) = some d := by
  obtain ⟨t, htr, rfl⟩ := hk.mono fun _ ↦ PcsUse.mem_commitQueries_append_right
  exact PcsUse.answersOf_of_run hc hf htr

/-- The root a chain message of three scalars names, from its two halves. -/
theorem rootAt_msg (d : Digest320) {w0 w1 wOod : E} {r : Bytes} (h : halvesRoot (w0, w1) = some r) :
    rootAt (stateOf d ++ pend [w0, w1, wOod]) = some (Spec.LeanPcs.digestOfBytes r) := by
  rw [rootAt_pend (length_stateOf d), h]
  rfl

/-- The transcript of a run's log is a prefix of the transcript of the log followed by another. -/
theorem commitQueries_prefix (L Lv : Rpm.Log) :
    LeanPcs.commitQueries L =
        (LeanPcs.commitQueries (L ++ Lv)).take (LeanPcs.commitQueries L).length ∧
      (LeanPcs.commitQueries L).length ≤ (LeanPcs.commitQueries (L ++ Lv)).length := by
  rw [PcsUse.commitQueries_append, List.length_append]
  exact ⟨(List.take_left' rfl).symm, by omega⟩

section Ctx

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {T : LeanPcs.PermutationTranscript}
  (hf : ¬ FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) T)
include hf

/-- **The chain's messages are born in order**: the label's, `α`'s, `s`'s, `t`'s and `r`'s, each
starting with the state of the one before. -/
theorem chain_born_order {xℓ : Bytes} {ws ts us : List E} {d0 dα ds dt dr : Digest320}
    {k0 kα ks kt kr : ℕ} (b0 : Born T (xℓ ++ [LeanPcs.shakeTag]) d0 k0)
    (bα : Born T (stateOf d0 ++ pend ws ++ [LeanPcs.shakeTag]) dα kα)
    (bs : Born T (stateOf dα ++ pend ts ++ [LeanPcs.shakeTag]) ds ks)
    (bt : Born T (stateOf ds ++ pend us ++ [LeanPcs.shakeTag]) dt kt)
    (br : Born T (stateOf dt ++ [LeanPcs.shakeTag]) dr kr) : k0 < kα ∧ kα < ks ∧ ks < kt ∧ kt < kr := by
  have l40 : ∀ (d : Digest320) (xs : List E), 40 ≤ (stateOf d ++ pend xs).length :=
    fun d xs ↦ by rw [length_msg]; omega
  exact ⟨born_before hf allBad_of_state b0 bα (l40 _ _) (take_msg _ _),
    born_before hf allBad_of_state bα bs (l40 _ _) (take_msg _ _),
    born_before hf allBad_of_state bs bt (l40 _ _) (take_msg _ _),
    born_before hf allBad_of_state bt br (length_stateOf dt).ge (List.take_of_length_le (length_stateOf dt).le)⟩

/-- A message born at `k` with an answer in the chain's bad set at the evaluations before it is a
bad answer: none on a transcript with no bad answer. -/
theorem not_chalBad_of_born {x : Bytes} {d : Digest320} {k : ℕ} (b : Born T (x ++ [LeanPcs.shakeTag]) d k)
    (h : ChalBad bad₁ bad₂ bad₃t bad₃r (LeanPcs.pcsEvaluations (T.take k)) x (chalOf d)) : False := by
  refine not_bad_of_born hf b (Or.inl ?_)
  show ChalBad bad₁ bad₂ bad₃t bad₃r _ (x ++ [LeanPcs.shakeTag]).dropLast (chalOf d)
  rwa [List.dropLast_concat]

/-- **`α`'s context**, after the label's message `xℓ` is born: the statement it names and the root
`α`'s message names. -/
theorem ctxA_born {xℓ : Bytes} {d0 : Digest320} {k0 j : ℕ}
    (b0 : Born T (xℓ ++ [LeanPcs.shakeTag]) d0 k0) (h0 : k0 < j) {ws : List E} {rW : Digest320}
    (hrW : rootAt (stateOf d0 ++ pend ws) = some rW) :
    ctxA (LeanPcs.pcsEvaluations (T.take j)) (stateOf d0 ++ pend ws) =
      some ⟨stOfLabel xℓ, rW, scalarAt (stateOf d0 ++ pend ws) 2, 0, rW, scalarAt (stateOf d0 ++ pend ws) 2, 0,
        []⟩ := by
  simp only [ctxA, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state b0 h0, hrW,
    List.dropLast_concat]
  rfl

/-- **`s`'s context**, after the label's and `α`'s messages are born: the statement, `W`'s root,
`α`, and the root `s`'s message names. -/
theorem ctxS_born {xℓ : Bytes} {d0 dα : Digest320} {k0 kα j : ℕ} {ws ts : List E}
    (b0 : Born T (xℓ ++ [LeanPcs.shakeTag]) d0 k0)
    (bα : Born T (stateOf d0 ++ pend ws ++ [LeanPcs.shakeTag]) dα kα) (h0 : k0 < j) (hα : kα < j)
    {rW rT : Digest320} (hrW : rootAt (stateOf d0 ++ pend ws) = some rW)
    (hrT : rootAt (stateOf dα ++ pend ts) = some rT) :
    ctxS (LeanPcs.pcsEvaluations (T.take j)) (stateOf dα ++ pend ts) =
      some ⟨stOfLabel xℓ, rW, scalarAt (stateOf d0 ++ pend ws) 2, chalOf dα, rT, scalarAt (stateOf dα ++ pend ts) 2, 0,
        []⟩ := by
  simp only [ctxS, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state bα hα,
    take_msg_tagged, prevOf_eq hf allBad_of_state b0 h0, List.dropLast_concat, hrW, hrT]
  rfl

/-- **`t`'s context**, after the label's, `α`'s and `s`'s messages are born: the statement, the
roots, `α`, `s` and the stream the three messages carry. -/
theorem ctxT_born {xℓ : Bytes} {d0 dα ds : Digest320} {k0 kα ks j : ℕ} {ws ts us : List E}
    (b0 : Born T (xℓ ++ [LeanPcs.shakeTag]) d0 k0)
    (bα : Born T (stateOf d0 ++ pend ws ++ [LeanPcs.shakeTag]) dα kα)
    (bs : Born T (stateOf dα ++ pend ts ++ [LeanPcs.shakeTag]) ds ks) (h0 : k0 < j) (hα : kα < j)
    (hs : ks < j) {rW rT : Digest320} (hrW : rootAt (stateOf d0 ++ pend ws) = some rW)
    (hrT : rootAt (stateOf dα ++ pend ts) = some rT) :
    ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ pend us) =
      some ⟨stOfLabel xℓ, rW, scalarAt (stateOf d0 ++ pend ws) 2, chalOf dα, rT, scalarAt (stateOf dα ++ pend ts) 2,
        chalOf ds, streamOf (stateOf d0 ++ pend ws) (stateOf dα ++ pend ts) (stateOf ds ++ pend us)⟩ := by
  simp only [ctxT, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf allBad_of_state bs hs,
    take_msg_tagged, prevOf_eq hf allBad_of_state bα hα, prevOf_eq hf allBad_of_state b0 h0,
    List.dropLast_concat, hrW, hrT]
  rfl

/-- **`r`'s context** is `t`'s, after `t`'s message is born. -/
theorem ctxR_born {ds dt : Digest320} {kt j : ℕ} {us : List E}
    (bt : Born T (stateOf ds ++ pend us ++ [LeanPcs.shakeTag]) dt kt) (ht : kt < j) :
    ctxR (LeanPcs.pcsEvaluations (T.take j)) (stateOf dt) =
      ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ pend us) := by
  simp only [ctxR, List.take_of_length_le (length_stateOf dt).le, prevOf_eq hf allBad_of_state bt ht,
    List.dropLast_concat, Option.bind_eq_bind, Option.bind_some]

end Ctx

/-! ## A challenge in its bad set is a bad answer -/

section Main

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop}

/-- **A challenge in its bad set is a capacity collision or a bad answer** of the transcript of the setup's, the
adversary's and the verifier's calls. -/
theorem chainHit_bad {o : TraceOutcome} {Lv : Rpm.Log} (hr : VerifierRuns (LeanPcs.commitQueries Lv) o)
    (h : ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r o) :
    PcsUse.CapBad (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      FreshBad lateBad (LeanPcs.commitQueries (o.log ++ Lv)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hc, hf, hl⟩ := hno
  obtain ⟨hacc, v, W, Tw, hv, hW, hTw, hbad⟩ := h
  obtain ⟨v', hv', hi, hin, -, hrd, hcl, -⟩ := view_of_accepted hacc
  rw [hv] at hv'
  cases hv'
  obtain ⟨input, hin', hcr, -, -⟩ := hr v.index v.reads hi hrd
  rw [hin] at hin'
  cases hin'
  obtain ⟨st, w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV, hp, d0, dα, ds, dt, dr, h0, hα, hs, ht, hrr, hch⟩ :=
    hcr
  obtain ⟨-, -, hwf, w0', w1', wOod', t0', t1', tOod', x', c', sum', nU', nV', wRoot, tRoot, hs', -, hw, ht', hcm⟩ :=
    claimsOfInput_spec hcl
  rw [hp] at hs' hwf
  simp only [List.cons.injEq] at hs'
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, -⟩ := hs'
  have hwf' : st.wellFormed = true := hwf
  -- the transcript and the five calls' answers
  set T := LeanPcs.commitQueries (o.log ++ Lv)
  have ans : ∀ {y : Bytes} {d : Digest320}, SRun (LeanPcs.commitQueries Lv) y d →
      answersOf T (y ++ [LeanPcs.shakeTag]) = some d := answersOf_of_sRun hc hf
  obtain ⟨k0, b0⟩ := born_of_answer hf (ans h0)
  obtain ⟨kα, bα⟩ := born_of_answer hf (ans hα)
  obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs)
  obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht)
  obtain ⟨kr, br⟩ := born_of_answer hf (ans hrr)
  obtain ⟨o0, o1, o2, o3⟩ := chain_born_order hf b0 bα bs bt br
  obtain ⟨hlog, htc⟩ := commitQueries_prefix o.log Lv
  -- the roots and the words
  have hrootα := rootAt_msg d0 (wOod := wOod) hw
  have hroots := rootAt_msg dα (wOod := tOod) ht'
  rw [hcm] at hW hTw
  have hvW : scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2 = wOod :=
    scalarAt_pend (length_stateOf d0) [w0, w1, wOod] 2 (by simp)
  have hvT : scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2 = tOod :=
    scalarAt_pend (length_stateOf dα) [t0, t1, tOod] 2 (by simp)
  have memW : ∀ j, kα ≤ j → j ≤ T.length →
      W ∈ survOf shapeW (LeanPcs.pcsEvaluations (T.take j)) (Spec.LeanPcs.digestOfBytes wRoot)
        (scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2) :=
    fun j h1 h2 ↦ mem_survOf hf hl bα (by rw [length_msg]; rfl) (by simp [memShapes]) hrootα h1 h2 hlog htc
      (by rw [hvW]; exact hW)
  have memT : ∀ j, ks ≤ j → j ≤ T.length →
      Tw ∈ survOf shapeT (LeanPcs.pcsEvaluations (T.take j)) (Spec.LeanPcs.digestOfBytes tRoot)
        (scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2) :=
    fun j h1 h2 ↦ mem_survOf hf hl bs (by rw [length_msg]; rfl) (by simp [memShapes]) hroots h1 h2 hlog htc
      (by rw [hvT]; exact hTw)
  have hstream : streamOf (stateOf d0 ++ pend [w0, w1, wOod]) (stateOf dα ++ pend [t0, t1, tOod])
      (stateOf ds ++ pend [x, c, sum, nU, nV]) = [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV] :=
    streamOf_pend (length_stateOf _) (length_stateOf _) (length_stateOf _) _ _ _ _ _ _ _ _ _ _ _
  have ctxT_eq : ∀ j, kt ≤ j → ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ pend [x, c, sum, nU, nV]) =
      some ⟨st, Spec.LeanPcs.digestOfBytes wRoot, scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, chalOf dα,
        Spec.LeanPcs.digestOfBytes tRoot, scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2, chalOf ds,
        [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩ := fun j hj ↦ by
    rw [ctxT_born hf b0 bα bs (((o0.trans o1).trans o2).trans_le hj) ((o1.trans o2).trans_le hj) (o2.trans_le hj)
      hrootα hroots, stOfLabel_label v.index hwf', hstream]
  -- the challenges
  rw [hch] at hbad
  have hpar : v.parsed = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) := hp
  rw [hpar] at hbad
  dsimp only at hbad
  rcases hbad with h1 | h2 | h3 | h4
  · refine not_chalBad_of_born hf bα (Or.inl ⟨by rw [length_msg]; rfl,
      ⟨st, Spec.LeanPcs.digestOfBytes wRoot, scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, 0,
        Spec.LeanPcs.digestOfBytes wRoot, scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, 0, []⟩,
      by rw [ctxA_born hf b0 o0 hrootα, stOfLabel_label v.index hwf'], W, memW kα le_rfl bα.lt.le, h1⟩)
  · refine not_chalBad_of_born hf bs ?_
    refine Or.inr (Or.inl ⟨by rw [length_msg]; rfl, ⟨st, Spec.LeanPcs.digestOfBytes wRoot,
      scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, chalOf dα, Spec.LeanPcs.digestOfBytes tRoot,
      scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2, 0, []⟩, by rw [ctxS_born hf b0 bα (o0.trans o1) o1 hrootα hroots,
      stOfLabel_label v.index hwf'], W, memW ks o1.le bs.lt.le, Tw, memT ks le_rfl bs.lt.le, h2⟩)
  · refine not_chalBad_of_born hf bt ?_
    refine Or.inr (Or.inr (Or.inl ⟨by rw [length_msg]; rfl, ⟨st, Spec.LeanPcs.digestOfBytes wRoot,
      scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, chalOf dα, Spec.LeanPcs.digestOfBytes tRoot,
      scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2, chalOf ds, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩,
      ctxT_eq kt le_rfl,
        W,
      memW kt (o1.trans o2).le bt.lt.le, Tw, memT kt o2.le bt.lt.le, h3⟩))
  · refine not_chalBad_of_born hf br ?_
    refine Or.inr (Or.inr (Or.inr ⟨length_stateOf dt, ⟨st, Spec.LeanPcs.digestOfBytes wRoot,
      scalarAt (stateOf d0 ++ pend [w0, w1, wOod]) 2, chalOf dα, Spec.LeanPcs.digestOfBytes tRoot,
      scalarAt (stateOf dα ++ pend [t0, t1, tOod]) 2, chalOf ds, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩,
      by rw [ctxR_born hf bt o3, ctxT_eq kr o3.le], W,
      memW kr ((o1.trans o2).trans o3).le br.lt.le, Tw, memT kr (o2.trans o3).le br.lt.le, h4⟩))

end Main

/-! ## The bound -/

/-- The deployed rounds' count is `chainCount`. -/
theorem chainCountOf_deployed :
    chainCountOf Security.Membership.badAlpha Security.Membership.badS Security.Membership.badT
      Security.Membership.badR = Security.Membership.chainCount := rfl

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
/-- The chain's arithmetic: `fresh_le`'s and `fresh_budget_le`'s linear terms are the chain's and the states'. -/
theorem chain_arith (Q : ℕ) :
    ((Security.Membership.gameCalls Q : ℕ) : ℚ) *
        (((Security.Membership.chainCount + 4 * 3655) * 2 ^ 128 +
          (7 * Security.Membership.gameCalls Q + 2) : ℕ) : ℚ) / 2 ^ 320 +
      ((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * (2 * 86 * 2 ^ 128 * 28) : ℕ) : ℚ) / 2 ^ 320 =
      Security.Membership.chainTerm Q + Security.Membership.stateTerm Q := by
  unfold Security.Membership.chainTerm Security.Membership.stateTerm Security.Membership.oodCount
  push_cast
  ring

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 1024 in
open Classical in
/-- **The chain's bound**, for bad sets of `badAlpha`, `badS`, `badT` and `badR` values. -/
theorem chain_le (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop)
    (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ Security.Membership.badAlpha)
    (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ Security.Membership.badS)
    (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ Security.Membership.badT)
    (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ Security.Membership.badR)
    (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q) :
    Rpm.Pr (Rpm.run (experimentT adversary)) (ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r) ≤
      Security.Membership.chainTerm Q + Security.Membership.stateTerm Q +
        ((((Security.Membership.gameCalls Q : ℕ) : ℚ) * ((2 * Security.Membership.gameCalls Q : ℕ) : ℚ) / 2 ^ 512 +
          ((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
          2 * (((Security.Membership.gameCalls Q : ℕ) : ℚ) ^ 2 / 2 ^ 508)) := by
  refine (Pr_capped adversary _ fun o h ↦ h.1).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_experimentC adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) (LeanPcs.commitQueries p.2) ∨
      FreshBad lateBad (LeanPcs.commitQueries p.2)) fun p hp hm ↦ ?_).trans ?_
  · obtain ⟨Lv, hL, hr⟩ := hp
    rw [hL]
    exact chainHit_bad hr hm
  · have h1 := PcsUse.fresh_le _ (experimentC_cost hb) (allBad bad₁ bad₂ bad₃t bad₃r)
      (b := (Security.Membership.chainCount + 4 * 3655) * 2 ^ 128 +
        (7 * Security.Membership.gameCalls Q + 2)) fun L m hL ↦ by
        rw [← chainCountOf_deployed]
        refine (card_allBad_le h₁ h₂ h₃ h₄ L m).trans ?_
        have : L.length ≤ Security.Membership.gameCalls Q := hL.le
        omega
    have h2 := PcsUse.fresh_budget_le _ (experimentC_cost hb) lateBad (lateCap (2 * 86 * 2 ^ 128))
      (latePot (2 * 86 * 2 ^ 128)) (2 * (2 * 86 * 2 ^ 128 * 28)) (fun H m ↦ card_lateBad_le H m)
      (by simp [latePot, potSum]) (fun H m hm ↦ lateCap_add_latePot_le _ H hm) (fun ks m _ ↦ latePot_cons_le _ m ks)
    have h0 := PcsUse.capBad_le _ (experimentC_cost hb)
    have e := chain_arith Q
    refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add h0 ((PcsUse.Pr_run_or_le _ _ _).trans
      (add_le_add h1 h2))).trans (le_of_eq ?_))
    rw [← e]
    ring

end Membership.Soundness

end
