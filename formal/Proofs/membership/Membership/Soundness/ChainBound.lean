module

public import Membership.Soundness.ChainWords

/-!
# The chain's bound

**`chain_le`**: a challenge in its bad set (`ChainHit`) is, in the recorded capped experiment's transcript, a capacity
collision (`PcsUse.CapBad`) or a bad answer (`allBad`, `chainHit_bad`): the challenges are the answers to the five
Keccak-256 calls the verifier made (`always_experimentC`), each born after the one before (`born_before`); at the
birth of the challenge's message, the evaluations before it find the earlier messages (`prevOf_eq`), name the
statement (`stOfLabel_label`), the roots (`rootAt_pend`) and the stream (`streamOf_pend`), and the words the
extractor reads under the roots are among `candsOf` there (`mem_candsOf`); so the answer is in `chainBad`.
`PcsUse.capBad_le` and `PcsUse.fresh_le` with `card_allBad_le`, on at most `Q + 2^40 + 2^20` calls, give
`(Q + 2^33)/2^127 + (Q + 2^33)²/2^256` below `2^126` calls.
-/

@[expose] public section

namespace Membership.Soundness

open PcsUse.Chain

open Spec Spec.Membership LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanVM (PermutationTranscript)
open LeanPcs (Digest320)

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

theorem scalarAt_pend {st : Bytes} (hst : st.length = 32) (xs : List E) (i : ℕ) (hi : i < xs.length) :
    scalarAt (st ++ pend xs) i = xs[i] := by
  unfold scalarAt
  rw [show 40 + 32 * i = 32 + (8 + 32 * i) by ring, ← List.drop_drop, List.drop_left' hst, take_pend xs i hi]
  exact Base.Keccak.elementOfBytes_elementBytes _

theorem rootAt_pend {st : Bytes} (hst : st.length = 32) (w0 w1 : E) (rest : List E) :
    rootAt (st ++ pend (w0 :: w1 :: rest)) = (halvesRoot (w0, w1)).map LeanPcs.digestOfBytes := by
  unfold rootAt
  rw [scalarAt_pend hst _ 0 (by simp), scalarAt_pend hst _ 1 (by simp)]
  rfl

theorem streamOf_pend {a b c : Bytes} (ha : a.length = 32) (hb : b.length = 32) (hc : c.length = 32)
    (w0 w1 wOod t0 t1 tOod x c' sum nU nV : E) :
    streamOf (a ++ pend [w0, w1, wOod]) (b ++ pend [t0, t1, tOod]) (c ++ pend [x, c', sum, nU, nV]) =
      [w0, w1, wOod, t0, t1, tOod, x, c', sum, nU, nV] := by
  simp [streamOf, scalarAt_pend ha, scalarAt_pend hb, scalarAt_pend hc]

/-- A chain message is `32 + 32 · |xs|` bytes long. -/
theorem length_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).length = 32 + 32 * xs.length := by
  rw [List.length_append, length_stateOf, length_pend]

/-- The first `32` bytes of a chain message are the state. -/
theorem take_msg (d : Digest320) (xs : List E) : (stateOf d ++ pend xs).take 32 = stateOf d :=
  List.take_left' (length_stateOf d)

/-- Appending the Keccak tag keeps the first `32` bytes. -/
theorem take_tagged {x : Bytes} (hx : 32 ≤ x.length) : (x ++ [LeanPcs.keccakTag]).take 32 = x.take 32 :=
  List.take_append_of_le_length hx

/-- **The statement a label names is the statement.** -/
theorem stOfLabel_label (index : LeanPcs.Commitment) {st : Statement} (h : st.wellFormed = true) :
    stOfLabel (label index st) = st := by
  simp only [Statement.wellFormed, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hy, hr⟩, hp⟩, -⟩ := h
  obtain ⟨y, root, piop⟩ := st
  dsimp only at hy hr hp
  set P : Bytes := name ++ LeanPcs.digestBytes index.root ++ elementBytes index.oodValue ++
    [piop.length.toUInt8, (y ++ root).length.toUInt8] with hPdef
  have hP : P.length = 80 := by
    simp [hPdef, length_name, LeanPcs.digestBytes_length]
  have e : label index ⟨y, root, piop⟩ = P ++ (piop ++ (y ++ root)) := by
    simp only [label, Statement.resolvedClaim, Spec.Frame.ResolvedClaim.bytes, Statement.msg, hPdef,
      List.append_assoc, List.cons_append, List.nil_append]
  rw [stOfLabel, e]
  congr 1
  · rw [show 112 = 80 + 32 by rfl, ← List.drop_drop, List.drop_left' hP, List.drop_left' hp, List.take_left' hy]
  · rw [show 144 = 80 + (32 + 32) by rfl, ← List.drop_drop, List.drop_left' hP, ← List.drop_drop,
      List.drop_left' hp, List.drop_left' hy, List.take_of_length_le hr.le]
  · rw [List.drop_left' hP, List.take_left' hp]

/-! ## A challenge in its bad set is a bad answer -/

section Main

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop}

/-- **A challenge in its bad set is a capacity collision or a bad answer** of the transcript of the setup's, the
adversary's and the verifier's calls. -/
theorem chainHit_bad {o : TraceOutcome} {Lv : Rpm.Log} (hr : VerifierRuns (LeanPcs.commitQueries Lv) o)
    (h : ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r o) :
    PcsUse.CapBad (LeanPcs.commitQueries (o.log ++ Lv)) ∨
      FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) (LeanPcs.commitQueries (o.log ++ Lv)) := by
  by_contra hno
  rw [not_or] at hno
  obtain ⟨hc, hf⟩ := hno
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
  set T := LeanPcs.commitQueries (o.log ++ Lv) with hT
  have ans : ∀ {y : Bytes} {d : Digest320}, KRun (LeanPcs.commitQueries Lv) y d →
      answersOf T (y ++ [LeanPcs.keccakTag]) = some d := fun hk ↦ by
    obtain ⟨t, htr, rfl⟩ := hk.mono fun _ he ↦ PcsUse.mem_commitQueries_append_right he
    exact PcsUse.answersOf_of_run hc hf htr
  obtain ⟨k0, b0⟩ := born_of_answer hf (ans h0)
  obtain ⟨kα, bα⟩ := born_of_answer hf (ans hα)
  obtain ⟨ks, bs⟩ := born_of_answer hf (ans hs)
  obtain ⟨kt, bt⟩ := born_of_answer hf (ans ht)
  obtain ⟨kr, br⟩ := born_of_answer hf (ans hrr)
  have l3 : ∀ (d : Digest320) (xs : List E), xs.length = 3 → 32 ≤ (stateOf d ++ pend xs).length :=
    fun d xs h ↦ by rw [length_msg, h]; omega
  have o0 : k0 < kα := born_before hf b0 bα (l3 _ _ rfl) (take_msg _ _)
  have o1 : kα < ks := born_before hf bα bs (l3 _ _ rfl) (take_msg _ _)
  have o2 : ks < kt := born_before hf bs bt (by rw [length_msg]; simp) (take_msg _ _)
  have o3 : kt < kr := born_before hf bt br (length_stateOf dt).ge (List.take_of_length_le (length_stateOf dt).le)
  -- the extractor's log is a prefix of the transcript
  have hlog : LeanPcs.commitQueries o.log = T.take (LeanPcs.commitQueries o.log).length := by
    rw [hT, PcsUse.commitQueries_append]
    exact (List.take_left' rfl).symm
  have htc : (LeanPcs.commitQueries o.log).length ≤ T.length := by
    rw [hT, PcsUse.commitQueries_append, List.length_append]
    omega
  -- the roots and the words
  have hrootα : rootAt (stateOf d0 ++ pend [w0, w1, wOod]) = some (LeanPcs.digestOfBytes wRoot) := by
    rw [rootAt_pend (length_stateOf d0), hw]
    rfl
  have hroots : rootAt (stateOf dα ++ pend [t0, t1, tOod]) = some (LeanPcs.digestOfBytes tRoot) := by
    rw [rootAt_pend (length_stateOf dα), ht']
    rfl
  rw [hcm] at hW hTw
  have memW : ∀ j, kα ≤ j → j ≤ T.length →
      W ∈ candsOf shapeW (LeanPcs.pcsEvaluations (T.take j)) (LeanPcs.digestOfBytes wRoot) :=
    fun j h1 h2 ↦ mem_candsOf hf bα hrootα h1 h2 hlog htc shapeW wOod hW
  have memT : ∀ j, ks ≤ j → j ≤ T.length →
      Tw ∈ candsOf shapeT (LeanPcs.pcsEvaluations (T.take j)) (LeanPcs.digestOfBytes tRoot) :=
    fun j h1 h2 ↦ mem_candsOf hf bs hroots h1 h2 hlog htc shapeT tOod hTw
  have hstream : streamOf (stateOf d0 ++ pend [w0, w1, wOod]) (stateOf dα ++ pend [t0, t1, tOod])
      (stateOf ds ++ pend [x, c, sum, nU, nV]) = [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV] :=
    streamOf_pend (length_stateOf _) (length_stateOf _) (length_stateOf _) _ _ _ _ _ _ _ _ _ _ _
  have tα := take_tagged (l3 d0 [w0, w1, wOod] rfl)
  have ts := take_tagged (l3 dα [t0, t1, tOod] rfl)
  have ctxT_eq : ∀ j, kt ≤ j → ctxT (LeanPcs.pcsEvaluations (T.take j)) (stateOf ds ++ pend [x, c, sum, nU, nV]) =
      some ⟨st, LeanPcs.digestOfBytes wRoot, chalOf dα, LeanPcs.digestOfBytes tRoot, chalOf ds,
        [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩ := fun j hj ↦ by
    simp only [ctxT, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf bs (o2.trans_le hj), ts, prevOf_eq hf bα ((o1.trans o2).trans_le hj), tα,
      prevOf_eq hf b0 (((o0.trans o1).trans o2).trans_le hj), List.dropLast_concat, hrootα, hroots, stOfLabel_label v.index hwf', hstream]
    rfl
  -- the challenges
  rw [hch] at hbad
  have hpar : v.parsed = (st, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]) := hp
  rw [hpar] at hbad
  dsimp only at hbad
  rcases hbad with h1 | h2 | h3 | h4
  · refine not_bad_of_born hf bα (Or.inl ?_)
    show ChalBad bad₁ bad₂ bad₃t bad₃r _ (_ ++ [LeanPcs.keccakTag]).dropLast (chalOf dα)
    rw [List.dropLast_concat]
    refine Or.inl ⟨by rw [length_msg]; rfl, ⟨st, LeanPcs.digestOfBytes wRoot, 0, LeanPcs.digestOfBytes wRoot, 0, []⟩,
      ?_, W, memW kα le_rfl bα.lt.le, h1⟩
    simp only [ctxA, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf b0 o0, hrootα, List.dropLast_concat,
      stOfLabel_label v.index hwf']
    rfl
  · refine not_bad_of_born hf bs (Or.inl ?_)
    show ChalBad bad₁ bad₂ bad₃t bad₃r _ (_ ++ [LeanPcs.keccakTag]).dropLast (chalOf ds)
    rw [List.dropLast_concat]
    refine Or.inr (Or.inl ⟨by rw [length_msg]; rfl, ⟨st, LeanPcs.digestOfBytes wRoot, chalOf dα,
      LeanPcs.digestOfBytes tRoot, 0, []⟩, ?_, W, memW ks o1.le bs.lt.le, Tw, memT ks le_rfl bs.lt.le, h2⟩)
    simp only [ctxS, Option.bind_eq_bind, Option.bind_some, take_msg, prevOf_eq hf bα o1, tα, prevOf_eq hf b0 (o0.trans o1), List.dropLast_concat,
      hrootα, hroots, stOfLabel_label v.index hwf']
    rfl
  · refine not_bad_of_born hf bt (Or.inl ?_)
    show ChalBad bad₁ bad₂ bad₃t bad₃r _ (_ ++ [LeanPcs.keccakTag]).dropLast (chalOf dt)
    rw [List.dropLast_concat]
    refine Or.inr (Or.inr (Or.inl ⟨by rw [length_msg]; rfl, ⟨st, LeanPcs.digestOfBytes wRoot, chalOf dα,
      LeanPcs.digestOfBytes tRoot, chalOf ds, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩, ctxT_eq kt le_rfl, W,
      memW kt (o1.trans o2).le bt.lt.le, Tw, memT kt o2.le bt.lt.le, h3⟩))
  · refine not_bad_of_born hf br (Or.inl ?_)
    show ChalBad bad₁ bad₂ bad₃t bad₃r _ (_ ++ [LeanPcs.keccakTag]).dropLast (chalOf dr)
    rw [List.dropLast_concat]
    refine Or.inr (Or.inr (Or.inr ⟨length_stateOf dt, ⟨st, LeanPcs.digestOfBytes wRoot, chalOf dα,
      LeanPcs.digestOfBytes tRoot, chalOf ds, [w0, w1, wOod, t0, t1, tOod, x, c, sum, nU, nV]⟩, ?_, W,
      memW kr ((o1.trans o2).trans o3).le br.lt.le, Tw, memT kr (o2.trans o3).le br.lt.le, h4⟩))
    simp only [ctxR, List.take_of_length_le (length_stateOf dt).le, prevOf_eq hf bt o3, List.dropLast_concat,
      Option.bind_eq_bind, Option.bind_some]
    exact ctxT_eq kr o3.le

end Main

/-! ## The bound -/

set_option exponentiation.threshold 1024 in
/-- The chain's arithmetic. -/
theorem chain_arith (Q : ℕ) (hQ : Q < 2 ^ 126) :
    (((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) * ((2 * (2 ^ 40 + Q + 2 ^ 20) : ℕ) : ℚ) / 2 ^ 512 +
        ((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) ^ 2 / 2 ^ 508) +
      (((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) *
          ((2 ^ 181 + 4 * (2 ^ 40 + Q + 2 ^ 20) + (2 * (2 ^ 40 + Q + 2 ^ 20) + 1) * 2 ^ 64 : ℕ) : ℚ) / 2 ^ 320 +
        ((2 ^ 40 + Q + 2 ^ 20 : ℕ) : ℚ) ^ 2 / 2 ^ 508) ≤
      ((Q : ℚ) + 2 ^ 33) / 2 ^ 127 + ((Q : ℚ) + 2 ^ 33) ^ 2 / 2 ^ 256 := by
  have hq0 : (0 : ℚ) ≤ Q := Nat.cast_nonneg _
  have hq : (Q : ℚ) ≤ 2 ^ 126 := by exact_mod_cast hQ.le
  have hqq : (Q : ℚ) * Q ≤ 2 ^ 126 * Q := mul_le_mul_of_nonneg_right hq hq0
  push_cast
  ring_nf
  ring_nf at hqq
  linarith

open Classical in
/-- **The chain's bound.** -/
theorem chain_le (bad₁ : Statement → WWords → E → Prop) (bad₂ : Statement → WWords → E → TWords → E → Prop)
    (bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop)
    (h₁ : ∀ st W, (Finset.univ.filter (bad₁ st W)).card ≤ 2 ^ 27)
    (h₂ : ∀ st W α T, (Finset.univ.filter (bad₂ st W α T)).card ≤ 2 ^ 27)
    (h₃ : ∀ st W α T s stream, (Finset.univ.filter (bad₃t st W α T s stream)).card ≤ 2 ^ 27)
    (h₄ : ∀ st W α T s stream, (Finset.univ.filter (bad₃r st W α T s stream)).card ≤ 2 ^ 27)
    (adversary : Security.Membership.Adversary) (Q : ℕ) (hb : Budget adversary Q) (hQ : Q < 2 ^ 126) :
    Rpm.Pr (Rpm.run (experimentT adversary)) (ChainHit LeanPcs.pcsExtractor bad₁ bad₂ bad₃t bad₃r) ≤
      ((Q : Rat) + 2 ^ 33) / 2 ^ 127 + ((Q : Rat) + 2 ^ 33) ^ 2 / 2 ^ 256 := by
  refine (Pr_capped adversary _ fun o h ↦ h.1).trans ?_
  rw [PcsUse.Pr_run_recorded]
  refine (PcsUse.Pr_run_le_of_always (always_experimentC adversary)
    (q := fun p ↦ PcsUse.CapBad (LeanPcs.commitQueries p.2) ∨
      FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) (LeanPcs.commitQueries p.2)) fun p hp hm ↦ ?_).trans ?_
  · obtain ⟨Lv, hL, hr⟩ := hp
    rw [hL]
    exact chainHit_bad hr hm
  · refine (PcsUse.Pr_run_or_le _ _ _).trans ((add_le_add (PcsUse.capBad_le _ (experimentC_cost hb))
      (PcsUse.fresh_le _ (experimentC_cost hb) (allBad bad₁ bad₂ bad₃t bad₃r)
        (b := 2 ^ 181 + 4 * (2 ^ 40 + Q + 2 ^ 20) + (2 * (2 ^ 40 + Q + 2 ^ 20) + 1) * 2 ^ 64)
        fun L m hL ↦ ?_)).trans (chain_arith Q hQ))
    refine (card_allBad_le h₁ h₂ h₃ h₄ L m).trans ?_
    have : L.length ≤ 2 ^ 40 + Q + 2 ^ 20 := hL.le
    nlinarith

end Membership.Soundness

/-- info: 'Membership.Soundness.stOfLabel_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.stOfLabel_label

/-- info: 'Membership.Soundness.chainHit_bad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.chainHit_bad

/-- info: 'Membership.Soundness.chain_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Membership.Soundness.chain_le

end
