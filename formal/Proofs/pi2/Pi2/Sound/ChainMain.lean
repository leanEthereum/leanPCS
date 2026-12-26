module

public import Pi2.Sound.ChainGame
public import Pi2.Sound.ChainRounds
public import Pi2.Sound.CommitFacts

/-!
# π2's chain off its bad answers

**`chainHitV_bad`**: a challenge of π2's verifier's chain in its bad set (`ChainHitV`) is, in the transcript of the
cut experiment's calls, a capacity-bad step (`PcsUse.CapBad`), a fresh rate answer in `allBad2`, or an unstable root
(`PcsUse.stableBad`). The label and the chain messages are answered (`VerRuns`, `ChainMsgs`), each born after the one
whose state it starts with (`born_ordered`); its rates are the messages' rate answers (`ChainMsgs.rate`). The bad round
`j` (`badHit_roundBad`) has its message born at a step `K`; π1's setup commitment is read off the answers there
(`c1Of`) or not:

* read: it is the setups' (π1's honest commitment's answers are stable, `CommitFacts`), the walk from round `j`'s
  message finds the label and the messages before it (`walk_eq`), the words extracted under the named commitments
  are the choices there (`mem_survOf`, `forall₂_wordsList`), so the answer is in `BadAt2 j`;
* not read: `K` is inside π1's honest commitment, whose chain-tagged evaluations start a leaf (`CommitFacts`), so the
  state round `j`'s message starts with, its predecessor's answer's, starts a leaf: `fixedBad` at the predecessor's
  birth (`not_born_in_setup`).
-/

@[expose] public section

open Security

-- π1's recording and π2's layout are data the chain only names: elaboration never unfolds them.
attribute [local irreducible] Spec.Pi1.record Spec.Recursion.layoutAt

namespace Pi2.Sound

open Spec Spec.Field Spec.Pi2 Pi2.Piop LeanPcs.Field
open Pi1.Sound.Chain Pi1.Sound.Rate
open LeanPcs (PermutationTranscript)
open PcsUse (FreshBad answersOf RunIn FwdIn)
open Security.Recursion (Setup instanceAt circuitAt)

/-! ## Prefixes of transcripts -/

/-- A prefix of a capacity-clean transcript is clean. -/
theorem capBad_prefix' {T T' : LeanPcs.PermutationTranscript} (hp : T' <+: T) (h : ¬ PcsUse.CapBad T) :
    ¬ PcsUse.CapBad T' := by
  obtain ⟨u, rfl⟩ := hp
  have := PcsUse.not_capBad_take h T'.length
  rwa [List.take_left] at this

theorem freshRateBad_mono {B B' : RateBadSet} {T : LeanPcs.PermutationTranscript} (h : FreshRateBad B T)
    (hB : ∀ H m a, B H m a → B' H m a) : FreshRateBad B' T := by
  obtain ⟨t, ht, m, a, h1, h2, h3⟩ := h
  exact ⟨t, ht, m, a, h1, h2, hB _ _ _ h3⟩

theorem not_bad_of_born' {B : RateBadSet} {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad B T) {m : Bytes}
    {a : RateAns} {k : ℕ} (hb : Born T m a k) : ¬ B (rateEvals (T.take k)) m a :=
  fun hB ↦ hf ⟨k, hb.lt, m, a, hb.after, hb.before, hB⟩

/-! ## Bytes -/

theorem length_stateOfA (a : RateAns) : (stateOfA a).length = Spec.Pi1.stateBytes := by
  simp [stateOfA, length_rateOf, Spec.Pi1.stateBytes]

/-- A rate list's entries' first `40` bytes. -/
theorem getD_map_take (l : List Bytes) (k n : ℕ) : (l.map (·.take n)).getD k [] = (l.getD k []).take n := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases l[k]? with _ | x <;> simp

theorem chalAtRate_zero (a : RateAns) : chalAtRate a 0 = Pi1.challengeOf (stateOfA a) := by
  unfold chalAtRate Spec.Pi1.challengeAt Spec.Pi1.challengeOf stateOfA
  rw [List.drop_take, List.take_take]
  rfl

theorem slice_slice (s : Bytes) {a b x y : ℕ} (hxy : x ≤ y) (hy : y ≤ b - a) :
    slice (slice s a b) x y = slice s (a + x) (a + y) := by
  unfold slice
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem drop_label (x y z : Bytes) (hy : y.length = Spec.Pi1.stateBytes) :
    (x ++ y ++ z).drop (x.length + Spec.Pi1.stateBytes) = z := by
  rw [show x.length + Spec.Pi1.stateBytes = (x ++ y).length by simp [hy], List.drop_left]

/-- The instance's IV has `40` bytes. -/
theorem length_iv (inst : Instance) : inst.iv.length = Spec.Pi1.stateBytes := PcsUse.length_chainState _

theorem segs_getD_zero {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 0 [] = slice s 0 184 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, blockBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

theorem segs_getD_one {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 1 [] = slice s 184 248 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, blockBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

/-- **The commitments a verified reduction names**, at the stream's bytes. -/
theorem commits_of_verifyCore {fold : Fold} {spec : VerifierSpec} {statement : List E} {s : Bytes}
    {sts : List Bytes} {R : Reduced} (h : verifyCore fold spec statement s sts = some R) :
    wCommit R = ⟨Spec.LeanPcs.digestOfBytes (slice s 120 160), Pi1.scalarOfBytes (slice s 160 184)⟩ ∧
      qCommit R = ⟨Spec.LeanPcs.digestOfBytes (slice s 184 224), Pi1.scalarOfBytes (slice s 224 248)⟩ := by
  unfold verifyCore at h
  split_ifs at h with hlen
  have hw : slice s 120 136 ++ slice s 136 160 = slice s 120 160 := slice_append (by omega) (by omega)
  have hq : slice s 184 200 ++ slice s 200 224 = slice s 184 224 := slice_append (by omega) (by omega)
  cases fold with
  | values =>
    obtain ⟨vv, hvv, hhead, -⟩ := viewValues_results statement s sts
    simp only [coreOf, coreValues, blocksOf, hvv, Option.bind_some] at h
    split_ifs at h
    cases h
    have hl : s.length = 464 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) vv.head.alpha vv.head.gamma vv.head.t
    rw [← hhead] at HF
    refine ⟨?_, ?_⟩
    · simp only [wCommit, valuesReduced, HF.wRoot, HF.wOod, hw]
    · simp only [qCommit, valuesReduced, HF.qRoot, HF.qOod, hq]
  | block =>
    obtain ⟨bv, hbv, hhead⟩ := viewBlock_results statement s sts
    simp only [coreOf, coreBlock, blocksOf, hbv, Option.bind_some] at h
    have hl : s.length = 728 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) bv.head.alpha bv.head.gamma bv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, hwo, hqr, hqo⟩ := blockTail_head h
    unfold wCommit qCommit
    rw [hwr, hwo, hqr, hqo, HF.wRoot, HF.wOod, HF.qRoot, HF.qOod, hw, hq]
    exact ⟨rfl, rfl⟩

/-! ## Words and choices -/

theorem extract_cast {sh sh' : Spec.LeanPcs.Shape} (h : sh = sh') {cm : Spec.LeanPcs.Commitment} {log : Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    LeanPcs.pcsExtractor sh' cm log = some (h ▸ W) := by
  subst h
  exact hW

theorem mem_image_cast {sh sh' : Spec.LeanPcs.Shape} (h : sh' = sh) (W : Vector K (2 ^ sh'.n))
    {S : Set (Vector K (2 ^ sh.n))} (hW : h ▸ W ∈ S) :
    (some ⟨sh'.n, W⟩ : Option Words) ∈ (fun w ↦ some ⟨sh.n, w⟩) '' S := by
  subst h
  exact ⟨W, hW, rfl⟩

theorem wordsAs_some (n : ℕ) (W : Vector K (2 ^ n)) : wordsAs n (some ⟨n, W⟩) = some W := by
  simp [wordsAs]

/-- **A choice of words for each message**, in order. -/
theorem forall₂_choiceList_of {S : ChainSpec Unit} {H : RateEvals} {xs : List Bytes} {ws : List (Option Words)}
    (hl : ws.length = xs.length)
    (h : ∀ i (hi : i < xs.length), ws.getD i none ∈ S.choices H i (xs[i].drop Spec.Pi1.stateBytes)) :
    List.Forall₂ (· ∈ ·) ws (S.choiceList H xs) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [ChainSpec.choiceList, hl], fun i h1 h2 ↦ ?_⟩
  have hi : i < xs.length := by rw [← hl]; exact h1
  have := h i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simpa [ChainSpec.choiceList] using this

/-- Round `0`'s bad set reads no `Q`. -/
theorem roundBad_q {fold : Fold} {bad : BadSets} {inst : Instance} {statement : List E} {s : Bytes}
    {sts : List Bytes} {W : Option (WWords inst)} {Q Q' : Option (QWords inst)} {j : ℕ} {cs : List E} (hj : j < 1)
    (h : roundBad fold bad inst statement s sts W Q j cs) : roundBad fold bad inst statement s sts W Q' j cs := by
  rcases j with _ | j
  · exact h
  · omega

/-! ## The chain's messages -/

/-- **A chain's messages are born in order**, off the bad answers: each after the label and after every message
before it (each starts with its predecessor's answer's state, `born_before`). -/
theorem born_ordered {St : Type} (S : ChainSpec St) (R : Pi1.Rounds.RbrPiop S.rounds St Words)
    {T : LeanPcs.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T) {lab : Bytes} {a₀ : RateAns} {kl : ℕ}
    (hl : Born T (lab ++ [LeanPcs.chainTag]) a₀ kl) {msgs : List (Bytes × RateAns)}
    (hs : ∀ k (hk : k < msgs.length),
      msgs[k].1.take Spec.Pi1.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2)
    (kb : ∀ i, i < msgs.length → ℕ)
    (hkb : ∀ i (h : i < msgs.length), Born T (msgs[i].1 ++ [LeanPcs.chainTag]) msgs[i].2 (kb i h)) :
    ∀ i (h : i < msgs.length), kl < kb i h ∧ ∀ i' (h' : i' < i), kb i' (by omega) < kb i h := by
  intro i
  induction i with
  | zero =>
    intro h
    have h0 := hs 0 h
    simp only [List.getElem_cons_zero] at h0
    exact ⟨born_before S R hf hl (hkb 0 h) (take_append_tag h0), fun _ h' ↦ absurd h' (Nat.not_lt_zero _)⟩
  | succ i ih =>
    intro h
    have h1 := hs (i + 1) h
    simp only [List.getElem_cons_succ] at h1
    have hlt := born_before S R hf (hkb i (by omega)) (hkb (i + 1) h) (take_append_tag h1)
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    refine ⟨ih1.trans hlt, fun i' h' ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | rfl
    · exact (ih2 i' h'').trans hlt
    · exact hlt

/-- The first `j + 1` messages are the first `j` and message `j`. -/
theorem map_fst_take_succ {msgs : List (Bytes × RateAns)} {j : ℕ} (hj : j < msgs.length) :
    (msgs.take j).map Prod.fst ++ [msgs[j].1] = (msgs.take (j + 1)).map Prod.fst := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append]
  rfl

/-- **The verifier's chain in a transcript**: its label answered `a₀`, its seed `a₀`'s state, and one message a
segment, answered in `T`: message `k` is the state before it (the seed for `k = 0`, else rate `k − 1`'s first `40`
bytes) followed by segment `k`, and the chain's rate `k` is its answer's. -/
structure ChainMsgs (T : LeanPcs.PermutationTranscript) (c : ChainView) (a₀ : RateAns) (msgs : List (Bytes × RateAns)) :
    Prop where
  label : rateAnswersOf T (c.seedMsg ++ [LeanPcs.chainTag]) = some a₀
  seed : c.seed = stateOfA a₀
  length : msgs.length = c.segs.length
  length_rates : c.rates.length = msgs.length
  fst : ∀ k (hk : k < msgs.length), msgs[k].1 = stateAt c.seed c.rates k ++ c.segs.getD k []
  rate : ∀ k (hk : k < msgs.length), c.rates.getD k [] = rateOf msgs[k].2
  answer : ∀ k (hk : k < msgs.length), rateAnswersOf T (msgs[k].1 ++ [LeanPcs.chainTag]) = some msgs[k].2

/-- **The verifier's recorded runs give its chain's messages** in any capacity-clean transcript holding the runs'
calls. -/
theorem chainMsgs_of_verRuns {T T' : LeanPcs.PermutationTranscript} (hc : ¬ PcsUse.CapBad T) (hsub : ∀ e ∈ T', e ∈ T)
    {x : Option (Option ChainView × Option Reduced)} (hver : VerRuns T' x) {c : ChainView} {r : Option Reduced}
    (hx : x = some (some c, r)) : ∃ a₀ msgs, ChainMsgs T c a₀ msgs := by
  obtain ⟨⟨t0, ht0, hseed⟩, hlen, hruns⟩ := hver c r hx
  choose tk htk hstk using hruns
  refine ⟨t0.1, List.ofFn fun k : Fin c.segs.length ↦ (stateAt c.seed c.rates k ++ c.segs[k], (tk k k.2).1),
    rateAnswersOf_of_run hc (ht0.mono fun _ hp ↦ FwdIn.mono hsub hp), hseed, by simp, by simp [hlen],
    fun k hk ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · simp only [List.length_ofFn] at hk
    simp [List.getElem?_eq_getElem hk]
  · simpa using hstk k (by simpa using hk)
  · simp only [List.getElem_ofFn]
    exact rateAnswersOf_of_run hc ((htk k _).mono fun _ hp ↦ FwdIn.mono hsub hp)

namespace ChainMsgs

variable {T : LeanPcs.PermutationTranscript} {c : ChainView} {a₀ : RateAns} {msgs : List (Bytes × RateAns)}

/-- Message `k + 1` starts with rate `k`'s answer's state. -/
theorem stateAt_succ (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    stateAt c.seed c.rates (k + 1) = stateOfA msgs[k].2 := by
  unfold stateAt
  rw [List.getD_cons_succ, getD_map_take, h.rate k hk]
  rfl

/-- Every message starts with a `40`-byte state. -/
theorem length_head (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    (stateAt c.seed c.rates k).length = Spec.Pi1.stateBytes := by
  rcases k with _ | k
  · simp [stateAt, h.seed, length_stateOfA]
  · rw [h.stateAt_succ (by omega), length_stateOfA]

/-- **The chain links**: message `k` starts with the state of the answer before it, the label's for `k = 0`. -/
theorem take_state (h : ChainMsgs T c a₀ msgs) (k : ℕ) (hk : k < msgs.length) :
    msgs[k].1.take Spec.Pi1.stateBytes = stateOfA (((c.seedMsg, a₀) :: msgs)[k]'(by simp; omega)).2 := by
  rw [h.fst k hk, List.take_append_of_le_length (by rw [h.length_head hk]),
    List.take_of_length_le (by rw [h.length_head hk])]
  rcases k with _ | k
  · simp [stateAt, h.seed]
  · rw [List.getElem_cons_succ, h.stateAt_succ (by omega)]

/-- Message `k` without its state is segment `k`. -/
theorem drop_head (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    msgs[k].1.drop Spec.Pi1.stateBytes = c.segs.getD k [] := by
  rw [h.fst k hk, List.drop_left' (h.length_head hk)]

/-- **Round `j`'s bad set read off the chain's first `j + 1` messages** is the one read off the verifier's stream
and rates. -/
theorem roundBad_iff (h : ChainMsgs T c a₀ msgs) {fold : Fold} {s : Bytes} (hslen : s.length = streamLen fold)
    (hsegs : c.segs = segs s 0 0 (blocksOf fold)) {j : ℕ} (hj : j < msgs.length) {bad : BadSets}
    {inst : Instance} {statement : List E} {W : Option (WWords inst)} {Q : Option (QWords inst)} :
    roundBad fold bad inst statement (streamOf ((msgs.take (j + 1)).map Prod.fst))
        ((msgs.take j).map fun p ↦ rateOf p.2) W Q j (chalsOf (chalCount j) msgs[j].2) ↔
      roundBad fold bad inst statement s c.rates W Q j (roundChals j (c.rates.getD j [])) := by
  have hn : msgs.length = roundCount fold := by rw [h.length, hsegs, segs_length_eq hslen]
  have hstream : streamOf ((msgs.take (j + 1)).map Prod.fst) = s.take (segEnd fold j) := by
    rw [List.map_take]
    refine streamOf_take hslen (by rw [List.length_map, hn]) fun k hk ↦ ?_
    rw [List.getElem_map, h.drop_head (by simpa using hk), hsegs]
  have hrates : (msgs.take j).map (fun p ↦ rateOf p.2) = c.rates.take j := by
    refine List.ext_getElem (by simp [h.length_rates]) fun k h1 _ ↦ ?_
    have hk : k < msgs.length := by simp at h1; omega
    rw [List.getElem_map, List.getElem_take, List.getElem_take, ← h.rate k hk, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [h.length_rates]; exact hk), Option.getD_some]
  rw [hstream, hrates, h.rate j hj]
  exact roundBad_take (by omega) le_rfl

end ChainMsgs

/-! ## Inside π1's setup commitment -/

variable {fold : Fold} {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program}

/-- **Before π1's setup commitment can be read off the answers, the transcript is inside its honest commitment's
record**: past the record, the answers of any clean prefix give it. -/
theorem lt_of_c1Of_none {L1 : Rpm.Log} {T : LeanPcs.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
    (hA : CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1
      (LeanPcs.commitQueries L1))
    (hpre : LeanPcs.commitQueries L1 <+: T) (hc : ¬ PcsUse.CapBad T) (hs : ¬ FreshBad PcsUse.stableBad T) {n : ℕ}
    (h : c1Of d program (answersOf (T.take n)) = none) : n < (LeanPcs.commitQueries L1).length := by
  by_contra hge
  push Not at hge
  have hpre' : LeanPcs.commitQueries L1 <+: T.take n := by
    obtain ⟨u, hu⟩ := hpre
    refine ⟨u.take (n - (LeanPcs.commitQueries L1).length), ?_⟩
    rw [← hu, List.take_append, List.take_of_length_le hge]
  have h' : c1Of d program (answersOf (T.take n)) = some c1 :=
    hA.1 (T.take n) _ hpre' (PcsUse.not_capBad_take hc n) (PcsUse.not_freshBad_take hs n)
  rw [h'] at h
  cases h

/-- **No chain message is born inside π1's honest setup commitment**: its chain-tagged evaluations there start a leaf,
and a message starting a leaf makes its predecessor's answer `fixedBad`. -/
theorem not_born_in_setup {L1 : Rpm.Log} {T : LeanPcs.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
    (hA : CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) c1
      (LeanPcs.commitQueries L1))
    (hpre : LeanPcs.commitQueries L1 <+: T) (hc : ¬ PcsUse.CapBad T)
    (hf : ¬ FreshRateBad (allBad2 fold d program) T) {x : Bytes}
    {a : RateAns} {n : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) a n) (hn : n < (LeanPcs.commitQueries L1).length)
    (hx : 40 ≤ x.length) {xp : Bytes} {ap : RateAns} {kp : ℕ}
    (hp : Born T (xp ++ [LeanPcs.chainTag]) ap kp) (hxp : x.take Spec.Pi1.stateBytes = stateOfA ap) : False := by
  have hTn : T.take (n + 1) = (LeanPcs.commitQueries L1).take (n + 1) := by
    obtain ⟨u, hu⟩ := hpre
    rw [← hu, List.take_append_of_le_length (by omega)]
  have hev : (x ++ [LeanPcs.chainTag], a.digest) ∈
      LeanPcs.pcsEvaluations ((LeanPcs.commitQueries L1).take (n + 1)) := by
    have h2 := PcsUse.lookupEval_mem hb.after
    rw [hTn] at h2
    rw [pcsEvaluations_eq_map]
    exact List.mem_map.mpr ⟨_, h2, rfl⟩
  have hm := hA.2 (capBad_prefix' hpre hc) (n + 1) _ _ hev (by simp)
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [List.take_append_of_le_length hx, hxp] at hm
  exact not_bad_of_born' hf hp (Or.inr (Or.inr ⟨by simp, by simpa using hm⟩))

/-! ## After π1's setup commitment: the words -/

/-- **Round `0`'s segment names `W`'s commitment, round `1`'s `Q`'s**, as the verified reduction reads them. -/
theorem commit_segs {spec : VerifierSpec} {statement : List E} {s : Bytes} {sts : List Bytes} {R : Reduced}
    (hslen : s.length = streamLen fold) (h : verifyCore fold spec statement s sts = some R) :
    (chainSpec fold).commit 0 ((segs s 0 0 (blocksOf fold)).getD 0 []) = some (wShape0 fold, wCommit R) ∧
      (chainSpec fold).commit 1 ((segs s 0 0 (blocksOf fold)).getD 1 []) = some (qShape0 fold, qCommit R) := by
  obtain ⟨hwc, hqc⟩ := commits_of_verifyCore h
  simp only [chainSpec, commitOfSeg, ↓reduceIte, one_ne_zero]
  rw [segs_getD_zero hslen, segs_getD_one hslen, hwc, hqc, slice_slice _ (by omega) (by omega),
    slice_slice _ (by omega) (by omega), slice_slice _ (by omega) (by omega), slice_slice _ (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- **Words extracted under the commitment a chain message names are among its choices** from its birth on: the
sole survivor under the commitment it names (`mem_survOf`), at the shape the commitment names. -/
theorem mem_choices_of_extract {T : LeanPcs.PermutationTranscript}
    (hf : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T) (hs : ¬ FreshBad PcsUse.stableBad T)
    (hod : ¬ FreshRateBad (oodBad (chainSpec fold)) T) (hlate : ¬ FreshRateBad (lateBad (chainSpec fold)) T)
    {x : Bytes}
    {a : RateAns} {k : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) a k) {i : ℕ} (hi : i < roundCount fold)
    {sh sh' : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment}
    (hc : (chainSpec fold).commit i (x.drop Spec.Pi1.stateBytes) = some (sh, cm))
    (hsh : sh' = sh) {n : ℕ} (hkn : k ≤ n) (hnT : n ≤ T.length) {log : Rpm.Log}
    (hlog : LeanPcs.commitQueries log = T.take (LeanPcs.commitQueries log).length)
    (htc : (LeanPcs.commitQueries log).length ≤ T.length) {W : Vector K (2 ^ sh'.n)}
    (hW : LeanPcs.pcsExtractor sh' cm log = some W) :
    some ⟨sh'.n, W⟩ ∈ (chainSpec fold).choices (rateEvals (T.take n)) i (x.drop Spec.Pi1.stateBytes) := by
  unfold ChainSpec.choices
  rw [hc]
  exact mem_image_cast hsh W (mem_survOf (chainSpec fold) (rTriv fold) hf hod hlate hs (shapesBound fold) hb
    (by simp only [chainSpec, List.length_replicate]; exact hi) hc hkn hnT hlog htc (extract_cast hsh hW))

/-- **The words round `j`'s bad set reads** among the first `n` rounds: `W` at round `0`, `Q` at round `1`, none
elsewhere. -/
def wordsList (inst : Instance) (W : WWords inst) (Q : QWords inst) (n : ℕ) : List (Option Words) :=
  (List.range n).map fun i ↦
    if i = 0 then some ⟨inst.circuit.witnessShape.n, W⟩
    else if i = 1 then some ⟨(quotientShape inst.circuit).n, Q⟩ else none

/-- The words list's entry `i`, for `i < n`. -/
theorem wordsList_getD {inst : Instance} (W : WWords inst) (Q : QWords inst) {n i : ℕ} (hi : i < n) :
    (wordsList inst W Q n).getD i none = if i = 0 then some ⟨inst.circuit.witnessShape.n, W⟩
      else if i = 1 then some ⟨(quotientShape inst.circuit).n, Q⟩ else none := by
  simp [wordsList, List.getD_eq_getElem?_getD, hi]

/-- **Round `j`'s bad set at the words list** is the one at `W` and `Q` (round `0` reads no `Q`). -/
theorem roundBad_wordsList {bad : BadSets} {inst : Instance} {statement : List E} {s : Bytes} {sts : List Bytes}
    {W : WWords inst} {Q : QWords inst} {j : ℕ} {cs : List E}
    (h : roundBad fold bad inst statement s sts (some W) (some Q) j cs) :
    roundBad fold bad inst statement s sts (wordsAs _ ((wordsList inst W Q (j + 1)).getD 0 none))
      (wordsAs _ ((wordsList inst W Q (j + 1)).getD 1 none)) j cs := by
  simp only [wordsList_getD W Q (by omega : 0 < j + 1), ↓reduceIte, wordsAs_some]
  by_cases hj1 : 1 ≤ j
  · simpa only [wordsList_getD W Q (by omega : 1 < j + 1), one_ne_zero, ↓reduceIte, wordsAs_some]
  · exact roundBad_q (by omega) h

/-- **The words extracted under the chain's commitments are a choice for its first `j + 1` messages**, all born by
step `n`: `W` under round `0`'s, `Q` under round `1`'s. -/
theorem forall₂_wordsList {T : LeanPcs.PermutationTranscript}
    (hf : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T) (hs : ¬ FreshBad PcsUse.stableBad T)
    (hod : ¬ FreshRateBad (oodBad (chainSpec fold)) T) (hlate : ¬ FreshRateBad (lateBad (chainSpec fold)) T)
    {c : ChainView} {a₀ : RateAns} {msgs : List (Bytes × RateAns)} (hm : ChainMsgs T c a₀ msgs) {s : Bytes}
    (hslen : s.length = streamLen fold) (hsegs : c.segs = segs s 0 0 (blocksOf fold)) {spec : VerifierSpec}
    {statement : List E} {sts : List Bytes} {R : Reduced} (hcore : verifyCore fold spec statement s sts = some R)
    (kb : ∀ i, i < msgs.length → ℕ)
    (hkb : ∀ i (h : i < msgs.length), Born T (msgs[i].1 ++ [LeanPcs.chainTag]) msgs[i].2 (kb i h))
    {j n : ℕ} (hj : j < msgs.length) (hkn : ∀ i (hi : i < msgs.length), i ≤ j → kb i hi ≤ n) (hnT : n ≤ T.length)
    {log : Rpm.Log} (hlog : LeanPcs.commitQueries log = T.take (LeanPcs.commitQueries log).length)
    (htc : (LeanPcs.commitQueries log).length ≤ T.length) {inst : Instance}
    (hshW : inst.circuit.witnessShape = wShape0 fold) (hshQ : quotientShape inst.circuit = qShape0 fold)
    {W : WWords inst} {Q : QWords inst} (hW : LeanPcs.pcsExtractor inst.circuit.witnessShape (wCommit R) log = some W)
    (hQ : LeanPcs.pcsExtractor (quotientShape inst.circuit) (qCommit R) log = some Q) :
    List.Forall₂ (· ∈ ·) (wordsList inst W Q (j + 1))
      ((chainSpec fold).choiceList (rateEvals (T.take n)) ((msgs.take (j + 1)).map Prod.fst)) := by
  have hn : msgs.length = roundCount fold := by rw [hm.length, hsegs, segs_length_eq hslen]
  have hl : ((msgs.take (j + 1)).map Prod.fst).length = j + 1 := by simp only [List.length_map, List.length_take]; omega
  obtain ⟨hc0, hc1⟩ := commit_segs hslen hcore
  refine forall₂_choiceList_of (by rw [hl]; simp [wordsList]) fun i hi ↦ ?_
  rw [hl] at hi
  have hseg := hm.drop_head (k := i) (by omega)
  rw [hsegs] at hseg
  rw [wordsList_getD W Q hi, List.getElem_map, List.getElem_take]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte]
    exact mem_choices_of_extract hf hs hod hlate (hkb 0 _) (by omega) (by rw [hseg]; exact hc0) hshW
      (hkn 0 _ (by omega)) hnT
      hlog htc hW
  by_cases h1 : i = 1
  · subst h1
    simp only [one_ne_zero, ↓reduceIte]
    exact mem_choices_of_extract hf hs hod hlate (hkb 1 _) (by omega) (by rw [hseg]; exact hc1) hshQ
      (hkn 1 _ (by omega)) hnT
      hlog htc hQ
  · simp only [h0, h1, ↓reduceIte]
    unfold ChainSpec.choices
    rw [show (chainSpec fold).commit i _ = none by simp [chainSpec, commitOfSeg, h0, h1]]
    rfl

/-- π2's instances have the fold's shapes. -/
theorem shapes_instanceAt (hN : ∀ pi1, (circuitAt d pi1).logN = foldLogN fold) (st : Setup) :
    (instanceAt d st).circuit.witnessShape = wShape0 fold ∧ quotientShape (instanceAt d st).circuit = qShape0 fold :=
  ⟨by rw [instanceAt_circuit, Circuit.witnessShape, hN]; rfl, by rw [instanceAt_circuit, quotientShape, hN]; rfl⟩

/-- A verified reduction's stream has the fold's length. -/
theorem length_of_verifyCore {spec : VerifierSpec} {statement : List E} {s : Bytes} {sts : List Bytes}
    {R : Reduced} (h : verifyCore fold spec statement s sts = some R) : s.length = streamLen fold := by
  unfold verifyCore at h
  split_ifs at h with h'
  exact h'.symm

/-! ## The chain's argument -/

/-- **A challenge of the chain in its bad set is a bad step, a fresh bad rate answer or an unstable root** of the
transcript of the cut experiment's calls. -/
theorem chainHitV_bad (hN : ∀ pi1, (circuitAt d pi1).logN = foldLogN fold)
    {v : OutcomeV} {Lv : Rpm.Log}
    (hset : ∀ st, v.1.1.1 = some st → ∃ L1 L2, v.1.2 = L1 ++ L2 ∧
      CommitFacts (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape) st.pi1
        (LeanPcs.commitQueries L1))
    (hver : VerRuns (LeanPcs.commitQueries Lv) v.2) (h : ChainHitV fold d v) :
    PcsUse.CapBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshRateBad (allBad2 fold d program) (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshBad PcsUse.stableBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshRateBad (oodBad (chainSpec fold)) (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshRateBad (lateBad (chainSpec fold)) (LeanPcs.commitQueries (v.1.2 ++ Lv)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hc, hf, hs, hod, hlate⟩ := hno
  obtain ⟨st, input, P, c, R, hst, hin, hP, hx, hseed, hsegs, hcore, W, Q, hW, hQ, hbad⟩ := h
  set T := LeanPcs.commitQueries (v.1.2 ++ Lv) with hT
  have hf' : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T :=
    fun h' ↦ hf (freshRateBad_mono h' fun _ _ _ hb ↦ Or.inr (Or.inl hb))
  have hslen := length_of_verifyCore hcore
  -- the chain's messages, born in order
  obtain ⟨a₀, msgs, hm⟩ := chainMsgs_of_verRuns hc (fun _ ↦ PcsUse.mem_commitQueries_append_right) hver hx
  obtain ⟨kl, hl⟩ := born_of_answer hm.label
  choose kb hkb using fun i (h : i < msgs.length) ↦ born_of_answer (hm.answer i h)
  have hord := born_ordered (chainSpec fold) (rTriv fold) hf' hl hm.take_state kb hkb
  -- the bad round `j`, its message born at `kb j`
  obtain ⟨j, hj, hrb⟩ := badHit_roundBad (badHit_instOf hbad)
  have hjl : j < msgs.length := by rw [hm.length, hsegs, segs_length_eq hslen]; exact hj
  -- π1's honest commitment, a prefix of the transcript
  obtain ⟨L1, L2, hlog, hA⟩ := hset st hst
  have hpre : LeanPcs.commitQueries L1 <+: T := by
    rw [hT, hlog, List.append_assoc, PcsUse.commitQueries_append]
    exact List.prefix_append _ _
  rcases hc1 : c1Of d program (answersOf (T.take (kb j hjl))) with _ | c1
  · -- not read yet: round `j`'s message is born inside π1's commitment
    have hlenj : msgs[j].1.length = Spec.Pi1.stateBytes + segLen fold j := by
      rw [hm.fst j hjl, List.length_append, hm.length_head hjl, hsegs, segs_getD_length hslen]
    have hn := lt_of_c1Of_none hA hpre hc hs hc1
    have hx : 40 ≤ msgs[j].1.length := by rw [hlenj]; exact Nat.le_add_right _ _
    rcases j with _ | j
    · exact not_born_in_setup hA hpre hc hf (hkb 0 hjl) hn hx hl (hm.take_state 0 hjl)
    · exact not_born_in_setup hA hpre hc hf (hkb _ hjl) hn hx (hkb j (by omega)) (hm.take_state _ hjl)
  -- read: it is π1's honest commitment, and round `j`'s answer is in `BadAt2 j`
  have e1 : c1 = st.pi1 := by
    have h1 : c1Of d program (answersOf T) = some c1 :=
      honestCommitOf_mono (fun x v hx ↦ PcsUse.answersOf_take_end hs hx) hc1
    have h2 : c1Of d program (answersOf T) = some st.pi1 := hA.1 T _ hpre hc hs
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  subst e1
  have hlogT : LeanPcs.commitQueries v.1.2 = T.take (LeanPcs.commitQueries v.1.2).length := by
    rw [hT, PcsUse.commitQueries_append]
    exact (List.take_left' rfl).symm
  have htc : (LeanPcs.commitQueries v.1.2).length ≤ T.length := by
    rw [hT, PcsUse.commitQueries_append, List.length_append]
    omega
  have hkn : ∀ i (hi : i < msgs.length), i ≤ j → kb i hi ≤ kb j hjl := fun i hi hij ↦ by
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    exacts [((hord j hjl).2 i h).le, le_rfl]
  obtain ⟨hshW, hshQ⟩ := shapes_instanceAt hN ⟨st.pi1, default, []⟩
  refine not_bad_of_born' hf (hkb j hjl) (Or.inl ⟨j, hj, by simp, c.seedMsg, msgs.take j, ?_, st.pi1,
    by rw [lookupEval_digests]; exact hc1, P, ?_, wordsList (instOf d st.pi1) W Q (j + 1), ?_, ?_⟩)
  · rw [List.dropLast_concat]
    exact walk_eq (chainSpec fold) (rTriv fold) hf' hl hm.take_state kb hkb (hord j hjl).1 j hjl (hord j hjl).2
  · unfold labelInput
    rw [hseed, drop_label _ _ _ (length_iv _)]
    exact hP
  · rw [List.dropLast_concat, map_fst_take_succ hjl]
    exact forall₂_wordsList hf' hs hod hlate hm hslen hsegs hcore kb hkb hjl hkn (hkb j hjl).lt.le hlogT htc hshW hshQ
      hW hQ
  · rw [List.dropLast_concat, map_fst_take_succ hjl]
    exact roundBad_wordsList ((hm.roundBad_iff hslen hsegs hjl).mpr hrb)

end Pi2.Sound

end
