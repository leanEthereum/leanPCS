module

public import Pi2.Sound.ChainGame
public import Pi2.Sound.ChainRounds
public import Pi2.Sound.CommitFacts

/-!
# π2's chain off its bad answers: the steps

The steps by which a challenge of π2's verifier's chain in its bad set is, in the transcript of the cut experiment's
calls, a capacity-bad step (`PcsUse.CapBad`), a fresh bad rate answer, or an unstable root (`PcsUse.stableBad`). The
label and the chain messages are answered (`VerRuns`, `ChainMsgs`), each born after the one whose state it starts with
(`born_ordered`); its rates are the messages' rate answers (`ChainMsgs.rate`), from which the bad round `j` reads its
challenges (`roundBad_iff`). Round `0`'s segment names `W`'s commitment, round `1`'s `Q`'s (`commit_segs`), and the
words extracted under the named commitments are the choices there (`mem_choices_of_extract`, `forall₂_wordsList`).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open LeanVM (PermutationTranscript)
open PcsUse (FreshBad answersOf RunIn FwdIn)
open Security.Recursion (Setup)

/-! ## Prefixes of transcripts -/

/-- A prefix of a capacity-clean transcript is clean. -/
theorem capBad_prefix' {T T' : LeanVM.PermutationTranscript} (hp : T' <+: T) (h : ¬ PcsUse.CapBad T) :
    ¬ PcsUse.CapBad T' := by
  obtain ⟨u, rfl⟩ := hp
  have := PcsUse.not_capBad_take h T'.length
  rwa [List.take_left] at this

theorem freshRateBad_mono {B B' : RateBadSet} {T : LeanVM.PermutationTranscript} (h : FreshRateBad B T)
    (hB : ∀ H m a, B H m a → B' H m a) : FreshRateBad B' T := by
  obtain ⟨t, ht, m, a, h1, h2, h3⟩ := h
  exact ⟨t, ht, m, a, h1, h2, hB _ _ _ h3⟩

theorem not_bad_of_born' {B : RateBadSet} {T : LeanVM.PermutationTranscript} (hf : ¬ FreshRateBad B T) {m : Bytes}
    {a : RateAns} {k : ℕ} (hb : Born T m a k) : ¬ B (rateEvals (T.take k)) m a :=
  fun hB ↦ hf ⟨k, hb.lt, m, a, hb.after, hb.before, hB⟩

/-! ## Bytes -/

theorem length_stateOfA (a : RateAns) : (stateOfA a).length = Spec.Chain.stateBytes := by
  simp [stateOfA, length_rateOf, Spec.Chain.stateBytes]

/-- A rate list's entries' first `40` bytes. -/
theorem getD_map_take (l : List Bytes) (k n : ℕ) : (l.map (·.take n)).getD k [] = (l.getD k []).take n := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  rcases l[k]? with _ | x <;> simp

theorem chalAtRate_zero (a : RateAns) : chalAtRate a 0 = Spec.Chain.challengeOf (stateOfA a) := by
  unfold chalAtRate Spec.Chain.challengeAt Spec.Chain.challengeOf stateOfA
  rw [List.drop_take, List.take_take]
  rfl

theorem slice_slice (s : Bytes) {a b x y : ℕ} (hxy : x ≤ y) (hy : y ≤ b - a) :
    slice (slice s a b) x y = slice s (a + x) (a + y) := by
  unfold slice
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem drop_label (x y z : Bytes) (hy : y.length = Spec.Chain.stateBytes) :
    (x ++ y ++ z).drop (x.length + Spec.Chain.stateBytes) = z := by
  rw [show x.length + Spec.Chain.stateBytes = (x ++ y).length by simp [hy], List.drop_left]

/-- The instance's IV has `40` bytes. -/
theorem length_iv (inst : Instance) : inst.iv.length = Spec.Chain.stateBytes := PcsUse.length_chainState _

theorem segs_getD_zero {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 0 [] = slice s 0 160 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, blockBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

theorem segs_getD_one {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 1 [] = slice s 160 200 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, blockBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

/-- **The commitments a verified reduction names**, at the stream's bytes. -/
theorem commits_of_verifyCore {fold : Fold} {spec : VerifierSpec} {statement : List E} {s : Bytes}
    {sts : List Bytes} {R : Reduced} (h : verifyCore fold spec statement s sts = some R) :
    wCommit R = ⟨Spec.LeanPcs.digestOfBytes (slice s 120 160)⟩ ∧
      qCommit R = ⟨Spec.LeanPcs.digestOfBytes (slice s 160 200)⟩ := by
  unfold verifyCore at h
  split_ifs at h with hlen
  have hw : slice s 120 136 ++ slice s 136 160 = slice s 120 160 := slice_append (by omega) (by omega)
  have hq : slice s 160 176 ++ slice s 176 200 = slice s 160 200 := slice_append (by omega) (by omega)
  cases fold with
  | values =>
    obtain ⟨vv, hvv, hhead, -⟩ := viewValues_results statement s sts
    simp only [coreOf, coreValues, blocksOf, hvv, Option.bind_some] at h
    split_ifs at h
    cases h
    have hl : s.length = 416 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) vv.head.alpha vv.head.gamma vv.head.t
    rw [← hhead] at HF
    refine ⟨?_, ?_⟩
    · simp only [wCommit, valuesReduced, HF.wRoot, hw]
    · simp only [qCommit, valuesReduced, HF.qRoot, hq]
  | block =>
    obtain ⟨bv, hbv, hhead⟩ := viewBlock_results statement s sts
    simp only [coreOf, coreBlock, blocksOf, hbv, Option.bind_some] at h
    have hl : s.length = 680 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) bv.head.alpha bv.head.gamma bv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, hqr⟩ := blockTail_head h
    unfold wCommit qCommit
    rw [hwr, hqr, HF.wRoot, HF.qRoot, hw, hq]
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
    (h : ∀ i (hi : i < xs.length), ws.getD i none ∈ S.choices H i (xs[i].drop Spec.Chain.stateBytes)) :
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
theorem born_ordered {St : Type} (S : ChainSpec St) (R : Pi2.Rounds.RbrPiop S.rounds St Words)
    {T : LeanVM.PermutationTranscript} (hf : ¬ FreshRateBad (allBad S R) T) {lab : Bytes} {a₀ : RateAns} {kl : ℕ}
    (hl : Born T (lab ++ [LeanPcs.chainTag]) a₀ kl) {msgs : List (Bytes × RateAns)}
    (hs : ∀ k (hk : k < msgs.length),
      msgs[k].1.take Spec.Chain.stateBytes = stateOfA (((lab, a₀) :: msgs)[k]'(by simp; omega)).2)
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
structure ChainMsgs (T : LeanVM.PermutationTranscript) (c : ChainView) (a₀ : RateAns) (msgs : List (Bytes × RateAns)) :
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
theorem chainMsgs_of_verRuns {T T' : LeanVM.PermutationTranscript} (hc : ¬ PcsUse.CapBad T) (hsub : ∀ e ∈ T', e ∈ T)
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

variable {T : LeanVM.PermutationTranscript} {c : ChainView} {a₀ : RateAns} {msgs : List (Bytes × RateAns)}

/-- Message `k + 1` starts with rate `k`'s answer's state. -/
theorem stateAt_succ (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    stateAt c.seed c.rates (k + 1) = stateOfA msgs[k].2 := by
  unfold stateAt
  rw [List.getD_cons_succ, getD_map_take, h.rate k hk]
  rfl

/-- Every message starts with a `40`-byte state. -/
theorem length_head (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    (stateAt c.seed c.rates k).length = Spec.Chain.stateBytes := by
  rcases k with _ | k
  · simp [stateAt, h.seed, length_stateOfA]
  · rw [h.stateAt_succ (by omega), length_stateOfA]

/-- **The chain links**: message `k` starts with the state of the answer before it, the label's for `k = 0`. -/
theorem take_state (h : ChainMsgs T c a₀ msgs) (k : ℕ) (hk : k < msgs.length) :
    msgs[k].1.take Spec.Chain.stateBytes = stateOfA (((c.seedMsg, a₀) :: msgs)[k]'(by simp; omega)).2 := by
  rw [h.fst k hk, List.take_append_of_le_length (by rw [h.length_head hk]),
    List.take_of_length_le (by rw [h.length_head hk])]
  rcases k with _ | k
  · simp [stateAt, h.seed]
  · rw [List.getElem_cons_succ, h.stateAt_succ (by omega)]

/-- Message `k` without its state is segment `k`. -/
theorem drop_head (h : ChainMsgs T c a₀ msgs) {k : ℕ} (hk : k < msgs.length) :
    msgs[k].1.drop Spec.Chain.stateBytes = c.segs.getD k [] := by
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

variable {fold : Fold}

/-! ## The words -/

/-- **Round `0`'s segment names `W`'s commitment, round `1`'s `Q`'s**, as the verified reduction reads them. -/
theorem commit_segs {spec : VerifierSpec} {statement : List E} {s : Bytes} {sts : List Bytes} {R : Reduced}
    (hslen : s.length = streamLen fold) (h : verifyCore fold spec statement s sts = some R) :
    (chainSpec fold).commit 0 ((segs s 0 0 (blocksOf fold)).getD 0 []) = some (wShape0 fold, wCommit R) ∧
      (chainSpec fold).commit 1 ((segs s 0 0 (blocksOf fold)).getD 1 []) = some (qShape0 fold, qCommit R) := by
  obtain ⟨hwc, hqc⟩ := commits_of_verifyCore h
  simp only [chainSpec, commitOfSeg, ↓reduceIte, one_ne_zero]
  rw [segs_getD_zero hslen, segs_getD_one hslen, hwc, hqc, slice_slice _ (by omega) (by omega),
    slice_slice _ (by omega) (by omega)]
  exact ⟨rfl, rfl⟩

/-- **Words extracted under the commitment a chain message names are among its choices** from its birth on: the
sole survivor under the commitment it names (`mem_survOf`), at the shape the commitment names. -/
theorem mem_choices_of_extract {T : LeanVM.PermutationTranscript}
    (hf : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T) (hs : ¬ FreshBad PcsUse.stableBad T)
    {x : Bytes}
    {a : RateAns} {k : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) a k) {i : ℕ} (hi : i < roundCount fold)
    {sh sh' : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment}
    (hc : (chainSpec fold).commit i (x.drop Spec.Chain.stateBytes) = some (sh, cm))
    (hsh : sh' = sh) {n : ℕ} (hkn : k ≤ n) (hnT : n ≤ T.length) {log : Rpm.Log}
    (hlog : LeanPcs.commitQueries log = T.take (LeanPcs.commitQueries log).length)
    (htc : (LeanPcs.commitQueries log).length ≤ T.length) {W : Vector K (2 ^ sh'.n)}
    (hW : LeanPcs.pcsExtractor sh' cm log = some W) :
    some ⟨sh'.n, W⟩ ∈ (chainSpec fold).choices (rateEvals (T.take n)) i (x.drop Spec.Chain.stateBytes) := by
  unfold ChainSpec.choices
  rw [hc]
  exact mem_image_cast hsh W (mem_survOf (chainSpec fold) (rTriv fold) hf hs hb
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
theorem forall₂_wordsList {T : LeanVM.PermutationTranscript}
    (hf : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T) (hs : ¬ FreshBad PcsUse.stableBad T)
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
    exact mem_choices_of_extract hf hs (hkb 0 _) (by omega) (by rw [hseg]; exact hc0) hshW
      (hkn 0 _ (by omega)) hnT
      hlog htc hW
  by_cases h1 : i = 1
  · subst h1
    simp only [one_ne_zero, ↓reduceIte]
    exact mem_choices_of_extract hf hs (hkb 1 _) (by omega) (by rw [hseg]; exact hc1) hshQ
      (hkn 1 _ (by omega)) hnT
      hlog htc hQ
  · simp only [h0, h1, ↓reduceIte]
    unfold ChainSpec.choices
    rw [show (chainSpec fold).commit i _ = none by simp [chainSpec, commitOfSeg, h0, h1]]
    rfl

/-- A verified reduction's stream has the fold's length. -/
theorem length_of_verifyCore {spec : VerifierSpec} {statement : List E} {s : Bytes} {sts : List Bytes}
    {R : Reduced} (h : verifyCore fold spec statement s sts = some R) : s.length = streamLen fold := by
  unfold verifyCore at h
  split_ifs at h with h'
  exact h'.symm

end Pi2.Sound

end
