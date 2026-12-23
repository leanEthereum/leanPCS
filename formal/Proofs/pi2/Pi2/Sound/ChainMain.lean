module

public import Pi2.Sound.ChainGame
public import Pi2.Sound.ChainRounds

/-!
# π2's chain off its bad answers

**`chainHitV_bad`**: a challenge of π2's verifier's chain in its bad set (`ChainHitV`) is, in the transcript of the
cut experiment's calls, a capacity-bad step (`PcsUse.CapBad`), a fresh rate answer in `allBad2`, or an unstable root
(`PcsUse.stableBad`). The label and the chain messages are answered (`VerRuns`), each born after the one whose state
it starts with (`born_before`). The bad round `j` (`badHit_roundBad`) has its message born at a step `K`; π1's setup
commitment is read off the answers there (`c1Of`) or not:

* read: it is the setups' (π1's honest commitment's answers are stable, `C1Facts`), the walk from round `j`'s message
  finds the label and the messages before it (`walk_eq`), the words extracted under the named roots are candidates
  there (`mem_candsOf`), so the answer is in `BadAt2 j`;
* not read: `K` is inside π1's honest commitment, whose Keccak-256 evaluations are out-of-domain inputs (`55` bytes)
  or start a leaf (`C1Facts`); round `j`'s message is no out-of-domain input, so the state it starts with, its
  predecessor's answer's, starts a leaf: `fixedBad` at the predecessor's birth.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Pi1.Sound.Chain Pi1.Sound.Rate
open LeanVM (PermutationTranscript)
open PcsUse (FreshBad answersOf RunIn FwdIn)
open Security.Recursion (Setup instanceAt circuitAt)

/-! ## Prefixes of transcripts -/

theorem capFree_take {L : PcsUse.SimLog} (h : PcsUse.CapFree L) (K : ℕ) : PcsUse.CapFree (L.take K) := by
  intro t ht
  have htK : t < K := by simp at ht; omega
  have htL : t < L.length := by simp at ht; omega
  rw [List.take_take, Nat.min_eq_left htK.le, List.getElem_take]
  exact h t htL

theorem capBad_take {T : PermutationTranscript} (h : ¬ PcsUse.CapBad T) (K : ℕ) : ¬ PcsUse.CapBad (T.take K) :=
  fun hb ↦ h fun hT ↦ hb (by rw [List.map_take]; exact capFree_take hT K)

theorem capBad_prefix {T T' : PermutationTranscript} (hp : T' <+: T) (h : ¬ PcsUse.CapBad T) :
    ¬ PcsUse.CapBad T' := by
  obtain ⟨u, rfl⟩ := hp
  have := capBad_take h T'.length
  rwa [List.take_left] at this

theorem freshBad_take {Bad : PcsUse.BadSet} {T : PermutationTranscript} (h : ¬ FreshBad Bad T) (K : ℕ) :
    ¬ FreshBad Bad (T.take K) := by
  rintro ⟨t, ht, m, d, h1, h2⟩
  have htK : t < K := by simp at ht; omega
  refine h ⟨t, by simp at ht; omega, m, d, ?_, ?_⟩
  · rwa [List.take_take, Nat.min_eq_left (by omega)] at h1
  · rwa [List.take_take, Nat.min_eq_left htK.le] at h2

theorem freshRateBad_mono {B B' : RateBadSet} {T : PermutationTranscript} (h : FreshRateBad B T)
    (hB : ∀ H m a, B H m a → B' H m a) : FreshRateBad B' T := by
  obtain ⟨t, ht, m, a, h1, h2, h3⟩ := h
  exact ⟨t, ht, m, a, h1, h2, hB _ _ _ h3⟩

theorem not_bad_of_born' {B : RateBadSet} {T : PermutationTranscript} (hf : ¬ FreshRateBad B T) {m : Bytes}
    {a : RateAns} {k : ℕ} (hb : Born T m a k) : ¬ B (rateEvals (T.take k)) m a :=
  fun hB ↦ hf ⟨k, hb.lt, m, a, hb.after, hb.before, hB⟩

/-! ## Bytes -/

theorem length_stateOfA (a : RateAns) : (stateOfA a).length = 32 := by
  simp [stateOfA, length_rateOf]

theorem slice_slice (s : Bytes) {a b x y : ℕ} (hxy : x ≤ y) (hy : y ≤ b - a) :
    slice (slice s a b) x y = slice s (a + x) (a + y) := by
  unfold slice
  rw [List.drop_take, List.take_take, List.drop_drop]
  congr 1
  omega

theorem drop_label (x y z : Bytes) (hy : y.length = 32) : (x ++ y ++ z).drop (x.length + 32) = z := by
  rw [show x.length + 32 = (x ++ y).length by simp [hy], List.drop_left]

theorem length_iv (inst : Instance) : inst.iv.length = 32 := by
  simp only [Instance.iv, PcsUse.length_keccak256]

theorem segs_getD_zero {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 0 [] = slice s 0 184 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, sumcheckBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

theorem segs_getD_two {fold : Fold} {s : Bytes} (hl : s.length = streamLen fold) :
    (segs s 0 0 (blocksOf fold)).getD 2 [] = slice s 184 248 := by
  cases fold <;>
  · simp only [streamLen, blocksOf, tailOf, valuesBlocks, sumcheckBlocks, headBlocks] at hl ⊢
    simp [segs, hl]

theorem segLen_ne {fold : Fold} {k : ℕ} (hk : k < roundCount fold) : segLen fold k ≠ 22 := by
  cases fold <;> simp only [roundCount] at hk <;> interval_cases k <;> decide

/-- **The commitments a verified reduction names**, at the stream's bytes. -/
theorem commits_of_verifyCore {fold : Fold} {spec : VerifierSpec} {statement : List E} {s : Bytes}
    {sts : List Bytes} {R : Reduced} (h : verifyCore fold spec statement s sts = some R) :
    wCommit R = ⟨LeanPcs.digestOfBytes (slice s 120 160), Pi1.scalarOfBytes (slice s 160 184)⟩ ∧
      qCommit R = ⟨LeanPcs.digestOfBytes (slice s 184 224), Pi1.scalarOfBytes (slice s 224 248)⟩ := by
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
  | sumcheck =>
    obtain ⟨sv, hsv, hhead, -, -, -⟩ := viewSumcheck_results statement s sts
    simp only [coreOf, coreSumcheck, blocksOf, tailOf, hsv, Option.bind_some] at h
    have hl : s.length = 800 := hlen.symm
    have HF := headFacts statement (s := s) (by omega) sv.head.alpha sv.head.gamma sv.head.t
    rw [← hhead] at HF
    obtain ⟨-, hwr, hwo, hqr, hqo⟩ := sumcheckTail_head h
    unfold wCommit qCommit
    rw [hwr, hwo, hqr, hqo, HF.wRoot, HF.wOod, HF.qRoot, HF.qOod, hw, hq]
    exact ⟨rfl, rfl⟩

/-! ## Words and choices -/

theorem extract_cast {sh sh' : LeanPcs.Shape} (h : sh = sh') {cm : LeanPcs.Commitment} {log : Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    LeanPcs.pcsExtractor sh' cm log = some (h ▸ W) := by
  subst h
  exact hW

theorem mem_image_cast {sh sh' : LeanPcs.Shape} (h : sh' = sh) (W : Vector K (2 ^ sh'.n))
    {S : Set (Vector K (2 ^ sh.n))} (hW : h ▸ W ∈ S) :
    (some ⟨sh'.n, W⟩ : Option Words) ∈ (fun w ↦ some ⟨sh.n, w⟩) '' S := by
  subst h
  exact ⟨W, hW, rfl⟩

theorem wordsAs_some (n : ℕ) (W : Vector K (2 ^ n)) : wordsAs n (some ⟨n, W⟩) = some W := by
  simp [wordsAs]

/-- **A choice of words for each message**, in order. -/
theorem forall₂_choiceList {S : ChainSpec Unit} {H : RateEvals} {xs : List Bytes} {ws : List (Option Words)}
    (hl : ws.length = xs.length) (h : ∀ i (hi : i < xs.length), ws.getD i none ∈ S.choices H i (xs[i].drop 32)) :
    List.Forall₂ (· ∈ ·) ws (S.choiceList H xs) := by
  rw [List.forall₂_iff_get]
  refine ⟨by simp [ChainSpec.choiceList, hl], fun i h1 h2 ↦ ?_⟩
  have hi : i < xs.length := by rw [← hl]; exact h1
  have := h i hi
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some] at this
  simpa [ChainSpec.choiceList] using this

/-- Round `j`'s bad set for `j < 2` reads no `Q`. -/
theorem roundBad_q {fold : Fold} {bad : BadSets} {inst : Instance} {statement : List E} {s : Bytes}
    {sts : List Bytes} {W : Option (WWords inst)} {Q Q' : Option (QWords inst)} {j : ℕ} {c : E} (hj : j < 2)
    (h : roundBad fold bad inst statement s sts W Q j c) : roundBad fold bad inst statement s sts W Q' j c := by
  rcases j with _ | _ | j
  · exact h
  · exact h
  · omega

/-! ## The chain's argument -/

/-- **What the chain argument takes of π1's honest commitment `c` and its transcript `Tc`**: on any transcript it
starts, without a bad step or a changed answer, π1's setup commitment is read off the answers; and its own
Keccak-256 evaluations are out-of-domain inputs or start a leaf. -/
def C1Facts (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program) (c : LeanPcs.Commitment)
    (Tc : PermutationTranscript) : Prop :=
  (∀ (T : PermutationTranscript) (Bad : PcsUse.BadSet), Tc <+: T → ¬ PcsUse.CapBad T → ¬ FreshBad Bad T →
      c1Of d program (answersOf T) = some c) ∧
    (¬ PcsUse.CapBad Tc → ∀ t m d', (m, d') ∈ LeanPcs.pcsEvaluations (Tc.take t) →
      m.getLast? = some LeanPcs.keccakTag → m.length = 55 ∨
        (33 ≤ m.length → m.take 32 ∈ leafHeads (Spec.Pi1.setupShape d.pi1Shape) (Spec.Pi1.setupWords program d.pi1Shape)))

variable {fold : Fold} {d : Spec.Recursion.Deployment} {program : Spec.KeccakVm.Program}

set_option maxHeartbeats 1000000 in
/-- **A challenge of the chain in its bad set is a bad step, a fresh bad rate answer or an unstable root** of the
transcript of the cut experiment's calls. -/
theorem chainHitV_bad (hN : ∀ pi1, (circuitAt d pi1).logN = foldLogN fold)
    (hmono : ∀ A A' c, c1Of d program A = some c → (∀ x v, A x = some v → A' x = some v) →
      c1Of d program A' = some c)
    {v : OutcomeV} {Lv : Rpm.Log}
    (hset : ∀ st, v.1.1.1 = some st → ∃ L1 L2, v.1.2 = L1 ++ L2 ∧
      C1Facts d program st.pi1 (LeanPcs.commitQueries L1))
    (hver : VerRuns (LeanPcs.commitQueries Lv) v.2) (h : ChainHitV fold d v) :
    PcsUse.CapBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshRateBad (allBad2 fold d program) (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshBad PcsUse.stableBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hc, hf, hs⟩ := hno
  obtain ⟨st, input, P, c, R, hst, hin, hP, hx, hseed, hsegs, hcore, W, Q, hW, hQ, hbad⟩ := h
  set T := LeanPcs.commitQueries (v.1.2 ++ Lv) with hT
  have hf' : ¬ FreshRateBad (allBad (chainSpec fold) (rTriv fold)) T :=
    fun h' ↦ hf (freshRateBad_mono h' fun _ _ _ hb ↦ Or.inr (Or.inl hb))
  obtain ⟨⟨t0, ht0, hseed0⟩, hlen, hruns⟩ := hver c (some R) hx
  have hsub : ∀ e ∈ LeanPcs.commitQueries Lv, e ∈ T := PcsUse.mem_commitQueries_right
  -- the stream
  set s := input.drop claimBytesLen with hsdef
  have hslen : s.length = streamLen fold := by
    unfold verifyCore at hcore
    split_ifs at hcore with h'
    exact h'.symm
  have hn : c.segs.length = roundCount fold := by rw [hsegs]; exact segs_length_eq hslen
  -- the messages and their answers
  choose tk htk hstk using hruns
  let xs : List Bytes := List.ofFn fun k : Fin c.segs.length ↦ (c.seed :: c.states).getD k [] ++ c.segs[k]
  let msgs : List (Bytes × RateAns) := List.ofFn fun k : Fin c.segs.length ↦ (xs[k]'(by simp [xs]), (tk k k.2).1)
  have hml : msgs.length = c.segs.length := by simp [msgs]
  have hxl : xs.length = c.segs.length := by simp [xs]
  have hmx : ∀ k (hk : k < msgs.length), msgs[k].1 = xs[k]'(by rw [hxl, ← hml]; exact hk) := fun k hk ↦ by
    simp [msgs]
  have hma : ∀ k (hk : k < msgs.length), msgs[k].2 = (tk k (by rw [← hml]; exact hk)).1 := fun k hk ↦ by
    simp [msgs]
  have hxk : ∀ k (hk : k < xs.length), xs[k] = (c.seed :: c.states).getD k [] ++ c.segs[k]'(by rw [← hxl]; exact hk) :=
    fun k hk ↦ by simp [xs]
  have hlab : rateAnswersOf T (c.seedMsg ++ [LeanPcs.keccakTag]) = some t0.1 :=
    rateAnswersOf_of_run hc (ht0.mono fun _ hp ↦ FwdIn.mono hsub hp)
  have hmsg : ∀ k (hk : k < msgs.length), rateAnswersOf T (msgs[k].1 ++ [LeanPcs.keccakTag]) = some msgs[k].2 :=
    fun k hk ↦ by
      rw [hmx, hma, hxk]
      exact rateAnswersOf_of_run hc ((htk k _).mono fun _ hp ↦ FwdIn.mono hsub hp)
  have hst32 : ∀ k (hk : k < msgs.length), ((c.seed :: c.states).getD k []).length = 32 := fun k hk ↦ by
    rcases k with _ | k
    · simp [hseed0, length_stateOfA]
    · have := hstk k (by rw [← hml]; omega)
      simp only [List.getD_cons_succ]
      rw [this, length_stateOfA]
  have hchain : ∀ k (hk : k < msgs.length),
      msgs[k].1.take 32 = stateOfA (((c.seedMsg, t0.1) :: msgs)[k]'(by simp; omega)).2 := fun k hk ↦ by
    rw [hmx, hxk, List.take_append_of_le_length (by rw [hst32 k hk]), List.take_of_length_le (by rw [hst32 k hk])]
    rcases k with _ | k
    · simp [hseed0]
    · simp only [List.getD_cons_succ, List.getElem_cons_succ]
      rw [hstk k (by rw [← hml]; omega), hma]
  -- the births, in order
  obtain ⟨kl, hl⟩ := born_of_answer hlab
  have hB : ∀ i (h : i < msgs.length), ∃ k, Born T (msgs[i].1 ++ [LeanPcs.keccakTag]) msgs[i].2 k :=
    fun i h ↦ born_of_answer (hmsg i h)
  choose kb hkb using hB
  have hord : ∀ i (h : i < msgs.length), kl < kb i h ∧ ∀ i' (h' : i' < i), kb i' (by omega) < kb i h := by
    intro i
    induction i with
    | zero =>
      intro h
      have h0 := hchain 0 h
      simp only [List.getElem_cons_zero] at h0
      exact ⟨born_before (chainSpec fold) (rTriv fold) hf' hl (hkb 0 h) (take_append_tag h0),
        fun _ h' ↦ absurd h' (Nat.not_lt_zero _)⟩
    | succ i ih =>
      intro h
      have h1 := hchain (i + 1) h
      simp only [List.getElem_cons_succ] at h1
      have hlt := born_before (chainSpec fold) (rTriv fold) hf' (hkb i (by omega)) (hkb (i + 1) h)
        (take_append_tag h1)
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      refine ⟨ih1.trans hlt, fun i' h' ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp h' with h'' | rfl
      · exact (ih2 i' h'').trans hlt
      · exact hlt
  -- the bad round
  obtain ⟨j, hj, hrb⟩ := badHit_roundBad (badHit_instOf hbad)
  have hjl : j < msgs.length := by rw [hml, hn]; exact hj
  set K := kb j hjl with hK
  have hKT : K ≤ T.length := (hkb j hjl).lt.le
  -- π1's honest commitment
  obtain ⟨L1, L2, hlog, hA, hBf⟩ := hset st hst
  have hpre : LeanPcs.commitQueries L1 <+: T := by
    rw [hT, hlog, List.append_assoc, PcsUse.commitQueries_append]
    exact List.prefix_append _ _
  have hc1T : c1Of d program (answersOf T) = some st.pi1 := hA T _ hpre hc hs
  rcases hc1 : c1Of d program (LeanVM.RpmVcv.lookupEval (digests (rateEvals (T.take K)))) with _ | c1
  · -- round `j`'s message is born inside π1's commitment
    rw [lookupEval_digests] at hc1
    have hKc : K < (LeanPcs.commitQueries L1).length := by
      by_contra hge
      push Not at hge
      have hpre' : LeanPcs.commitQueries L1 <+: T.take K := by
        obtain ⟨u, hu⟩ := hpre
        refine ⟨u.take (K - (LeanPcs.commitQueries L1).length), ?_⟩
        rw [← hu, List.take_append, List.take_of_length_le hge]
      rw [hA (T.take K) _ hpre' (capBad_take hc K) (freshBad_take hs K)] at hc1
      cases hc1
    have hTK : T.take (K + 1) = (LeanPcs.commitQueries L1).take (K + 1) := by
      obtain ⟨u, hu⟩ := hpre
      rw [← hu, List.take_append_of_le_length (by omega)]
    have hev : (msgs[j].1 ++ [LeanPcs.keccakTag], msgs[j].2.digest) ∈
        LeanPcs.pcsEvaluations ((LeanPcs.commitQueries L1).take (K + 1)) := by
      have h2 := PcsUse.lookupEval_mem (hkb j hjl).after
      rw [hTK] at h2
      rw [pcsEvaluations_eq_map]
      exact List.mem_map.mpr ⟨_, h2, rfl⟩
    have hlenj : msgs[j].1.length = 32 + segLen fold j := by
      rw [hmx, hxk, List.length_append, hst32 j hjl]
      congr 1
      have := segs_getD_length hslen j
      rw [← hsegs, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
      exact this
    rcases hBf (capBad_prefix hpre hc) (K + 1) _ _ hev (by simp) with h55 | h33
    · simp only [List.length_append, List.length_singleton, hlenj] at h55
      exact segLen_ne hj (by omega)
    · have hm := h33 (by simp [hlenj])
      rw [List.take_append_of_le_length (by omega), hchain j hjl] at hm
      rcases j with _ | j
      · exact not_bad_of_born' hf hl (Or.inr (Or.inr ⟨by simp, by simpa using hm⟩))
      · exact not_bad_of_born' hf (hkb j (by omega)) (Or.inr (Or.inr ⟨by simp, by simpa using hm⟩))
  · -- round `j`'s message is born after π1's commitment: its answer is in `BadAt2 j`
    rw [lookupEval_digests] at hc1
    have e1 : c1 = st.pi1 := by
      have := hmono _ _ _ hc1 fun x v hx ↦ PcsUse.answersOf_take_end hs hx
      rw [hc1T] at this
      exact (Option.some.inj this).symm
    subst e1
    apply not_bad_of_born' hf (hkb j hjl)
    -- the extraction's log, a prefix of the transcript
    have hlogT : LeanPcs.commitQueries v.1.2 = T.take (LeanPcs.commitQueries v.1.2).length := by
      rw [hT, PcsUse.commitQueries_append]
      exact (List.take_left' rfl).symm
    have htc : (LeanPcs.commitQueries v.1.2).length ≤ T.length := by
      rw [hT, PcsUse.commitQueries_append, List.length_append]
      omega
    -- the shapes and the commitments named
    have hshW : (instanceAt d st).circuit.witnessShape = wShape0 fold := by
      rw [instanceAt_circuit, Circuit.witnessShape, hN]
      rfl
    have hshQ : quotientShape (instanceAt d st).circuit = qShape0 fold := by
      rw [instanceAt_circuit, quotientShape, hN]
      rfl
    obtain ⟨hwc, hqc⟩ := commits_of_verifyCore hcore
    have hmapx : msgs.map Prod.fst = xs :=
      List.ext_getElem (by simp [hml, hxl]) fun k h1 _ ↦ by
        rw [List.getElem_map]
        exact hmx k (by simpa using h1)
    have hxseg : ∀ k (hk : k < xs.length), xs[k].drop 32 = (segs s 0 0 (blocksOf fold)).getD k [] := fun k hk ↦ by
      rw [hxk, List.drop_left' (hst32 k (by rw [hml, ← hxl]; exact hk)), ← hsegs, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [← hxl]; exact hk), Option.getD_some]
    have hcm : ∀ i (hi : i < xs.length), i = 0 ∨ i = 2 → ∃ sh cm,
        (chainSpec fold).commit i (xs[i].drop 32) = some (sh, cm) ∧
          (i = 0 → sh = wShape0 fold ∧ cm = wCommit R) ∧ (i = 2 → sh = qShape0 fold ∧ cm = qCommit R) := by
      intro i hi h02
      rw [hxseg i hi]
      rcases h02 with rfl | rfl
      · refine ⟨_, _, rfl, fun _ ↦ ⟨rfl, ?_⟩, fun h ↦ absurd h (by decide)⟩
        rw [segs_getD_zero hslen, hwc, slice_slice _ (by omega) (by omega), slice_slice _ (by omega) (by omega)]
      · refine ⟨_, _, rfl, fun h ↦ absurd h (by decide), fun _ ↦ ⟨rfl, ?_⟩⟩
        rw [segs_getD_two hslen, hqc, slice_slice _ (by omega) (by omega), slice_slice _ (by omega) (by omega)]
    -- the births of rounds `0` and `2`, before round `j`'s
    have hk0 : ∀ i (hi : i < msgs.length), i ≤ j → kb i hi ≤ K := fun i hi hij ↦ by
      rcases Nat.lt_or_eq_of_le hij with h | rfl
      · exact ((hord j hjl).2 i h).le
      · exact le_rfl
    -- the words: candidates where named
    let ws : List (Option Words) := (List.range (j + 1)).map fun i ↦
      if i = 0 then some ⟨(instanceAt d st).circuit.witnessShape.n, W⟩
      else if i = 2 then some ⟨(quotientShape (instanceAt d st).circuit).n, Q⟩ else none
    have hwsi : ∀ i, i < j + 1 → ws.getD i none = if i = 0 then some ⟨(instanceAt d st).circuit.witnessShape.n, W⟩
        else if i = 2 then some ⟨(quotientShape (instanceAt d st).circuit).n, Q⟩ else none := fun i hi ↦ by
      simp [ws, List.getD_eq_getElem?_getD, hi]
    have hxs : (msgs.take j).map Prod.fst ++ [(msgs[j].1 ++ [LeanPcs.keccakTag]).dropLast] = xs.take (j + 1) := by
      rw [List.dropLast_concat, ← hmapx, ← List.map_take, List.take_succ_eq_append_getElem hjl, List.map_append]
      rfl
    have hxlj : (xs.take (j + 1)).length = j + 1 := by
      rw [List.length_take, hxl, ← hml]
      omega
    refine Or.inl ⟨j, hj, by simp, c.seedMsg, msgs.take j, ?_, st.pi1, by rw [lookupEval_digests]; exact hc1, P, ?_,
      ws, ?_, ?_⟩
    · rw [List.dropLast_concat]
      exact walk_eq (chainSpec fold) (rTriv fold) hf' hl hchain kb hkb (hord j hjl).1 j hjl (hord j hjl).2
    · unfold labelInput
      rw [hseed, drop_label _ _ _ (length_iv _)]
      exact hP
    · rw [hxs]
      refine forall₂_choiceList (by simp [ws, hxlj]) fun i hi ↦ ?_
      have hij : i < j + 1 := by rw [hxlj] at hi; exact hi
      have hix : i < xs.length := by rw [hxl, ← hml]; omega
      rw [hwsi i hij, List.getElem_take]
      have hmi : msgs[i].1 = xs[i] := hmx i (by omega)
      by_cases h0 : i = 0
      · subst h0
        obtain ⟨sh, cm, hc', hw', -⟩ := hcm 0 hix (Or.inl rfl)
        obtain ⟨rfl, rfl⟩ := hw' rfl
        unfold ChainSpec.choices
        rw [hc']
        refine mem_image_cast hshW W (mem_candsOf (chainSpec fold) (rTriv fold) hf' hs (hkb 0 (by omega))
          (by simp [chainSpec, roundCount]; cases fold <;> decide) (by rw [hmi]; exact hc') (hk0 0 _ (Nat.zero_le _))
          hKT hlogT htc (extract_cast hshW hW))
      by_cases h2 : i = 2
      · subst h2
        obtain ⟨sh, cm, hc', -, hq'⟩ := hcm 2 hix (Or.inr rfl)
        obtain ⟨rfl, rfl⟩ := hq' rfl
        unfold ChainSpec.choices
        rw [hc']
        refine mem_image_cast hshQ Q (mem_candsOf (chainSpec fold) (rTriv fold) hf' hs (hkb 2 (by omega))
          (by simp [chainSpec, roundCount]; cases fold <;> decide) (by rw [hmi]; exact hc') (hk0 2 _ (by omega))
          hKT hlogT htc (extract_cast hshQ hQ))
      · rw [if_neg h0, if_neg h2]
        unfold ChainSpec.choices
        rw [show (chainSpec fold).commit i (xs[i].drop 32) = none by simp [chainSpec, commitOfSeg, h0, h2]]
        rfl
    · -- the round's bad set
      have hstream : streamOf (xs.take (j + 1)) = s.take (segEnd fold j) :=
        streamOf_take hslen (by rw [hxl, hn]) hxseg
      have hstates : (msgs.take j).map (fun p ↦ stateOfA p.2) = c.states.take j := by
        refine List.ext_getElem (by simp [hml, hlen]) fun k h1 _ ↦ ?_
        have hk : k < msgs.length := by simp at h1; omega
        rw [List.getElem_map, List.getElem_take, List.getElem_take, hma k hk]
        have := hstk k (by rw [← hml]; exact hk)
        rw [← this, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hlen, ← hml]; exact hk),
          Option.getD_some]
      have hchal : chalAtRate msgs[j].2 0 = chOf c.states j := by
        rw [chOf, hstk j (by rw [← hml]; exact hjl), ← hma j hjl, stateOfA, Pi1.Graph.challengeOf_take]
        rfl
      have r1 := (roundBad_take hj le_rfl).mpr hrb
      rw [← hstream, ← hstates, ← hchal, ← hxs] at r1
      have hw0 : wordsAs (instOf d st.pi1).circuit.witnessShape.n (ws.getD 0 none) = some W := by
        rw [hwsi 0 (by omega), if_pos rfl]
        exact wordsAs_some _ W
      rw [hw0]
      by_cases hj2 : 2 ≤ j
      · have hw2 : wordsAs (quotientShape (instOf d st.pi1).circuit).n (ws.getD 2 none) = some Q := by
          rw [hwsi 2 (by omega), if_neg (by decide), if_pos rfl]
          exact wordsAs_some _ Q
        rw [hw2]
        exact r1
      · exact roundBad_q (by omega) r1

end Pi2.Sound

end
