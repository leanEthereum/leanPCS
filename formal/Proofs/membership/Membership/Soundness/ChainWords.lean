module

public import Membership.Soundness.ChainBad
public import PcsUse.ShakeChain

/-!
# The transcript off its bad answers

On a transcript with no bad answer (`allBad`) and no capacity collision (`PcsUse.CapBad`):

* a message answered at the end has a step at which it is first answered (`PcsUse.Chain.born_of_answer`), a chain
  message is born after the message whose state it starts with (`PcsUse.ShakeChain.born_before`), and that message
  is the one its state finds (`PcsUse.ShakeChain.prevOf_eq`), as `allBad` holds `stateBad`;
* the words under a root a chain message names, from the step that message is born on, are the words under it at
  the end (`known_of_named`: else the root was named before its tree, `rootBad`);
* the out-of-domain point as far as known only grows (`ext_point`), is unknown at the start (`point_zero`), and
  changes at a step only by the coordinate whose message is born there (`point_step`);
* so, off the late fits too (`lateBad`), the words the extractor reads under a named commitment from any prefix of the
  transcript are the sole survivor there, in one of the two readings (`mem_survOf`): its candidate fits the
  commitment's answer at the message's birth (else a coordinate made it fit late, `lateBad`), and no other candidate
  does (else a coordinate made two candidates agree, `collBad`, in a reading of the word at that step: the word read at
  the birth, unless the root was found after that coordinate was asked, `oodRootBad`).
-/

@[expose] public section

namespace Membership.Soundness

open PcsUse.Chain (Born born_mem not_bad_of_born freshBad_mono)
open PcsUse.ShakeChain (stateBad)

open Spec Spec.Membership Spec.Field LeanPcs.Protocol
open PcsUse (Evals BadSet FreshBad answersOf)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## Off the bad answers -/

section Bad

variable {bad₁ : Statement → WWords → E → Prop} {bad₂ : Statement → WWords → E → TWords → E → Prop}
  {bad₃t bad₃r : Statement → WWords → E → TWords → E → List E → E → Prop} {T : LeanPcs.PermutationTranscript}
  (hf : ¬ FreshBad (allBad bad₁ bad₂ bad₃t bad₃r) T)
include hf

theorem not_freshBad {X : BadSet} (hX : ∀ L m d, X L m d → allBad bad₁ bad₂ bad₃t bad₃r L m d) :
    ¬ FreshBad X T := fun h ↦ hf (freshBad_mono hX h)

theorem not_stable : ¬ FreshBad PcsUse.stableBad T :=
  not_freshBad hf fun _ _ _ h ↦ Or.inr (Or.inl h)

omit hf in
/-- `allBad` holds `stateBad`. -/
theorem allBad_of_state : ∀ H m d, stateBad H m d → allBad bad₁ bad₂ bad₃t bad₃r H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inl h)))

omit hf in
/-- `allBad` holds `oodBad`. -/
theorem allBad_of_ood : ∀ H m d, oodBad H m d → allBad bad₁ bad₂ bad₃t bad₃r H m d :=
  fun _ _ _ h ↦ Or.inr (Or.inr (Or.inr (Or.inr h)))


/-- **A root a chain message names has its answers from that message's birth on**: a message the end answers with
the root is answered with it at every later prefix. -/
theorem known_of_named {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.shakeTag]) d k)
    {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length) :
    ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take j) z = some r := by
  intro z hz
  rcases hzj : PcsUse.shakeAt (T.take j) z with _ | r'
  · exfalso
    obtain ⟨b, hjb, hbT, hb0, hb1⟩ := PcsUse.exists_birth hjT hzj (by
      show answersOf T (z ++ [LeanPcs.shakeTag]) ≠ none
      rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hz]
      simp)
    obtain ⟨r'', hr''⟩ := Option.ne_none_iff_exists'.mp hb1
    have hrr : r'' = r := Option.some.inj ((PcsUse.answersOf_take_end hf hr'').symm.trans hz)
    subst hrr
    have hbz : Born T (z ++ [LeanPcs.shakeTag]) r'' b := ⟨hbT, hb0, hr''⟩
    rcases Nat.lt_or_eq_of_le (hkj.trans hjb) with hkb | hkb
    · exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl (Or.inl ⟨_, born_mem hf hb hkb, by simpa using hr⟩))))
    · subst hkb
      have e := PcsUse.eq_of_born_same hb.lt hb.before (by rw [hb.after]; simp) hb0 (by rw [hr'']; simp)
      exact not_bad_of_born hf hbz (Or.inr (Or.inr (Or.inl (Or.inr (by rw [← e]; simpa using hr)))))
  · have := (PcsUse.answersOf_take_end hf hzj).symm.trans hz
    rw [Option.some.inj this]

/-! ## The out-of-domain point along the transcript -/

/-- **An answer at a prefix is an answer at every longer one.** -/
theorem answersOf_mono {t t' : ℕ} (h : t ≤ t') {x : Bytes} {d : Digest320}
    (hx : answersOf (T.take t) x = some d) : answersOf (T.take t') x = some d :=
  PcsUse.answersOf_take_le hf hx t' h

omit hf in
/-- The answers of the empty prefix are none. -/
theorem answersOf_take_zero (x : Bytes) : answersOf (T.take 0) x = none := by
  rw [List.take_zero, answersOf, PcsUse.pcsEvaluations_nil]
  rfl

omit hf in
/-- Partial points agree where their answers agree on the coordinates' inputs. -/
theorem partialPoint_congr {A A' : Bytes → Option Spec.Keccak.Digest256} {n : ℕ} {r : Digest320}
    (h : ∀ b < n, A (LeanPcs.oodInput n r b) = A' (LeanPcs.oodInput n r b)) :
    LeanPcs.partialPoint A n r = LeanPcs.partialPoint A' n r := by
  unfold LeanPcs.partialPoint
  exact List.map_congr_left fun b hb ↦ by rw [h b (List.mem_range.mp hb)]

omit hf in
/-- A partial point's coordinate `b`. -/
theorem getElem?_partialPoint (A : Bytes → Option Spec.Keccak.Digest256) (n : ℕ) (r : Digest320) (b : ℕ) :
    (LeanPcs.partialPoint A n r)[b]? =
      (List.range n)[b]?.map fun b ↦ (A (LeanPcs.oodInput n r b)).map LeanPcs.oodCoordinate := by
  simp [LeanPcs.partialPoint, List.getElem?_map]

omit hf in
/-- **A fit on less known is a fit on more known.** -/
theorem fitsOn_mono {μ : ℕ} {q : LeanPcs.Protocol.Column μ} {p p' : List (Option E)} {v : E}
    (hl : p.length = p'.length) (h : ∀ (b : ℕ) (c : E), p[b]? = some (some c) → p'[b]? = some (some c))
    (hq : LeanPcs.FitsOn q p v) : LeanPcs.FitsOn q p' v :=
  fun z hz ↦ hq z ⟨hz.1.trans hl.symm, fun b c hb ↦ hz.2 b c (h b c hb)⟩

/-- **The point as far as known only grows.** -/
theorem ext_point {t t' : ℕ} (h : t ≤ t') (n : ℕ) (r : Digest320) :
    ∀ (b : ℕ) (c : E), (LeanPcs.pointOf (answersOf (T.take t)) n r)[b]? = some (some c) →
      (LeanPcs.pointOf (answersOf (T.take t')) n r)[b]? = some (some c) := by
  intro b c hb
  rw [LeanPcs.pointOf, getElem?_partialPoint] at hb ⊢
  rcases hbn : (List.range n)[b]? with _ | b'
  · rw [hbn] at hb
    cases hb
  · rw [hbn] at hb
    simp only [Option.map_some, Option.some.injEq, Option.map_eq_some_iff, LeanPcs.keccakOf] at hb ⊢
    obtain ⟨d, ⟨d', hd', rfl⟩, hc⟩ := hb
    exact ⟨_, ⟨d', answersOf_mono hf h hd', rfl⟩, hc⟩

omit hf in
/-- **The point is unknown at the start.** -/
theorem point_zero (n : ℕ) (r : Digest320) :
    LeanPcs.pointOf (answersOf (T.take 0)) n r = List.replicate n none := by
  have e : LeanPcs.keccakOf (answersOf (T.take 0)) = fun _ ↦ none := by
    funext x
    show (answersOf (T.take 0) (x ++ [LeanPcs.keccakTag])).map LeanPcs.truncate256 = none
    rw [answersOf_take_zero]
    rfl
  rw [LeanPcs.pointOf, e, LeanPcs.partialPoint_none]

/-- **A step changes the point only by the coordinate whose message is born there.** -/
theorem point_step {s : ℕ} (hs : s < T.length) {n : ℕ} (hn : n < 256) (r : Digest320) :
    LeanPcs.pointOf (answersOf (T.take (s + 1))) n r = LeanPcs.pointOf (answersOf (T.take s)) n r ∨
      ∃ b < n, ∃ d, Born T (oodMsg n r b) d s ∧
        (LeanPcs.pointOf (answersOf (T.take s)) n r)[b]? = some none ∧
        LeanPcs.pointOf (answersOf (T.take (s + 1))) n r =
          (LeanPcs.pointOf (answersOf (T.take s)) n r).set b (some (LeanPcs.coordinateOf d)) := by
  have hkeep : ∀ b, answersOf (T.take s) (oodMsg n r b) ≠ none →
      answersOf (T.take (s + 1)) (oodMsg n r b) = answersOf (T.take s) (oodMsg n r b) := fun b hb ↦ by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp hb
    rw [hd, answersOf_mono hf (Nat.le_succ s) hd]
  by_cases hnew : ∃ b < n, answersOf (T.take s) (oodMsg n r b) = none ∧
      answersOf (T.take (s + 1)) (oodMsg n r b) ≠ none
  · obtain ⟨b, hb, h0, h1⟩ := hnew
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h1
    have hborn : Born T (oodMsg n r b) d s := ⟨hs, h0, hd⟩
    refine Or.inr ⟨b, hb, d, hborn, ?_, ?_⟩
    · rw [LeanPcs.pointOf]
      refine LeanPcs.partialPoint_getElem?_fresh hb ?_
      change (answersOf (T.take s) (oodMsg n r b)).map LeanPcs.truncate256 = none
      rw [h0]
      rfl
    · change LeanPcs.partialPoint _ n r =
        (LeanPcs.partialPoint _ n r).set b (some (LeanPcs.oodCoordinate (LeanPcs.truncate256 d)))
      rw [← LeanPcs.partialPoint_update hn hb]
      refine partialPoint_congr fun b' hb' ↦ ?_
      by_cases hbb : LeanPcs.oodInput n r b' = LeanPcs.oodInput n r b
      · rw [hbb, ite_eq_left_of_eq_true _ _ (eq_self _)]
        change (answersOf (T.take (s + 1)) (oodMsg n r b)).map LeanPcs.truncate256 = _
        rw [hd]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hbb)]
        change (answersOf (T.take (s + 1)) (oodMsg n r b')).map LeanPcs.truncate256 =
          (answersOf (T.take s) (oodMsg n r b')).map LeanPcs.truncate256
        congr 1
        by_cases h0' : answersOf (T.take s) (oodMsg n r b') = none
        · rw [h0']
          by_contra h1'
          exact hbb (List.append_cancel_right (PcsUse.eq_of_born_same hs h0' h1' h0 h1))
        · exact hkeep b' h0'
  · refine Or.inl ?_
    rw [LeanPcs.pointOf, LeanPcs.pointOf]
    refine partialPoint_congr fun b hb ↦ ?_
    change (answersOf (T.take (s + 1)) (oodMsg n r b)).map LeanPcs.truncate256 =
      (answersOf (T.take s) (oodMsg n r b)).map LeanPcs.truncate256
    congr 1
    by_cases h0 : answersOf (T.take s) (oodMsg n r b) = none
    · rw [h0]
      by_contra h1
      exact hnew ⟨b, hb, h0, h1⟩
    · exact hkeep b h0

/-- **A transition of the point**: a property of the point false at `t₀` and true at `t₁ ≥ t₀` turns true at a step
`s` that brings a coordinate its first answer. -/
theorem point_transition {n : ℕ} (hn : n < 256) (r : Digest320) {P : List (Option E) → Prop} {t₀ t₁ : ℕ}
    (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T.length) (h₀ : ¬ P (LeanPcs.pointOf (answersOf (T.take t₀)) n r))
    (h₁ : P (LeanPcs.pointOf (answersOf (T.take t₁)) n r)) :
    ∃ s, t₀ ≤ s ∧ s < t₁ ∧ ∃ b < n, ∃ d, Born T (oodMsg n r b) d s ∧
      (LeanPcs.pointOf (answersOf (T.take s)) n r)[b]? = some none ∧
      ¬ P (LeanPcs.pointOf (answersOf (T.take s)) n r) ∧
      P ((LeanPcs.pointOf (answersOf (T.take s)) n r).set b (some (LeanPcs.coordinateOf d))) := by
  obtain ⟨s, hs0, hs1, hns, hs⟩ := LeanPcs.exists_transition
    (P := fun t ↦ P (LeanPcs.pointOf (answersOf (T.take t)) n r)) h₀ t₁ ht h₁
  rcases point_step hf (lt_of_lt_of_le hs1 ht₁) hn r with he | ⟨b, hb, d, hborn, hfresh, he⟩
  · rw [he] at hs
    exact absurd hs hns
  · rw [he] at hs
    exact ⟨s, hs0, hs1, b, hb, d, hborn, hfresh, hns, hs⟩

omit hf in
/-- **An out-of-domain message is not a chain message.** -/
theorem oodMsg_ne (n : ℕ) (r : Digest320) (b : ℕ) (x : Bytes) : oodMsg n r b ≠ x ++ [LeanPcs.shakeTag] := by
  intro h
  have := congrArg List.getLast? h
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
  exact absurd (Option.some.inj this) (by decide)

omit hf in
/-- **The extractor's words are its sole survivor's.** -/
theorem extract_sole {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} {log : Security.Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    ∃ q, LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh)
      (LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log)) sh cm.root)
      (LeanPcs.pointOf (LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log)) sh.n cm.root) cm.oodValue = {q} ∧
      q.values = W := by
  unfold LeanPcs.pcsExtractor LeanPcs.extractOn LeanPcs.extractAt at hW
  split at hW
  · rename_i hex
    exact ⟨hex.choose, hex.choose_spec, Option.some.inj hW⟩
  · cases hW

/-- **The words the extractor reads under a named commitment** are the sole survivor's there, from the naming
message's birth on. -/
theorem mem_survOf (hl : ¬ FreshBad lateBad T) {x : Bytes} {d : Digest320} {k : ℕ}
    (hb : Born T (x ++ [LeanPcs.shakeTag]) d k) (hx : x.length = 136) {sh : Spec.LeanPcs.Shape}
    (hsh : sh ∈ memShapes) {r : Digest320} (hr : rootAt x = some r) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length)
    {log : Security.Rpm.Log} {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length)
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh ⟨r, scalarAt x 2⟩ log = some W) :
    W ∈ survOf sh (LeanPcs.pcsEvaluations (T.take j)) r (scalarAt x 2) := by
  have hs := not_stable hf
  have hn : sh.n < 256 := n_lt_of_valid (memShapes_facts hsh).1
  set v := scalarAt x 2 with hv
  set P : ℕ → List (Option E) := fun t ↦ LeanPcs.pointOf (answersOf (T.take t)) sh.n r with hP
  have hw : LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  obtain ⟨q, hq, rfl⟩ := extract_sole hW
  rw [hw] at hq
  have hqm : q ∈ LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh)
      (LeanPcs.wordUnder (answersOf (T.take tc)) sh r) (P tc) v := by
    rw [hq]
    rfl
  -- the message's birth is before every out-of-domain message's it is compared with
  have hbefore : ∀ {s b} {d' : Digest320}, Born T (oodMsg sh.n r b) d' s → k ≤ s → k < s := fun {s b d'} hb' hks ↦ by
    rcases Nat.lt_or_eq_of_le hks with h | rfl
    · exact h
    · exact absurd (PcsUse.eq_of_born_same hb'.lt hb'.before (by rw [hb'.after]; simp) hb.before
        (by rw [hb.after]; simp)) (oodMsg_ne _ _ _ _)
  -- the reading `Wd`: the word the extractor read, a reading at every later step and at every earlier coordinate's
  obtain ⟨Wd, hWtc, hlate, hearly, htarget⟩ : ∃ Wd : Spec.Prover.Word,
      LeanPcs.wordUnder (answersOf (T.take tc)) sh r = Wd ∧
      (∀ s, j ≤ s → s ≤ T.length → Wd ∈ readings sh (LeanPcs.pcsEvaluations (T.take s)) r) ∧
      (∀ s b d', s < j → b < sh.n → Born T (oodMsg sh.n r b) d' s →
        Wd ∈ readings sh (LeanPcs.pcsEvaluations (T.take s)) r) ∧
      (∀ w, w ∈ soleOf sh Wd (P j) v → w ∈ survOf sh (LeanPcs.pcsEvaluations (T.take j)) r v) := by
    by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some r
    · obtain ⟨z, hz⟩ := hknown
      have hend := known_of_named hf hb hr hkj hjT
      have hzT : PcsUse.shakeAt T z = some r := PcsUse.answersOf_take_end hf hz
      have hwT : ∀ s, s ≤ T.length → (∃ z', PcsUse.shakeAt (T.take s) z' = some r) →
          LeanPcs.wordUnder (answersOf (T.take s)) sh r = LeanPcs.wordUnder (answersOf T) sh r :=
        fun s hsT ⟨z', hz'⟩ ↦ PcsUse.wordUnder_take_eq hs hsT sh hz'
      refine ⟨LeanPcs.wordUnder (answersOf T) sh r, hwT tc htc ⟨z, hz⟩, fun s hjs hsT ↦ ?_,
        fun s b d' hsj hbn hb' ↦ ?_, fun w hw' ↦ ?_⟩
      · refine List.mem_cons.mpr (Or.inl ?_)
        exact (hwT s hsT ⟨z, answersOf_mono hf hjs (hend z hzT)⟩).symm
      · refine List.mem_cons.mpr (Or.inl ?_)
        by_cases hks : ∃ z', PcsUse.shakeAt (T.take s) z' = some r
        · exact (hwT s (by omega) hks).symm
        · exfalso
          -- the root is found between the coordinate's birth and `j`
          have hzK := hend z hzT
          have hzs : answersOf (T.take s) (z ++ [LeanPcs.shakeTag]) = none := by
            rcases hzs : answersOf (T.take s) (z ++ [LeanPcs.shakeTag]) with _ | r'
            · rfl
            · have := (answersOf_mono hf hsj.le hzs).symm.trans hzK
              exact absurd ⟨z, hzs.trans (by rw [Option.some.inj this])⟩ hks
          obtain ⟨s', hss', hs'T, hs'0, hs'1⟩ := PcsUse.exists_birth (by omega : s ≤ T.length) hzs
            (by rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hzT]; simp)
          obtain ⟨dz, hdz⟩ := Option.ne_none_iff_exists'.mp hs'1
          have hd : dz = r := Option.some.inj ((PcsUse.answersOf_take_end hf hdz).symm.trans hzT)
          have hss : s < s' := by
            rcases Nat.lt_or_eq_of_le hss' with h | rfl
            · exact h
            · exact absurd (PcsUse.eq_of_born_same hb'.lt hb'.before (by rw [hb'.after]; simp) hs'0
                (by rw [hdz]; simp)) (oodMsg_ne _ _ _ _)
          refine hf ⟨s', hs'T, _, dz, hdz, Or.inl ⟨hs'0, allBad_of_ood _ _ _ (Or.inr ⟨_,
            List.mem_map_of_mem (f := Prod.fst) (born_mem hf hb' hss), sh.n, b, hn, by omega, ?_⟩)⟩⟩
          rw [hd]
      · refine Set.mem_union_left _ ?_
        have hK : LeanPcs.wordUnder (LeanPcs.Protocol.Rpm.lookupEval (LeanPcs.pcsEvaluations (T.take j))) sh r =
            LeanPcs.wordUnder (answersOf T) sh r := hwT j hjT ⟨z, hend z hzT⟩
        unfold soleOf at hw' ⊢
        rw [hK]
        exact hw'
    · have hnone : LeanPcs.wordUnder (answersOf (T.take tc)) sh r = LeanPcs.wordUnder (fun _ ↦ none) sh r :=
        PcsUse.wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩
      refine ⟨_, hnone, fun s _ _ ↦ List.mem_cons_of_mem _ List.mem_cons_self,
        fun s _ _ _ _ _ ↦ List.mem_cons_of_mem _ List.mem_cons_self, fun w hw' ↦ Set.mem_union_right _ ?_⟩
      exact hw'
  rw [hWtc] at hqm
  obtain ⟨hqc, hqf⟩ := hqm
  -- the candidate fits at `j`
  have hfit : LeanPcs.FitsOn q (P j) v := by
    rcases Nat.le_total tc j with h | h
    · exact fitsOn_mono (by simp [hP, LeanPcs.pointOf]) (ext_point hf h _ _) hqf
    · by_contra hnf
      obtain ⟨s, hjs, hstc, b, hb', d', hborn, -, hns, hs1⟩ :=
        point_transition hf (P := fun p ↦ LeanPcs.FitsOn q p v) hn r h htc hnf hqf
      refine hl ⟨s, hborn.lt, _, d', hborn.after, Or.inl ⟨hborn.before, ?_⟩⟩
      refine ⟨hborn.before, _, List.mem_map_of_mem (f := Prod.fst) (born_mem hf hb (hbefore hborn (hkj.trans hjs))),
        sh, r, v, ⟨by simp, by simpa using hx, hsh, by simpa using hr, by simp [hv]⟩, b, hb', rfl, Wd,
        hlate s hjs (by omega), q, hqc, hns, hs1⟩
  -- and is the only one there
  have huniq : LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh) Wd (P j) v = {q} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hqc, hfit⟩, fun q' ⟨hq'c, hq'f⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨s, -, hsj, b, hb', d', hborn, -, hns, hs1⟩ :=
      point_transition hf (P := fun p ↦ LeanPcs.AgreeOn q' q p) hn r (Nat.zero_le j) hjT
        (by rw [point_zero]; exact LeanPcs.not_agreeOn_replicate hne) (hq'f.agreeOn hfit)
    exact hf ⟨s, hborn.lt, _, d', hborn.after, Or.inl ⟨hborn.before, allBad_of_ood _ _ _ (Or.inl ⟨hborn.before,
      sh, hsh, r, b, hb', rfl, Wd, hearly s b d' hsj hb' hborn, q', hq'c, q, hqc, hns, hs1⟩)⟩⟩
  exact htarget _ ⟨q, huniq, rfl⟩

end Bad

end Membership.Soundness

end
