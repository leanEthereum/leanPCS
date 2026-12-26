-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Lifted from membership's
-- `Membership/Soundness/{ChainBad,ChainWords,OodCount}.lean` and π1's `Pi1/Sound/Chain/{Ood,OodCount,Words}.lean`,
-- now its instances.
module

public import PcsUse.TranscriptChain
public import LeanPcs.Params.Deployed
public import LeanPcs.Sound.PcsExtractor

/-!
# The out-of-domain answer along a Fiat–Shamir chain

A chain message names a commitment: a root and its out-of-domain answer `v` at the point whose coordinate `b` is the
Keccak-256 digest of `oodInput n r b` (`oodMsg`). The words leanPCS's extractor reads under the commitment are the
sole candidate of the word under the root that fits `v` on the point as far as the log knows it; a chain's choices
(`survOf`) are that survivor, in each of two readings of the word (`readings`: by the answers known, by none). Generic
in the answers the evaluations carry (`Kit`: membership's digests, `digestKit`; π1's rate blocks), the two are the same
off three events:

* `collBad`: a coordinate's first answer makes two candidates of a reading of the word under a root, at one of the
  chain's shapes, agree on the point as far as known, which they did not (`C(L, 2)` coordinates a reading);
* `oodRootBad`: a root is found after one of its coordinates was asked;
* `lateBad`: a coordinate's first answer makes a candidate fit the answer of a commitment a chain message already
  names (`nm`, at the indices `idx`), which it did not (`L` coordinates a reading and a commitment named).

**`mem_survOf`**: off them, the words the extractor reads under a named commitment are the chain's choices from the
naming message's birth on. **Counts** (`ncard_oodBad_le`, `ncard_lateBad_le`): `2^128` digests a coordinate and at
most `F` answers a digest; `lateBad`'s count is paid by a potential (`latePot`, `lateCap_add_latePot_le`), each new
message raising it by at most `|idx| · Lw · nmax`.
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest instFintypeVector

namespace PcsUse.Ood

open Spec Spec.Field LeanPcs.Protocol
open LeanPcs.Protocol.Rpm (lookupEval)
open PcsUse (BadSet FreshBad answersOf)
open PcsUse.Chain (Born)
open LeanPcs (PermutationTranscript)
open Spec.LeanPcs (Digest320)

/-! ## Counting -/

section Count

variable {α : Type} [Finite α]

/-- A weaker predicate holds of at least as many elements. -/
theorem ncard_mono {p q : α → Prop} (h : ∀ a, p a → q a) : {a | p a}.ncard ≤ {a | q a}.ncard :=
  Set.ncard_le_ncard h (Set.toFinite _)

omit [Finite α] in
/-- The count of `p ∨ q` is at most the counts of `p` and `q` summed. -/
theorem ncard_or_le (p q : α → Prop) : {a | p a ∨ q a}.ncard ≤ {a | p a}.ncard + {a | q a}.ncard := by
  rw [Set.ofPred_or]
  exact Set.ncard_union_le _ _

/-- **A union over a list**, each part of its own count. -/
theorem ncard_exists_mem_le_sum {ι : Type} (B : ι → α → Prop) (c : ι → ℕ) (hB : ∀ i, {a | B i a}.ncard ≤ c i) :
    ∀ l : List ι, {a | ∃ i ∈ l, B i a}.ncard ≤ (l.map c).sum
  | [] => by simp
  | x :: l => by
    have hsub : ∀ a, (∃ i ∈ x :: l, B i a) → B x a ∨ ∃ i ∈ l, B i a := fun a ⟨i, hi, hb⟩ ↦ by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inl hb
      · exact Or.inr ⟨i, hi, hb⟩
    rw [List.map_cons, List.sum_cons]
    exact (ncard_mono hsub).trans ((ncard_or_le _ _).trans (add_le_add (hB x) (ncard_exists_mem_le_sum B c hB l)))

/-- **A union over a list.** -/
theorem ncard_exists_mem_le {ι : Type} (B : ι → α → Prop) {b : ℕ} (hB : ∀ i, {a | B i a}.ncard ≤ b)
    (l : List ι) : {a | ∃ i ∈ l, B i a}.ncard ≤ l.length * b := by
  have h := ncard_exists_mem_le_sum B (fun _ ↦ b) hB l
  rwa [List.map_const', List.sum_replicate, smul_eq_mul] at h

end Count

/-- A set's count is its filter's. -/
theorem ncard_eq_card {α : Type} [Fintype α] (p : α → Prop) [DecidablePred p] :
    {a | p a}.ncard = (Finset.univ.filter p).card := by
  rw [← Finset.coe_filter_univ, Set.ncard_coe_finset]

/-- **One more element fails a narrower predicate**: if `q` implies `p` on `l`, and `x₀ ∈ l` has `p` and not `q`,
`q` holds of at least one fewer element. -/
theorem countP_add_one_le {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, q x → p x) → ∀ {x₀}, x₀ ∈ l → p x₀ → ¬ q x₀ → l.countP q + 1 ≤ l.countP p
  | [], _, _, hx, _, _ => by cases hx
  | y :: l, h, x₀, hx, hp, hq => by
    have h' : ∀ x ∈ l, q x → p x := fun x hx' ↦ h x (List.mem_cons_of_mem _ hx')
    rw [List.countP_cons, List.countP_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · have := List.countP_mono_left h'
      have hq' : q x₀ = false := by simpa using hq
      simp [hp, hq']
      omega
    · have := countP_add_one_le h' hx hp hq
      cases hqy : q y
      · cases p y <;> simp <;> omega
      · have hpy : p y = true := h y List.mem_cons_self hqy
        simp [hpy]
        omega

/-! ## The out-of-domain point -/

/-- **Coordinate `b`'s message** of the out-of-domain point of a root at `n` variables. -/
abbrev oodMsg (n : ℕ) (r : Digest320) (b : ℕ) : Bytes := LeanPcs.oodInput n r b ++ [LeanPcs.keccakTag]

/-- **A coordinate's message names its root and index.** -/
theorem oodMsg_inj {n n' : ℕ} {r r' : Digest320} {b b' : ℕ} (hn : n < 256) (hn' : n' < 256) (hb : b < 256)
    (hb' : b' < 256) (h : oodMsg n r b = oodMsg n' r' b') : n = n' ∧ r = r' ∧ b = b' :=
  LeanPcs.oodInput_inj hn hn' hb hb' (List.append_cancel_right h)

/-- **An out-of-domain message is no other hash's message** (a chain message, a tree's node). -/
theorem oodMsg_ne (n : ℕ) (r : Digest320) (b : ℕ) (x : Bytes) {t : UInt8} (ht : t ≠ LeanPcs.keccakTag) :
    oodMsg n r b ≠ x ++ [t] := by
  intro h
  have := congrArg List.getLast? h
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
  exact ht (Option.some.inj this).symm

/-- `p'` knows every coordinate `p` knows, with its value. -/
def Ext (p p' : List (Option E)) : Prop :=
  p.length = p'.length ∧ ∀ (b : ℕ) (c : E), p[b]? = some (some c) → p'[b]? = some (some c)

/-- **A fit on less known is a fit on more known.** -/
theorem fitsOn_mono {μ : ℕ} {q : Column μ} {p p' : List (Option E)} {v : E} (h : Ext p p')
    (hq : LeanPcs.FitsOn q p v) : LeanPcs.FitsOn q p' v :=
  fun z hz ↦ hq z ⟨hz.1.trans h.1.symm, fun b c hb ↦ hz.2 b c (h.2 b c hb)⟩

/-- Partial points agree where their answers agree on the coordinates' inputs. -/
theorem partialPoint_congr {A A' : Bytes → Option Spec.Keccak.Digest256} {n : ℕ} {r : Digest320}
    (h : ∀ b < n, A (LeanPcs.oodInput n r b) = A' (LeanPcs.oodInput n r b)) :
    LeanPcs.partialPoint A n r = LeanPcs.partialPoint A' n r := by
  unfold LeanPcs.partialPoint
  exact List.map_congr_left fun b hb ↦ by rw [h b (List.mem_range.mp hb)]

/-- A partial point's coordinate `b`. -/
theorem getElem?_partialPoint (A : Bytes → Option Spec.Keccak.Digest256) (n : ℕ) (r : Digest320) (b : ℕ) :
    (LeanPcs.partialPoint A n r)[b]? =
      (List.range n)[b]?.map fun b ↦ (A (LeanPcs.oodInput n r b)).map LeanPcs.oodCoordinate := by
  simp [LeanPcs.partialPoint, List.getElem?_map]

section Transcript

variable {T : PermutationTranscript} {Bad : BadSet} (hT : ¬ FreshBad Bad T)
include hT

/-- **The point as far as known only grows.** -/
theorem ext_point {t t' : ℕ} (h : t ≤ t') (n : ℕ) (r : Digest320) :
    Ext (LeanPcs.pointOf (answersOf (T.take t)) n r) (LeanPcs.pointOf (answersOf (T.take t')) n r) := by
  refine ⟨by simp [LeanPcs.pointOf], fun b c hb ↦ ?_⟩
  rw [LeanPcs.pointOf, getElem?_partialPoint] at hb ⊢
  rcases hbn : (List.range n)[b]? with _ | b'
  · rw [hbn] at hb
    cases hb
  · rw [hbn] at hb
    simp only [Option.map_some, Option.some.injEq, Option.map_eq_some_iff, LeanPcs.keccakOf] at hb ⊢
    obtain ⟨d, ⟨d', hd', rfl⟩, hc⟩ := hb
    exact ⟨_, ⟨d', PcsUse.answersOf_take_le hT hd' t' h, rfl⟩, hc⟩

omit hT in
/-- **The point is unknown at the start.** -/
theorem point_zero (n : ℕ) (r : Digest320) :
    LeanPcs.pointOf (answersOf (T.take 0)) n r = List.replicate n none := by
  have e : LeanPcs.keccakOf (answersOf (T.take 0)) = fun _ ↦ none := by
    funext x
    show (answersOf (T.take 0) (x ++ [LeanPcs.keccakTag])).map LeanPcs.truncate256 = none
    rw [List.take_zero, answersOf, PcsUse.pcsEvaluations_nil]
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
    rw [hd, PcsUse.answersOf_take_le hT hd _ (Nat.le_succ s)]
  by_cases hnew : ∃ b < n, answersOf (T.take s) (oodMsg n r b) = none ∧
      answersOf (T.take (s + 1)) (oodMsg n r b) ≠ none
  · obtain ⟨b, hb, h0, h1⟩ := hnew
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h1
    refine Or.inr ⟨b, hb, d, ⟨hs, h0, hd⟩, ?_, ?_⟩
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
      ¬ P (LeanPcs.pointOf (answersOf (T.take s)) n r) ∧
      P ((LeanPcs.pointOf (answersOf (T.take s)) n r).set b (some (LeanPcs.coordinateOf d))) := by
  obtain ⟨s, hs0, hs1, hns, hs⟩ := LeanPcs.exists_transition
    (P := fun t ↦ P (LeanPcs.pointOf (answersOf (T.take t)) n r)) h₀ t₁ ht h₁
  rcases point_step hT (lt_of_lt_of_le hs1 ht₁) hn r with he | ⟨b, hb, d, hborn, -, he⟩
  · rw [he] at hs
    exact absurd hs hns
  · rw [he] at hs
    exact ⟨s, hs0, hs1, b, hb, d, hborn, hns, hs⟩

/-- **A root named at step `k` has its answers from `k` on**, when no message born at `k` or later is answered with
it. -/
theorem known_of_named {r : Digest320} {k j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length)
    (hroot : ∀ z s, k ≤ s → Born T (z ++ [LeanPcs.shakeTag]) r s → False) :
    ∀ z, PcsUse.shakeAt T z = some r → PcsUse.shakeAt (T.take j) z = some r := by
  intro z hz
  rcases hzj : PcsUse.shakeAt (T.take j) z with _ | r'
  · exfalso
    obtain ⟨s, hjs, hsT, hs0, hs1⟩ := PcsUse.exists_birth hjT hzj (by
      show answersOf T (z ++ [LeanPcs.shakeTag]) ≠ none
      rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hz]
      simp)
    obtain ⟨r'', hr''⟩ := Option.ne_none_iff_exists'.mp hs1
    obtain rfl : r'' = r := Option.some.inj ((PcsUse.answersOf_take_end hT hr'').symm.trans hz)
    exact hroot z s (hkj.trans hjs) ⟨hsT, hs0, hr''⟩
  · exact (PcsUse.answersOf_take_end hT hzj).symm.trans hz

end Transcript

/-! ## The answers' kit -/

/-- **The answers a transcript's evaluations carry**: their digests, the transcript's evaluations, and the digests
they give (`look`). -/
structure Kit (A : Type) where
  /-- An answer's digest. -/
  dig : A → Digest320
  /-- A transcript's evaluations, the newest first. -/
  evals : PermutationTranscript → List (Bytes × A)
  /-- The digests evaluations give. -/
  look : List (Bytes × A) → Bytes → Option Digest320
  look_eq : ∀ H x, look H x = (lookupEval H x).map dig
  answersOf_eq : ∀ T, answersOf T = look (evals T)

/-- **The digests' kit**: the transcript's evaluations (`LeanPcs.pcsEvaluations`) as they are. -/
def digestKit : Kit Digest320 where
  dig := id
  evals := LeanPcs.pcsEvaluations
  look := lookupEval
  look_eq _ _ := by simp
  answersOf_eq _ := rfl

/-- A digest is one answer of the digests' kit. -/
theorem digestKit_fiber (r : Digest320) : {a | digestKit.dig a = r}.ncard ≤ 1 := by
  simp [digestKit]

variable {A : Type} (ak : Kit A)

/-- **The out-of-domain point of a root** at `n` variables, as far as `H` answers it. -/
abbrev ptOf (H : List (Bytes × A)) (n : ℕ) (r : Digest320) : List (Option E) := LeanPcs.pointOf (ak.look H) n r

/-- A shape's candidates of a word, at level `0`'s threshold. -/
noncomputable abbrev candsW (sh : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) : Set (Column sh.n) :=
  EndToEnd.Candidates sh.n sh.logInvRate (LeanPcs.thr0 sh) W

/-- **The sole survivor's words**: the words of the one candidate of `W` that fits `v` on `p`, if there is one. -/
def soleOf (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E)) (v : E) :
    Set (Vector K (2 ^ shape.n)) :=
  {w | ∃ q, LeanPcs.survivors shape.n shape.logInvRate (LeanPcs.thr0 shape) W p v = {q} ∧ q.values = w}

/-- **The words the extractor may read under a commitment**, as far as `H` answers: the sole survivor's of the word
under the root, and of the word under no answer, on the out-of-domain point as far as `H` knows it. -/
noncomputable def survOf (shape : Spec.LeanPcs.Shape) (H : List (Bytes × A)) (cm : Spec.LeanPcs.Commitment) :
    Set (Vector K (2 ^ shape.n)) :=
  soleOf shape (LeanPcs.wordUnder (ak.look H) shape cm.root) (ptOf ak H shape.n cm.root) cm.oodValue ∪
    soleOf shape (LeanPcs.wordUnder (fun _ ↦ none) shape cm.root) (ptOf ak H shape.n cm.root) cm.oodValue

/-- A sole survivor's words are at most one. -/
theorem soleOf_subsingleton (shape : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) (p : List (Option E)) (v : E) :
    (soleOf shape W p v).Subsingleton := by
  rintro w ⟨q, hq, rfl⟩ w' ⟨q', hq', rfl⟩
  rw [hq] at hq'
  rw [Set.singleton_eq_singleton_iff.mp hq']

/-- **At most two words under a commitment.** -/
theorem survOf_facts (shape : Spec.LeanPcs.Shape) (H : List (Bytes × A)) (cm : Spec.LeanPcs.Commitment) :
    (survOf ak shape H cm).Finite ∧ (survOf ak shape H cm).ncard ≤ 2 := by
  have h : ∀ W, (soleOf shape W (ptOf ak H shape.n cm.root) cm.oodValue).Finite ∧
      (soleOf shape W (ptOf ak H shape.n cm.root) cm.oodValue).ncard ≤ 1 := fun W ↦
    ⟨(soleOf_subsingleton _ _ _ _).finite, Set.ncard_le_one_iff_subsingleton.mpr (soleOf_subsingleton _ _ _ _)⟩
  obtain ⟨hf1, hn1⟩ := h (LeanPcs.wordUnder (ak.look H) shape cm.root)
  obtain ⟨hf2, hn2⟩ := h (LeanPcs.wordUnder (fun _ ↦ none) shape cm.root)
  exact ⟨hf1.union hf2, (Set.ncard_union_le _ _).trans (by omega)⟩

/-- **The two readings of the word under a root** at `H`: by its answers, and by none. -/
noncomputable def readings (sh : Spec.LeanPcs.Shape) (H : List (Bytes × A)) (r : Digest320) :
    List Spec.Prover.Word :=
  [LeanPcs.wordUnder (ak.look H) sh r, LeanPcs.wordUnder (fun _ ↦ none) sh r]

/-! ## The events -/

/-- **Two candidates made to agree**: a coordinate of a root at one of the chain's shapes gets its first answer, and
it makes two candidates of a reading of the word under the root agree on the point as far as known. -/
def collBad (shapes : List Spec.LeanPcs.Shape) : List (Bytes × A) → Bytes → A → Prop := fun H m a ↦
  ak.look H m = none ∧ ∃ sh ∈ shapes, ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
    ∃ W ∈ readings ak sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W, ¬ LeanPcs.AgreeOn q q' (ptOf ak H sh.n r) ∧
      LeanPcs.AgreeOn q q' ((ptOf ak H sh.n r).set b (some (LeanPcs.coordinateOf (ak.dig a))))

/-- **A root found after one of its coordinates was asked.** -/
def oodRootBad : List (Bytes × A) → Bytes → A → Prop := fun H _ a ↦
  ∃ x ∈ H.map Prod.fst, ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n (ak.dig a) b

/-- **The out-of-domain events of a uniform count.** -/
def oodBad (shapes : List Spec.LeanPcs.Shape) : List (Bytes × A) → Bytes → A → Prop := fun H m a ↦
  collBad ak shapes H m a ∨ oodRootBad ak H m a

variable {ι : Type} (nm : Bytes → ι → Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment)) (idx : List ι)

/-- **A candidate made to fit late**: a coordinate of a commitment an earlier chain message names (`nm`, at an index of
`idx`) gets its first answer, and it makes a candidate of a reading of the word under the root fit the commitment's
answer. -/
def lateBad : List (Bytes × A) → Bytes → A → Prop := fun H m a ↦
  ak.look H m = none ∧ ∃ x ∈ H.map Prod.fst, ∃ i ∈ idx, ∃ sh cm, nm x i = some (sh, cm) ∧
    ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧ ∃ W ∈ readings ak sh H cm.root, ∃ q ∈ candsW sh W,
      ¬ LeanPcs.FitsOn q (ptOf ak H sh.n cm.root) cm.oodValue ∧
        LeanPcs.FitsOn q ((ptOf ak H sh.n cm.root).set b (some (LeanPcs.coordinateOf (ak.dig a)))) cm.oodValue

/-! ## Counting the events -/

/-- A coordinate with no answer is unknown in the point. -/
theorem ptOf_fresh {H : List (Bytes × A)} {n : ℕ} {r : Digest320} {b : ℕ} (hb : b < n)
    (hm : ak.look H (oodMsg n r b) = none) : (ptOf ak H n r)[b]? = some none :=
  LeanPcs.partialPoint_getElem?_fresh hb (by
    change (ak.look H (oodMsg n r b)).map LeanPcs.truncate256 = none
    rw [hm]
    rfl)

open Classical in
/-- **A count over the two readings**: twice a count over one. -/
theorem card_readings_le (sh : Spec.LeanPcs.Shape) (H : List (Bytes × A)) (r : Digest320)
    (G : Spec.Prover.Word → E → Prop) {c : ℕ} (hG : ∀ W, (Finset.univ.filter (G W)).card ≤ c) (P : E → Prop)
    (hP : ∀ e, P e → ∃ W ∈ readings ak sh H r, G W e) : (Finset.univ.filter P).card ≤ 2 * c := by
  refine (PcsUse.Chain.card_filter_mono (q := fun e ↦ G (LeanPcs.wordUnder (ak.look H) sh r) e ∨
    G (LeanPcs.wordUnder (fun _ ↦ none) sh r) e) fun e he ↦ ?_).trans
    ((PcsUse.Chain.card_filter_or _ _).trans (by rw [two_mul]; exact add_le_add (hG _) (hG _)))
  obtain ⟨W, hW, h⟩ := hP e he
  simp only [readings, List.mem_cons, List.not_mem_nil, or_false] at hW
  rcases hW with rfl | rfl
  exacts [Or.inl h, Or.inr h]

section Answers

variable [Finite A] {F : ℕ} (hF : ∀ r, {a | ak.dig a = r}.ncard ≤ F)
include hF

/-- **The answers whose digests are in a set of `c`**: at most `c · F`. -/
theorem ncard_dig_mem_le (S : Finset Digest320) : {a | ak.dig a ∈ S}.ncard ≤ S.card * F := by
  have h := ncard_exists_mem_le (fun r a ↦ ak.dig a = r) hF S.toList
  rw [Finset.length_toList] at h
  exact (ncard_mono fun a ha ↦ ⟨_, Finset.mem_toList.mpr ha, rfl⟩).trans h

open Classical in
/-- **A set of `c` coordinates is at most `c · 2^128 · F` answers.** -/
theorem ncard_coord_le (G : E → Prop) {c : ℕ} (hG : (Finset.univ.filter G).card ≤ c) :
    {a | G (LeanPcs.coordinateOf (ak.dig a))}.ncard ≤ c * (2 ^ 128 * F) := by
  refine (ncard_mono (q := fun a ↦ ak.dig a ∈ Finset.univ.filter fun d ↦ LeanPcs.coordinateOf d ∈
    Finset.univ.filter G) fun a ha ↦ by simpa using ha).trans ((ncard_dig_mem_le ak hF _).trans ?_)
  calc _ ≤ (Finset.univ.filter G).card * 2 ^ 128 * F :=
        Nat.mul_le_mul_right _ (LeanPcs.card_coordinateOf_preimage_le _)
    _ ≤ c * 2 ^ 128 * F := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hG)
    _ = _ := by ring

/-- **One shape's collisions**: two readings, `C(L, 2)` pairs of candidates, one coordinate a pair. -/
theorem ncard_collShape_le {sh : Spec.LeanPcs.Shape} (hv : sh.Valid) {L : ℕ} (hL : LeanPcs.listMax0 sh ≤ L)
    (H : List (Bytes × A)) (m : Bytes) :
    {a | ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧ ak.look H m = none ∧ ∃ W ∈ readings ak sh H r,
      ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W, ¬ LeanPcs.AgreeOn q q' (ptOf ak H sh.n r) ∧
        LeanPcs.AgreeOn q q' ((ptOf ak H sh.n r).set b (some (LeanPcs.coordinateOf (ak.dig a))))}.ncard ≤
      2 * L.choose 2 * (2 ^ 128 * F) := by
  by_cases hex : ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧ ak.look H m = none
  · obtain ⟨r0, b0, hb0, rfl, hm⟩ := hex
    have hn := hv.n_lt
    let G : Spec.Prover.Word → E → Prop := fun W c ↦ ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
      ¬ LeanPcs.AgreeOn q q' (ptOf ak H sh.n r0) ∧ LeanPcs.AgreeOn q q' ((ptOf ak H sh.n r0).set b0 (some c))
    refine (ncard_mono (q := fun a ↦ ∃ W ∈ readings ak sh H r0, G W (LeanPcs.coordinateOf (ak.dig a)))
      fun a ⟨r, b, hb, he, _, hrest⟩ ↦ by
        obtain ⟨-, rfl, rfl⟩ := oodMsg_inj hn hn (by omega) (by omega) he
        exact hrest).trans
      (ncard_coord_le ak hF (fun c ↦ ∃ W ∈ readings ak sh H r0, G W c)
        (card_readings_le ak sh H r0 G (fun W ↦ ?_) _ fun _ h ↦ h))
    obtain ⟨hf, hc⟩ := LeanPcs.candidates_facts hv W
    exact (LeanPcs.card_colliding_le hf (ptOf_fresh ak hb0 hm)).trans (Nat.choose_le_choose 2 (hc.trans hL))
  · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨r, b, hb, he, hm, _⟩ ↦ hex ⟨r, b, hb, he, hm⟩).trans ?_
    simp

/-- **`oodBad`'s answers of a message**: two readings, `C(L, 2)` pairs of candidates a shape; one root an
evaluation. -/
theorem ncard_oodBad_le (shapes : List Spec.LeanPcs.Shape) {L : ℕ}
    (hsh : ∀ sh ∈ shapes, sh.Valid ∧ LeanPcs.listMax0 sh ≤ L) (H : List (Bytes × A)) (m : Bytes) :
    {a | oodBad ak shapes H m a}.ncard ≤ shapes.length * (2 * L.choose 2 * (2 ^ 128 * F)) + H.length * F := by
  have h1 : {a | collBad ak shapes H m a}.ncard ≤ shapes.length * (2 * L.choose 2 * (2 ^ 128 * F)) := by
    refine (ncard_mono (q := fun a ↦ ∃ sh ∈ shapes, sh ∈ shapes ∧ ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
      ak.look H m = none ∧ ∃ W ∈ readings ak sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
        ¬ LeanPcs.AgreeOn q q' (ptOf ak H sh.n r) ∧
          LeanPcs.AgreeOn q q' ((ptOf ak H sh.n r).set b (some (LeanPcs.coordinateOf (ak.dig a)))))
      fun a ⟨hm, sh, hsh, r, b, hb, he, hrest⟩ ↦ ⟨sh, hsh, hsh, r, b, hb, he, hm, hrest⟩).trans
      (ncard_exists_mem_le _ (fun sh ↦ ?_) shapes)
    by_cases h : sh ∈ shapes
    · exact (ncard_mono fun a ha ↦ ha.2).trans (ncard_collShape_le ak hF (hsh sh h).1 (hsh sh h).2 H m)
    · refine (ncard_mono (q := fun _ ↦ False) fun a ha ↦ h ha.1).trans ?_
      simp
  have h2 : {a | oodRootBad ak H m a}.ncard ≤ H.length * F := by
    have hx : ∀ x : Bytes, {a | ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n (ak.dig a) b}.ncard ≤ F := fun x ↦ by
      by_cases hex : ∃ n r b, n < 256 ∧ b < 256 ∧ x = oodMsg n r b
      · obtain ⟨n0, r0, b0, hn0, hb0, rfl⟩ := hex
        exact (ncard_mono fun a ⟨n, b, hn, hb, he⟩ ↦ (oodMsg_inj hn0 hn hb0 hb he).2.1.symm).trans (hF r0)
      · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨n, b, hn, hb, he⟩ ↦ hex ⟨n, _, b, hn, hb, he⟩).trans ?_
        simp
    have := ncard_exists_mem_le _ hx (H.map Prod.fst)
    rwa [List.length_map] at this
  exact (ncard_or_le _ _).trans (add_le_add h1 h2)

end Answers

/-! ## The late fits, paid by a potential -/

open Classical in
/-- **A message's cost against a named commitment**: one if it is one of the commitment's coordinates. -/
noncomputable def pairCost (x : Bytes) (i : ι) (m : Bytes) : ℕ :=
  match nm x i with
  | none => 0
  | some (sh, cm) => if ∃ b < sh.n, m = oodMsg sh.n cm.root b then 1 else 0

/-- **A named commitment's coordinates not answered** among the messages `keys`. -/
noncomputable def unknownAt (x : Bytes) (i : ι) (keys : List Bytes) : ℕ :=
  match nm x i with
  | none => 0
  | some (sh, cm) => (List.range sh.n).countP fun b ↦ oodMsg sh.n cm.root b ∉ keys

/-- **`lateBad`'s count of a message**: `Lw` for each commitment a message of `keys` names of which the message is a
coordinate. -/
noncomputable def lateCap (Lw : ℕ) (keys : List Bytes) (m : Bytes) : ℕ :=
  (keys.map fun x ↦ (idx.map fun i ↦ Lw * pairCost nm x i m).sum).sum

/-- `Lw` for each commitment a message of `xs` names and each of its coordinates not in `keys`. -/
noncomputable def potSum (Lw : ℕ) (xs keys : List Bytes) : ℕ :=
  (xs.map fun x ↦ (idx.map fun i ↦ Lw * unknownAt nm x i keys).sum).sum

/-- **The potential**: `Lw` for each commitment a message of `keys` names and each of its coordinates not in
`keys`. -/
noncomputable def latePot (Lw : ℕ) (keys : List Bytes) : ℕ := potSum nm idx Lw keys keys

@[simp] theorem potSum_nil (Lw : ℕ) (keys : List Bytes) : potSum nm idx Lw [] keys = 0 := rfl

theorem latePot_cons (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot nm idx Lw (m :: keys) =
      (idx.map fun i ↦ Lw * unknownAt nm m i (m :: keys)).sum + potSum nm idx Lw keys (m :: keys) := by
  simp only [latePot, potSum, List.map_cons, List.sum_cons]

variable {L nmax : ℕ}
  (hnm : ∀ x i sh cm, i ∈ idx → nm x i = some (sh, cm) → sh.Valid ∧ LeanPcs.listMax0 sh ≤ L ∧ sh.n ≤ nmax)

section Answers

variable [Finite A] {F : ℕ} (hF : ∀ r, {a | ak.dig a = r}.ncard ≤ F)
include hF hnm

/-- **`lateBad` against one named commitment**: at most `2L · 2^128 · F` answers if the message is one of its
coordinates, none otherwise. -/
theorem ncard_latePair_le (H : List (Bytes × A)) (m x : Bytes) {i : ι} (hi : i ∈ idx) :
    {a | ∃ sh cm, nm x i = some (sh, cm) ∧ ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧ ak.look H m = none ∧
      ∃ W ∈ readings ak sh H cm.root, ∃ q ∈ candsW sh W, ¬ LeanPcs.FitsOn q (ptOf ak H sh.n cm.root) cm.oodValue ∧
        LeanPcs.FitsOn q ((ptOf ak H sh.n cm.root).set b (some (LeanPcs.coordinateOf (ak.dig a))))
          cm.oodValue}.ncard ≤
      2 * L * (2 ^ 128 * F) * pairCost nm x i m := by
  classical
  rcases hn : nm x i with _ | ⟨sh, cm⟩
  · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨sh, cm, h, _⟩ ↦ by cases h).trans ?_
    simp
  obtain ⟨hv, hL, -⟩ := hnm x i sh cm hi hn
  have hsome : ∀ {sh' cm'}, (some (sh, cm) : Option (Spec.LeanPcs.Shape × Spec.LeanPcs.Commitment)) =
      some (sh', cm') → sh' = sh ∧ cm' = cm := fun h ↦ by
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨rfl, rfl⟩
  unfold pairCost
  rw [hn]
  dsimp only
  by_cases hex : (∃ b < sh.n, m = oodMsg sh.n cm.root b) ∧ ak.look H m = none
  · obtain ⟨⟨b0, hb0, rfl⟩, hm⟩ := hex
    rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨b0, hb0, rfl⟩), mul_one]
    have hnl := hv.n_lt
    let G : Spec.Prover.Word → E → Prop := fun W c ↦ ∃ q ∈ candsW sh W,
      ¬ LeanPcs.FitsOn q (ptOf ak H sh.n cm.root) cm.oodValue ∧
        LeanPcs.FitsOn q ((ptOf ak H sh.n cm.root).set b0 (some c)) cm.oodValue
    refine (ncard_mono (q := fun a ↦ ∃ W ∈ readings ak sh H cm.root, G W (LeanPcs.coordinateOf (ak.dig a)))
      fun a ⟨sh', cm', h, b, hb, he, _, hrest⟩ ↦ by
        obtain ⟨rfl, rfl⟩ := hsome h
        obtain ⟨-, -, rfl⟩ := oodMsg_inj hnl hnl (by omega) (by omega) he
        exact hrest).trans ((ncard_coord_le ak hF (fun c ↦ ∃ W ∈ readings ak sh H cm.root, G W c) (c := 2 * L)
          (card_readings_le ak sh H cm.root G (fun W ↦ ?_) _ fun _ h ↦ h)).trans (le_of_eq (by ring)))
    obtain ⟨hf, hc⟩ := LeanPcs.candidates_facts hv W
    exact (LeanPcs.card_fitting_le hf (ptOf_fresh ak hb0 hm) cm.oodValue).trans (hc.trans hL)
  · refine (ncard_mono (q := fun _ ↦ False) fun a ⟨sh', cm', h, b, hb, he, hm, _⟩ ↦ ?_).trans (by simp)
    obtain ⟨rfl, rfl⟩ := hsome h
    exact hex ⟨⟨b, hb, he⟩, hm⟩

/-- **`lateBad`'s answers of a message**, at most `lateCap`. -/
theorem ncard_lateBad_le (H : List (Bytes × A)) (m : Bytes) :
    {a | lateBad ak nm idx H m a}.ncard ≤ lateCap nm idx (2 * L * (2 ^ 128 * F)) (H.map Prod.fst) m := by
  refine (ncard_mono (q := fun a ↦ ∃ x ∈ H.map Prod.fst, ∃ i ∈ idx, i ∈ idx ∧ ∃ sh cm, nm x i = some (sh, cm) ∧
      ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧ ak.look H m = none ∧ ∃ W ∈ readings ak sh H cm.root,
        ∃ q ∈ candsW sh W, ¬ LeanPcs.FitsOn q (ptOf ak H sh.n cm.root) cm.oodValue ∧
          LeanPcs.FitsOn q ((ptOf ak H sh.n cm.root).set b (some (LeanPcs.coordinateOf (ak.dig a)))) cm.oodValue)
    fun a ⟨hm, x, hx, i, hi, sh, cm, hN, b, hb, he, hrest⟩ ↦ ⟨x, hx, i, hi, hi, sh, cm, hN, b, hb, he, hm, hrest⟩).trans
    ?_
  refine ncard_exists_mem_le_sum _ _ (fun x ↦ ncard_exists_mem_le_sum _ _ (fun i ↦ ?_) _) _
  by_cases hi : i ∈ idx
  · exact (ncard_mono fun a ha ↦ ha.2).trans (ncard_latePair_le ak nm idx hnm hF H m x hi)
  · refine (ncard_mono (q := fun _ ↦ False) fun a ha ↦ hi ha.1).trans ?_
    simp

end Answers

/-- A narrower predicate holds of at most as many unanswered coordinates. -/
theorem unknownAt_cons_le (x : Bytes) (i : ι) (m : Bytes) (keys : List Bytes) :
    unknownAt nm x i (m :: keys) ≤ unknownAt nm x i keys := by
  unfold unknownAt
  rcases nm x i with _ | ⟨sh, cm⟩
  · exact le_rfl
  · exact List.countP_mono_left fun b _ h ↦ by simp_all

/-- **A fresh message pays its cost against a commitment out of that commitment's unanswered coordinates.** -/
theorem pairCost_add_le {x : Bytes} {i : ι} {m : Bytes} {keys : List Bytes} (hm : m ∉ keys) :
    pairCost nm x i m + unknownAt nm x i (m :: keys) ≤ unknownAt nm x i keys := by
  unfold pairCost unknownAt
  rcases nm x i with _ | ⟨sh, cm⟩
  · exact le_rfl
  · dsimp only
    split_ifs with hex
    · obtain ⟨b0, hb0, rfl⟩ := hex
      rw [add_comm]
      exact countP_add_one_le (fun b _ h ↦ by simp_all) (List.mem_range.mpr hb0) (by simpa using hm) (by simp)
    · rw [zero_add]
      exact List.countP_mono_left fun b _ h ↦ by simp_all

include hnm in
/-- A new message's own commitments raise the potential by at most `|idx| · Lw · nmax`. -/
theorem own_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    (idx.map fun i ↦ Lw * unknownAt nm m i keys).sum ≤ idx.length * (Lw * nmax) := by
  refine (List.sum_le_length_nsmul _ _ fun y hy ↦ ?_).trans (by rw [List.length_map, smul_eq_mul])
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy
  refine Nat.mul_le_mul_left _ ?_
  unfold unknownAt
  rcases hn : nm m i with _ | ⟨sh, cm⟩
  · exact Nat.zero_le _
  · exact (List.countP_le_length).trans ((List.length_range).le.trans (hnm m i sh cm hi hn).2.2)

include hnm in
/-- **A fresh message's `lateCap` is paid by the potential**, up to `|idx| · Lw · nmax`. -/
theorem lateCap_add_latePot_le (Lw : ℕ) {keys : List Bytes} {m : Bytes} (hm : m ∉ keys) :
    lateCap nm idx Lw keys m + latePot nm idx Lw (m :: keys) ≤ latePot nm idx Lw keys + idx.length * (Lw * nmax) := by
  rw [latePot_cons]
  have hown := own_le nm idx hnm Lw m (m :: keys)
  have hrest : lateCap nm idx Lw keys m + potSum nm idx Lw keys (m :: keys) ≤ latePot nm idx Lw keys := by
    unfold lateCap latePot potSum
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun x _ ↦ ?_
    rw [← List.sum_map_add]
    refine List.sum_le_sum fun i _ ↦ ?_
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left _ (pairCost_add_le nm hm)
  omega

include hnm in
/-- **Any message raises the potential by at most `|idx| · Lw · nmax`.** -/
theorem latePot_cons_le (Lw : ℕ) (m : Bytes) (keys : List Bytes) :
    latePot nm idx Lw (m :: keys) ≤ latePot nm idx Lw keys + idx.length * (Lw * nmax) := by
  rw [latePot_cons]
  have hown := own_le nm idx hnm Lw m (m :: keys)
  have hrest : potSum nm idx Lw keys (m :: keys) ≤ latePot nm idx Lw keys :=
    List.sum_le_sum fun x _ ↦ List.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (unknownAt_cons_le nm x i m keys)
  omega

/-! ## The extracted words are the chain's choices -/

/-- **A message first answered at step `k`** with the answer `a`, in the kit's evaluations. -/
def KBorn (T : PermutationTranscript) (m : Bytes) (a : A) (k : ℕ) : Prop :=
  k < T.length ∧ lookupEval (ak.evals (T.take k)) m = none ∧ lookupEval (ak.evals (T.take (k + 1))) m = some a

/-- The digests the kit's evaluations of a transcript give are its answers. -/
theorem look_evals (T : PermutationTranscript) : ak.look (ak.evals T) = answersOf T := (ak.answersOf_eq T).symm

/-- **A birth of the answers is a birth in the kit's**, of an answer with that digest. -/
theorem kBorn_of_born {T : PermutationTranscript} {m : Bytes} {d : Digest320} {k : ℕ} (hb : Born T m d k) :
    ∃ a, KBorn ak T m a k ∧ ak.dig a = d := by
  have h0 := hb.before
  have h1 := hb.after
  rw [ak.answersOf_eq, ak.look_eq, Option.map_eq_none_iff] at h0
  rw [ak.answersOf_eq, ak.look_eq, Option.map_eq_some_iff] at h1
  obtain ⟨a, ha, rfl⟩ := h1
  exact ⟨a, ⟨hb.lt, h0, ha⟩, rfl⟩

/-- A message answered at a prefix is among its evaluations' messages. -/
theorem mem_keys_of_answer {T : PermutationTranscript} {x : Bytes} {d : Digest320} (h : answersOf T x = some d) :
    x ∈ (ak.evals T).map Prod.fst := by
  rw [ak.answersOf_eq, ak.look_eq, Option.map_eq_some_iff] at h
  obtain ⟨a, ha, -⟩ := h
  exact List.mem_map.mpr ⟨_, PcsUse.lookupEval_mem ha, rfl⟩

/-- **The extractor's words are its sole survivor's.** -/
theorem extract_sole {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} {log : Security.Rpm.Log}
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    ∃ q, LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh)
      (LeanPcs.wordUnder (lookupEval (LeanPcs.commitEvals log)) sh cm.root)
      (LeanPcs.pointOf (lookupEval (LeanPcs.commitEvals log)) sh.n cm.root) cm.oodValue = {q} ∧
      q.values = W := by
  unfold LeanPcs.pcsExtractor LeanPcs.extractOn LeanPcs.extractAt at hW
  split at hW
  · rename_i hex
    exact ⟨hex.choose, hex.choose_spec, Option.some.inj hW⟩
  · cases hW

/-- **The words the extractor reads under a named commitment** are the chain's choices there, from the naming
message's birth on: off the late fits (`lateBad`) its candidate fits the commitment's answer at the message's birth,
and off `oodBad` no other candidate does, in the reading of the word at that step. -/
theorem mem_survOf (shapes : List Spec.LeanPcs.Shape) {T : PermutationTranscript}
    (hs : ¬ FreshBad PcsUse.stableBad T)
    (hod : ∀ m a s, KBorn ak T m a s → ¬ oodBad ak shapes (ak.evals (T.take s)) m a)
    (hl : ∀ m a s, KBorn ak T m a s → ¬ lateBad ak nm idx (ak.evals (T.take s)) m a)
    {x : Bytes} {d : Digest320} {k : ℕ} (hb : Born T (x ++ [LeanPcs.chainTag]) d k) {i : ι} (hi : i ∈ idx)
    {sh : Spec.LeanPcs.Shape} {cm : Spec.LeanPcs.Commitment} (hnm : nm (x ++ [LeanPcs.chainTag]) i = some (sh, cm))
    (hsh : sh ∈ shapes) (hn : sh.n < 256) {j : ℕ} (hkj : k ≤ j) (hjT : j ≤ T.length)
    (hend : ∀ z, PcsUse.shakeAt T z = some cm.root → PcsUse.shakeAt (T.take j) z = some cm.root)
    {log : Security.Rpm.Log} {tc : ℕ} (hlog : LeanPcs.commitQueries log = T.take tc) (htc : tc ≤ T.length)
    {W : Vector K (2 ^ sh.n)} (hW : LeanPcs.pcsExtractor sh cm log = some W) :
    W ∈ survOf ak sh (ak.evals (T.take j)) cm := by
  set r := cm.root with hr
  set v := cm.oodValue with hv
  set P : ℕ → List (Option E) := fun t ↦ LeanPcs.pointOf (answersOf (T.take t)) sh.n r with hP
  have hrd : ∀ t, readings ak sh (ak.evals (T.take t)) r =
      [LeanPcs.wordUnder (answersOf (T.take t)) sh r, LeanPcs.wordUnder (fun _ ↦ none) sh r] := fun t ↦ by
    rw [readings, look_evals]
  have hw : lookupEval (LeanPcs.commitEvals log) = answersOf (T.take tc) := by
    unfold LeanPcs.commitEvals
    rw [hlog]
    rfl
  obtain ⟨q, hq, rfl⟩ := extract_sole hW
  rw [hw] at hq
  have hqm : q ∈ LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh)
      (LeanPcs.wordUnder (answersOf (T.take tc)) sh r) (P tc) v := by
    rw [hq]
    rfl
  -- an out-of-domain message's birth: in the kit's answers, after the naming message's, which it is not
  have hkb : ∀ {s b d'}, Born T (oodMsg sh.n r b) d' s →
      ∃ a, KBorn ak T (oodMsg sh.n r b) a s ∧ ak.dig a = d' ∧ ak.look (ak.evals (T.take s)) (oodMsg sh.n r b) = none :=
    fun hb' ↦ by
      obtain ⟨a, ha, he⟩ := kBorn_of_born ak hb'
      exact ⟨a, ha, he, by rw [look_evals]; exact hb'.before⟩
  have hbefore : ∀ {s b d'}, Born T (oodMsg sh.n r b) d' s → k ≤ s → k < s := fun hb' hks ↦ by
    rcases Nat.lt_or_eq_of_le hks with h | rfl
    · exact h
    · exact absurd (PcsUse.eq_of_born_same hb'.lt hb'.before (by rw [hb'.after]; simp) hb.before
        (by rw [hb.after]; simp)) (oodMsg_ne _ _ _ _ (by decide))
  have hkey : ∀ {s y d'} {k' : ℕ}, Born T y d' k' → k' < s → y ∈ (ak.evals (T.take s)).map Prod.fst :=
    fun hb' hs' ↦ mem_keys_of_answer ak (PcsUse.answersOf_take_le hs hb'.after _ hs')
  -- the reading `Wd`: the word the extractor read, a reading at every later step and at every earlier coordinate's
  obtain ⟨Wd, hWtc, hlate, hearly, htarget⟩ : ∃ Wd : Spec.Prover.Word,
      LeanPcs.wordUnder (answersOf (T.take tc)) sh r = Wd ∧
      (∀ s, j ≤ s → s ≤ T.length → Wd ∈ readings ak sh (ak.evals (T.take s)) r) ∧
      (∀ s b d', s < j → b < sh.n → Born T (oodMsg sh.n r b) d' s →
        Wd ∈ readings ak sh (ak.evals (T.take s)) r) ∧
      (∀ w, w ∈ soleOf sh Wd (P j) v → w ∈ survOf ak sh (ak.evals (T.take j)) cm) := by
    by_cases hknown : ∃ z, PcsUse.shakeAt (T.take tc) z = some r
    · obtain ⟨z, hz⟩ := hknown
      have hzT : PcsUse.shakeAt T z = some r := PcsUse.answersOf_take_end hs hz
      have hwT : ∀ s, s ≤ T.length → (∃ z', PcsUse.shakeAt (T.take s) z' = some r) →
          LeanPcs.wordUnder (answersOf (T.take s)) sh r = LeanPcs.wordUnder (answersOf T) sh r :=
        fun s hsT ⟨z', hz'⟩ ↦ PcsUse.wordUnder_take_eq hs hsT sh hz'
      refine ⟨LeanPcs.wordUnder (answersOf T) sh r, hwT tc htc ⟨z, hz⟩, fun s hjs hsT ↦ ?_,
        fun s b d' hsj hbn hb' ↦ ?_, fun w hw' ↦ ?_⟩
      · rw [hrd]
        exact List.mem_cons.mpr (Or.inl (hwT s hsT ⟨z, PcsUse.answersOf_take_le hs (hend z hzT) s hjs⟩).symm)
      · rw [hrd]
        refine List.mem_cons.mpr (Or.inl ?_)
        by_cases hks : ∃ z', PcsUse.shakeAt (T.take s) z' = some r
        · exact (hwT s (by omega) hks).symm
        · exfalso
          -- the root is found between the coordinate's birth and `j`
          have hzK := hend z hzT
          have hzs : answersOf (T.take s) (z ++ [LeanPcs.shakeTag]) = none := by
            rcases hzs : answersOf (T.take s) (z ++ [LeanPcs.shakeTag]) with _ | r'
            · rfl
            · have := (PcsUse.answersOf_take_le hs hzs _ hsj.le).symm.trans hzK
              exact absurd ⟨z, hzs.trans (by rw [Option.some.inj this])⟩ hks
          obtain ⟨s', hss', hs'T, hs'0, hs'1⟩ := PcsUse.exists_birth (by omega : s ≤ T.length) hzs
            (by rw [show answersOf T (z ++ [LeanPcs.shakeTag]) = some r from hzT]; simp)
          obtain ⟨dz, hdz⟩ := Option.ne_none_iff_exists'.mp hs'1
          obtain rfl : dz = r := Option.some.inj ((PcsUse.answersOf_take_end hs hdz).symm.trans hzT)
          have hbz : Born T (z ++ [LeanPcs.shakeTag]) r s' := ⟨hs'T, hs'0, hdz⟩
          have hss : s < s' := by
            rcases Nat.lt_or_eq_of_le hss' with h | rfl
            · exact h
            · exact absurd (PcsUse.eq_of_born_same hb'.lt hb'.before (by rw [hb'.after]; simp) hs'0
                (by rw [hdz]; simp)) (oodMsg_ne _ _ _ _ (by decide))
          obtain ⟨az, haz, hdig⟩ := kBorn_of_born ak hbz
          exact hod _ az s' haz (Or.inr ⟨_, hkey hb' hss, sh.n, b, hn, by omega, by rw [hdig]⟩)
      · refine Set.mem_union_left _ ?_
        have hK : LeanPcs.wordUnder (ak.look (ak.evals (T.take j))) sh cm.root =
            LeanPcs.wordUnder (answersOf T) sh r := by
          rw [look_evals]
          exact hwT j hjT ⟨z, hend z hzT⟩
        unfold soleOf at hw' ⊢
        rw [hK, ptOf, look_evals]
        exact hw'
    · have hnone : LeanPcs.wordUnder (answersOf (T.take tc)) sh r = LeanPcs.wordUnder (fun _ ↦ none) sh r :=
        PcsUse.wordUnder_of_unknown _ sh fun z hz ↦ hknown ⟨z, hz⟩
      refine ⟨_, hnone, fun s _ _ ↦ ?_, fun s _ _ _ _ _ ↦ ?_, fun w hw' ↦ Set.mem_union_right _ ?_⟩
      · rw [hrd]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · rw [hrd]
        exact List.mem_cons_of_mem _ List.mem_cons_self
      · unfold soleOf at hw' ⊢
        rw [ptOf, look_evals]
        exact hw'
  rw [hWtc] at hqm
  obtain ⟨hqc, hqf⟩ := hqm
  -- the candidate fits at `j`
  have hfit : LeanPcs.FitsOn q (P j) v := by
    rcases Nat.le_total tc j with h | h
    · exact fitsOn_mono (ext_point hs h _ _) hqf
    · by_contra hnf
      obtain ⟨s, hjs, hstc, b, hb', d', hborn, hns, hs1⟩ :=
        point_transition hs (P := fun p ↦ LeanPcs.FitsOn q p v) hn r h htc hnf hqf
      obtain ⟨a, ha, hdig, hm0⟩ := hkb hborn
      refine hl _ a s ha ⟨hm0, _, hkey hb (hbefore hborn (hkj.trans hjs)), i, hi, sh, cm, hnm, b, hb', rfl, Wd,
        hlate s hjs (by omega), q, hqc, ?_, ?_⟩
      · rw [ptOf, look_evals]
        exact hns
      · rw [ptOf, look_evals, hdig]
        exact hs1
  -- and is the only one there
  have huniq : LeanPcs.survivors sh.n sh.logInvRate (LeanPcs.thr0 sh) Wd (P j) v = {q} := by
    refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hqc, hfit⟩, fun q' ⟨hq'c, hq'f⟩ ↦ ?_⟩
    by_contra hne
    obtain ⟨s, -, hsj, b, hb', d', hborn, hns, hs1⟩ :=
      point_transition hs (P := fun p ↦ LeanPcs.AgreeOn q' q p) hn r (Nat.zero_le j) hjT
        (by rw [point_zero]; exact LeanPcs.not_agreeOn_replicate hne) (hq'f.agreeOn hfit)
    obtain ⟨a, ha, hdig, hm0⟩ := hkb hborn
    refine hod _ a s ha (Or.inl ⟨hm0, sh, hsh, r, b, hb', rfl, Wd, hearly s b d' hsj hb' hborn, q', hq'c, q, hqc,
      ?_, ?_⟩)
    · rw [ptOf, look_evals]
      exact hns
    · rw [ptOf, look_evals, hdig]
      exact hs1
  exact htarget _ ⟨q, huniq, rfl⟩

end PcsUse.Ood

end
