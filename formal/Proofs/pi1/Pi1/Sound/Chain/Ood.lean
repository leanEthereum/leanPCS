-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Chain.Core
public import PcsUse.Stable

/-!
# The out-of-domain answer along the transcript

A commitment a chain message names carries an out-of-domain answer `v` at the point whose coordinate `b` is the
Keccak-256 digest of `oodInput n r b` (`oodMsg`). The words leanPCS's extractor reads under the commitment are the
sole candidate of the word under the root that fits `v` on the point as far as the log knows it; the chain's choices
(`survOf`) are that survivor at the chain message's birth. They are the same off three events:

* `collBad`: a coordinate's first answer makes two candidates of a reading of the word under a root, at one of the
  chain's shapes, agree on the point as far as known, which they did not (at most `C(L, 2)` coordinates a reading);
* `oodRootBad`: a root is found after one of its coordinates was asked (a `320`-bit digest);
* `lateBad`: a coordinate's first answer makes a candidate fit the answer `v` of a commitment a chain message already
  names, which it did not (at most `L` coordinates a reading and a commitment named: paid once for each named
  commitment and each of its coordinates, `Pi1.Sound.Chain.OodCount`).

The deterministic facts: the point as far as known only grows (`ext_point`), is unknown at the start (`point_zero`),
and changes at a step only by the coordinate whose message is born there (`point_step`).
-/

@[expose] public section

namespace Pi1.Sound.Chain

open Spec Spec.Field LeanPcs.Protocol LeanPcs Spec.LeanPcs Pi1.Sound.Rate Pi1.Rounds
open LeanPcs.Protocol.Compile LeanPcs.Protocol.EndToEnd
open PcsUse (FreshBad answersOf)

variable {St : Type} (S : ChainSpec St)

/-! ## The events -/

/-- **Coordinate `b`'s message** of the out-of-domain point of a root at `n` variables. -/
abbrev oodMsg (n : ℕ) (r : Digest320) (b : ℕ) : Bytes := LeanPcs.oodInput n r b ++ [keccakTag]

/-- A shape's candidates of a word, at level `0`'s threshold. -/
noncomputable abbrev candsW (sh : Spec.LeanPcs.Shape) (W : Spec.Prover.Word) : Set (Column sh.n) :=
  Candidates sh.n sh.logInvRate (thr0 sh) W

/-- **The two readings of the word under a root** at `H`: by its answers, and by none. -/
noncomputable def readings (sh : Spec.LeanPcs.Shape) (H : RateEvals) (r : Digest320) : List Spec.Prover.Word :=
  [wordUnder (ansOf H) sh r, wordUnder (fun _ ↦ none) sh r]

/-- **Two candidates made to agree**: a coordinate of a root at one of the chain's shapes gets its first answer, and
it makes two candidates of a reading of the word under the root agree on the point as far as known. -/
def collBad : RateBadSet := fun H m a ↦
  ansOf H m = none ∧ ∃ sh ∈ S.shapes, ∃ r b, b < sh.n ∧ m = oodMsg sh.n r b ∧
    ∃ W ∈ readings sh H r, ∃ q ∈ candsW sh W, ∃ q' ∈ candsW sh W,
      ¬ AgreeOn q q' (ptOf H sh.n r) ∧ AgreeOn q q' ((ptOf H sh.n r).set b (some (coordinateOf a.digest)))

/-- **A root found after one of its coordinates was asked.** -/
def oodRootBad : RateBadSet := fun H _ a ↦
  ∃ x ∈ H.map Prod.fst, ∃ n b, n < 256 ∧ b < 256 ∧ x = oodMsg n a.digest b

/-- **The out-of-domain events of a uniform count.** -/
def oodBad : RateBadSet := fun H m a ↦ collBad S H m a ∨ oodRootBad H m a

/-- **A chain message `x` names a commitment at round `k`.** -/
def Names (x : Bytes) (k : ℕ) (sh : Spec.LeanPcs.Shape) (cm : Spec.LeanPcs.Commitment) : Prop :=
  x.getLast? = some shakeTag ∧ S.commit k (x.dropLast.drop Spec.Pi1.stateBytes) = some (sh, cm)

/-- **A candidate made to fit late**: a coordinate of a commitment an earlier chain message names gets its first
answer, and it makes a candidate of a reading of the word under the root fit the commitment's answer. -/
def lateBad : RateBadSet := fun H m a ↦
  ansOf H m = none ∧ ∃ x ∈ H.map Prod.fst, ∃ k < S.rounds.length, ∃ sh cm, Names S x k sh cm ∧
    ∃ b < sh.n, m = oodMsg sh.n cm.root b ∧ ∃ W ∈ readings sh H cm.root, ∃ q ∈ candsW sh W,
      ¬ FitsOn q (ptOf H sh.n cm.root) cm.oodValue ∧
        FitsOn q ((ptOf H sh.n cm.root).set b (some (coordinateOf a.digest))) cm.oodValue

/-- **The chain's shapes**: every round's commitment at one of them; each valid, of at most `L` candidates and `nmax`
variables. -/
def ShapesBound (L nmax : ℕ) : Prop :=
  (∀ k < S.rounds.length, ∀ chunk sh cm, S.commit k chunk = some (sh, cm) → sh ∈ S.shapes) ∧
    ∀ sh ∈ S.shapes, sh.Valid ∧ listMax0 sh ≤ L ∧ sh.n ≤ nmax

/-- A valid shape has fewer than `256` variables. -/
theorem n_lt_of_valid {sh : Spec.LeanPcs.Shape} (h : sh.Valid) : sh.n < 256 := by
  have := h.2.1
  unfold Spec.LeanPcs.maxVariables at this
  omega

/-! ## The point along the transcript -/

variable {T : LeanPcs.PermutationTranscript}

/-- **An answer at a prefix is an answer at every longer prefix.** -/
theorem answersOf_mono {t t' : ℕ} (h : t ≤ t') {x : Bytes} {d : Digest320}
    (hx : answersOf (T.take t) x = some d) : answersOf (T.take t') x = some d := by
  rw [answersOf_eq_map, Option.map_eq_some_iff] at hx ⊢
  obtain ⟨a, ha, rfl⟩ := hx
  refine ⟨a, rateAnswersOf_take_le (k := t) ?_, rfl⟩
  rwa [List.take_take, Nat.min_eq_left h]

/-- The answers of the empty prefix are none. -/
theorem answersOf_take_zero (x : Bytes) : answersOf (T.take 0) x = none := by
  rw [List.take_zero, answersOf, PcsUse.pcsEvaluations_nil]
  rfl

/-- `p'` knows every coordinate `p` knows, with its value. -/
def Ext (p p' : List (Option E)) : Prop :=
  p.length = p'.length ∧ ∀ (b : ℕ) (c : E), p[b]? = some (some c) → p'[b]? = some (some c)

/-- **A fit on less known is a fit on more known.** -/
theorem fitsOn_mono {μ : ℕ} {q : Column μ} {p p' : List (Option E)} {v : E} (h : Ext p p') (hq : FitsOn q p v) :
    FitsOn q p' v :=
  fun z hz ↦ hq z ⟨hz.1.trans h.1.symm, fun b c hb ↦ hz.2 b c (h.2 b c hb)⟩

/-- Partial points agree where their answers agree on the coordinates' inputs. -/
theorem partialPoint_congr {A A' : Bytes → Option Spec.Keccak.Digest256} {n : ℕ} {r : Digest320}
    (h : ∀ b < n, A (LeanPcs.oodInput n r b) = A' (LeanPcs.oodInput n r b)) :
    partialPoint A n r = partialPoint A' n r := by
  unfold partialPoint
  exact List.map_congr_left fun b hb ↦ by rw [h b (List.mem_range.mp hb)]

/-- A partial point's coordinate `b`. -/
theorem getElem?_partialPoint (A : Bytes → Option Spec.Keccak.Digest256) (n : ℕ) (r : Digest320) (b : ℕ) :
    (partialPoint A n r)[b]? = (List.range n)[b]?.map fun b ↦ (A (LeanPcs.oodInput n r b)).map oodCoordinate := by
  simp [partialPoint, List.getElem?_map]

/-- **The point as far as known only grows.** -/
theorem ext_point {t t' : ℕ} (h : t ≤ t') (n : ℕ) (r : Digest320) :
    Ext (pointOf (answersOf (T.take t)) n r) (pointOf (answersOf (T.take t')) n r) := by
  refine ⟨by simp [pointOf], fun b c hb ↦ ?_⟩
  rw [pointOf, getElem?_partialPoint] at hb ⊢
  rcases hbn : (List.range n)[b]? with _ | b'
  · rw [hbn] at hb
    cases hb
  · rw [hbn] at hb
    simp only [Option.map_some, Option.some.injEq, Option.map_eq_some_iff, keccakOf] at hb ⊢
    obtain ⟨d, ⟨d', hd', rfl⟩, hc⟩ := hb
    exact ⟨_, ⟨d', answersOf_mono h hd', rfl⟩, hc⟩

/-- **The point is unknown at the start.** -/
theorem point_zero (n : ℕ) (r : Digest320) :
    pointOf (answersOf (T.take 0)) n r = List.replicate n none := by
  have e : keccakOf (answersOf (T.take 0)) = fun _ ↦ none := by
    funext x
    show (answersOf (T.take 0) (x ++ [keccakTag])).map truncate256 = none
    rw [answersOf_take_zero]
    rfl
  rw [pointOf, e, partialPoint_none]

/-- **A step changes the point only by the coordinate whose message is born there.** -/
theorem point_step {s : ℕ} (hs : s < T.length) {n : ℕ} (hn : n < 256) (r : Digest320) :
    pointOf (answersOf (T.take (s + 1))) n r = pointOf (answersOf (T.take s)) n r ∨
      ∃ b < n, ∃ a, Born T (oodMsg n r b) a s ∧ (pointOf (answersOf (T.take s)) n r)[b]? = some none ∧
        pointOf (answersOf (T.take (s + 1))) n r =
          (pointOf (answersOf (T.take s)) n r).set b (some (coordinateOf a.digest)) := by
  -- coordinates answered at `s` keep their answers
  have hkeep : ∀ b, rateAnswersOf (T.take s) (oodMsg n r b) ≠ none →
      answersOf (T.take (s + 1)) (oodMsg n r b) = answersOf (T.take s) (oodMsg n r b) := fun b hb ↦ by
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hb
    have h1 : answersOf (T.take s) (oodMsg n r b) = some a.digest := by rw [answersOf_eq_map, ha]; rfl
    rw [h1, answersOf_mono (Nat.le_succ s) h1]
  by_cases hnew : ∃ b < n, rateAnswersOf (T.take s) (oodMsg n r b) = none ∧
      rateAnswersOf (T.take (s + 1)) (oodMsg n r b) ≠ none
  · obtain ⟨b, hb, h0, h1⟩ := hnew
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp h1
    have hborn : Born T (oodMsg n r b) a s := ⟨hs, h0, ha⟩
    refine Or.inr ⟨b, hb, a, hborn, ?_, ?_⟩
    · rw [pointOf]
      refine partialPoint_getElem?_fresh hb ?_
      change (answersOf (T.take s) (oodMsg n r b)).map truncate256 = none
      rw [answersOf_eq_map, h0]
      rfl
    · change partialPoint _ n r = (partialPoint _ n r).set b (some (oodCoordinate (truncate256 a.digest)))
      rw [← partialPoint_update hn hb]
      refine partialPoint_congr fun b' hb' ↦ ?_
      by_cases hbb : LeanPcs.oodInput n r b' = LeanPcs.oodInput n r b
      · rw [hbb, ite_eq_left_of_eq_true _ _ (eq_self _)]
        change (answersOf (T.take (s + 1)) (oodMsg n r b)).map truncate256 = _
        rw [answersOf_eq_map, ha]
        rfl
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hbb)]
        change (answersOf (T.take (s + 1)) (oodMsg n r b')).map truncate256 =
          (answersOf (T.take s) (oodMsg n r b')).map truncate256
        congr 1
        by_cases h0' : rateAnswersOf (T.take s) (oodMsg n r b') = none
        · have hn1 : rateAnswersOf (T.take (s + 1)) (oodMsg n r b') = none := by
            by_contra h1'
            obtain ⟨a', ha'⟩ := Option.ne_none_iff_exists'.mp h1'
            have e := eq_of_born_same (Born.mk hs h0' ha') hborn
            exact hbb (List.append_cancel_right e)
          rw [answersOf_eq_map, answersOf_eq_map, hn1, h0']
        · exact hkeep b' h0'
  · refine Or.inl ?_
    rw [pointOf, pointOf]
    refine partialPoint_congr fun b hb ↦ ?_
    change (answersOf (T.take (s + 1)) (oodMsg n r b)).map truncate256 =
      (answersOf (T.take s) (oodMsg n r b)).map truncate256
    congr 1
    by_cases h0 : rateAnswersOf (T.take s) (oodMsg n r b) = none
    · have h1 : rateAnswersOf (T.take (s + 1)) (oodMsg n r b) = none := by
        by_contra h1
        exact hnew ⟨b, hb, h0, h1⟩
      rw [answersOf_eq_map, answersOf_eq_map, h1, h0]
    · exact hkeep b h0

/-- **A transition of the point**: a property of the point false at `t₀` and true at `t₁ ≥ t₀` turns true at a step
`s` that brings a coordinate its first answer. -/
theorem point_transition {n : ℕ} (hn : n < 256) (r : Digest320) {P : List (Option E) → Prop} {t₀ t₁ : ℕ}
    (ht : t₀ ≤ t₁) (ht₁ : t₁ ≤ T.length) (h₀ : ¬ P (pointOf (answersOf (T.take t₀)) n r))
    (h₁ : P (pointOf (answersOf (T.take t₁)) n r)) :
    ∃ s, t₀ ≤ s ∧ s < t₁ ∧ ∃ b < n, ∃ a, Born T (oodMsg n r b) a s ∧
      (pointOf (answersOf (T.take s)) n r)[b]? = some none ∧
      ¬ P (pointOf (answersOf (T.take s)) n r) ∧
      P ((pointOf (answersOf (T.take s)) n r).set b (some (coordinateOf a.digest))) := by
  obtain ⟨s, hs0, hs1, hns, hs⟩ := exists_transition (P := fun t ↦ P (pointOf (answersOf (T.take t)) n r)) h₀ t₁
    ht h₁
  rcases point_step (lt_of_lt_of_le hs1 ht₁) hn r with he | ⟨b, hb, a, hborn, hfresh, he⟩
  · rw [he] at hs
    exact absurd hs hns
  · rw [he] at hs
    exact ⟨s, hs0, hs1, b, hb, a, hborn, hfresh, hns, hs⟩

/-- **An out-of-domain message is not a chain message.** -/
theorem oodMsg_ne (n : ℕ) (r : Digest320) (b : ℕ) (x : Bytes) : oodMsg n r b ≠ x ++ [shakeTag] := by
  intro h
  have := congrArg List.getLast? h
  simp only [List.getLast?_append, List.getLast?_singleton, Option.some_or] at this
  exact absurd (Option.some.inj this) (by decide)

end Pi1.Sound.Chain

end
