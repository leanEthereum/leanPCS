module

public import PcsUse.Fs

/-!
# The extracted words are fixed when their root is known

leanPCS's extractor reads a commitment's words off the Merkle tree under its root, in the hash
answers of the log (`LeanPcs.wordUnder`: the leaves whose openings climb to the root), then picks
among that word's candidates (`LeanPcs.Candidates`, at most `listMax0` of them) by the commitment's
out-of-domain value. A Fiat–Shamir challenge drawn after the root is known is independent of that
word: `stable_le`, in a recorded game of at most `Q` calls, the word under every root known at a
prefix of the transcript is the word under it at the end, except with probability at most
`Q · 3Q / 2^320 + Q² / 2^508`. So the candidates, and the extracted words among them
(`pcsExtractor_mem_candidates`), are fixed when the root is first known.

The proof is `PcsUse.Fs` with the bad set `stableBad`: a new answer equal to an earlier answer,
or to the 40 bytes at offset `0` or `40` of an earlier message (where a Merkle node holds its
children). Outside it, the answers only grow (`answersOf_take_le`), an answer known at a prefix has
its preimages known there (`preimage_known`), and so do the nodes of every opening that climbs to a
known root (`climb_known`): the openings, and so the word, are the same (`wordUnder_take_eq`).
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

open OracleComp OracleSpec
open scoped ENNReal

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.RpmVcv LeanPcs

/-! ## The bad set -/

/-- The 40 bytes of a message at an offset. -/
def chunk40 (o : ℕ) (x : Bytes) : Bytes := (x.drop o).take 40

/-- **The stability's bad set**: an answer of the evaluations before, or the 40 bytes at `0` or
`40` of one of their messages. -/
def stableBad : BadSet := fun L _ d ↦
  (∃ p ∈ L, p.2 = d) ∨ ∃ p ∈ L, chunk40 0 p.1 = Merkle.digestBytes d ∨
    chunk40 40 p.1 = Merkle.digestBytes d

/-! ## Answers along the transcript -/

/-- An answer is an evaluation. -/
theorem lookupEval_mem {D : Type} {L : List (Bytes × D)} {x : Bytes} {d : D}
    (h : lookupEval L x = some d) : (x, d) ∈ L := by
  unfold lookupEval at h
  rw [Option.map_eq_some_iff] at h
  obtain ⟨p, hp, rfl⟩ := h
  have hx : p.1 = x := by simpa using List.find?_some hp
  rw [← hx]
  exact List.mem_of_find?_eq_some hp

/-- A message answered in a list is answered in a longer one. -/
theorem lookupEval_append_ne_none {D : Type} (l L : List (Bytes × D)) {x : Bytes}
    (h : lookupEval L x ≠ none) : lookupEval (l ++ L) x ≠ none := by
  unfold lookupEval at h ⊢
  rw [Ne, Option.map_eq_none_iff, List.find?_eq_none] at h ⊢
  push Not at h ⊢
  obtain ⟨p, hp, hx⟩ := h
  exact ⟨p, List.mem_append_right _ hp, hx⟩

/-- **A step of the replay adds at most one evaluation, in front.** -/
theorem simEvals_replayStep (σ : SimSt) (e : SpQuery × SpSt) :
    ∃ l : Evals, simEvals (Common.replayStep σ e) = l ++ simEvals σ := by
  have hsame : ∀ σ' : SimSt, σ'.chains = σ.chains → ∃ l : Evals, simEvals σ' = l ++ simEvals σ :=
    fun σ' h ↦ ⟨[], by unfold simEvals Common.simPaths; rw [h]; rfl⟩
  obtain ⟨q, y⟩ := e
  cases q with
  | inverse y' => exact hsame _ (replayStep_inverse_chains σ y' y)
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · exact hsame _ (replayStep_forward_unrooted y hx hch)
      · rw [replayStep_forward_rooted y hx hch]
        unfold simEvals Common.simPaths
        simp only [List.filterMap_cons]
        split
        · exact ⟨[], rfl⟩
        · exact ⟨[_], rfl⟩
    · rw [replayStep_forward_some y hx]
      exact ⟨[], rfl⟩

/-- The transcript's prefix one longer, replayed. -/
theorem answersOf_take_succ (T : PermutationTranscript) {t : ℕ} (ht : t < T.length) :
    answersOf (T.take (t + 1)) = simAnswers (Common.replayStep
      (Common.replay pcsKit.iv ((T.take t).map pcsKit.entryTo)) (pcsKit.entryTo T[t])) := by
  rw [answersOf_eq, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some,
    List.map_append, List.map_singleton, replay_append]

/-- **A message answered at a prefix stays answered.** -/
theorem answersOf_take_succ_ne_none (T : PermutationTranscript) {t : ℕ} (ht : t < T.length)
    {x : Bytes} (h : answersOf (T.take t) x ≠ none) : answersOf (T.take (t + 1)) x ≠ none := by
  rw [answersOf_take_succ T ht]
  obtain ⟨l, hl⟩ := simEvals_replayStep (Common.replay pcsKit.iv ((T.take t).map pcsKit.entryTo))
    (pcsKit.entryTo T[t])
  rw [simAnswers, hl]
  exact lookupEval_append_ne_none l _ h

/-- **Without a changed answer, an answer at a prefix is the answer at every later prefix.** -/
theorem answersOf_take_le {Bad : BadSet} {T : PermutationTranscript} (hT : ¬ FreshBad Bad T)
    {t : ℕ} {x : Bytes} {d : Digest320} (h : answersOf (T.take t) x = some d) :
    ∀ k, t ≤ k → answersOf (T.take k) x = some d := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => exact h
  | succ k hk ih =>
    rcases Nat.lt_or_ge k T.length with hkT | hkT
    · obtain ⟨d', hd'⟩ := Option.ne_none_iff_exists'.mp
        (answersOf_take_succ_ne_none T hkT (by rw [ih]; simp))
      by_cases hdd : d = d'
      · rw [hd', hdd]
      · exact absurd ⟨k, hkT, x, d', hd', Or.inr ⟨d, ih, hdd⟩⟩ hT
    · rwa [List.take_of_length_le (by omega), ← List.take_of_length_le (l := T) (by omega : T.length ≤ k)]

/-- The answer at the end. -/
theorem answersOf_take_end {Bad : BadSet} {T : PermutationTranscript} (hT : ¬ FreshBad Bad T)
    {t : ℕ} {x : Bytes} {d : Digest320} (h : answersOf (T.take t) x = some d) :
    answersOf T x = some d := by
  rw [← List.take_length (l := T)]
  rcases Nat.le_total t T.length with hle | hle
  · exact answersOf_take_le hT h _ hle
  · rwa [List.take_of_length_le hle, ← List.take_length (l := T)] at h

/-- **A message's first answer**: the step at which a message answered at the end gets its answer,
if it had none at a prefix. -/
theorem exists_birth {T : PermutationTranscript} {t : ℕ} {x : Bytes} (ht : t ≤ T.length)
    (hnone : answersOf (T.take t) x = none) (hend : answersOf T x ≠ none) :
    ∃ k, t ≤ k ∧ k < T.length ∧ answersOf (T.take k) x = none ∧
      answersOf (T.take (k + 1)) x ≠ none := by
  classical
  have hex : ∃ n, answersOf (T.take (t + n)) x ≠ none :=
    ⟨T.length - t, by rwa [Nat.add_sub_cancel' ht, List.take_length]⟩
  let n := Nat.find hex
  have hn : answersOf (T.take (t + n)) x ≠ none := Nat.find_spec hex
  have hn0 : n ≠ 0 := fun h0 ↦ hn (by rw [show t + n = t by simp [n, h0]]; exact hnone)
  obtain ⟨n', hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hprev : answersOf (T.take (t + n')) x = none := by
    by_contra hne
    exact absurd (Nat.find_min' hex hne) (by omega)
  refine ⟨t + n', by omega, ?_, hprev, by
    rw [show t + n' + 1 = t + n by omega]
    exact hn⟩
  by_contra hge
  apply hn
  rw [List.take_of_length_le (by omega)]
  rw [List.take_of_length_le (by omega)] at hprev
  exact hprev

/-! ## Known answers -/

section Known

variable {T : PermutationTranscript} (hT : ¬ FreshBad stableBad T) {t : ℕ} (ht : t ≤ T.length)
include hT ht

/-- **A message whose answer at the end is an answer known at a prefix is answered there.** -/
theorem preimage_known {x x' : Bytes} {d : Digest320} (hx : answersOf T x = some d)
    (hx' : answersOf (T.take t) x' = some d) : answersOf (T.take t) x = some d := by
  rcases hxt : answersOf (T.take t) x with _ | d'
  · exfalso
    obtain ⟨k, htk, hk, hnone, hsome⟩ := exists_birth ht hxt (by rw [hx]; simp)
    obtain ⟨d'', hd''⟩ := Option.ne_none_iff_exists'.mp hsome
    have hd : d'' = d := Option.some.inj ((answersOf_take_end hT hd'').symm.trans hx)
    subst hd
    exact hT ⟨k, hk, x, d'', hd'', Or.inl ⟨hnone, Or.inl ⟨(x', d''),
      lookupEval_mem (answersOf_take_le hT hx' k htk), rfl⟩⟩⟩
  · rw [← Option.some.inj ((answersOf_take_end hT hxt).symm.trans hx)]

/-- **A message whose answer at the end is 40 bytes at `0` or `40` of a message known at a prefix
is answered there.** -/
theorem chunk_known {x y : Bytes} {d : Digest320} (hx : answersOf T x = some d)
    (hy : answersOf (T.take t) y ≠ none)
    (hc : chunk40 0 y = Merkle.digestBytes d ∨ chunk40 40 y = Merkle.digestBytes d) :
    answersOf (T.take t) x = some d := by
  rcases hxt : answersOf (T.take t) x with _ | d'
  · exfalso
    obtain ⟨k, htk, hk, hnone, hsome⟩ := exists_birth ht hxt (by rw [hx]; simp)
    obtain ⟨d'', hd''⟩ := Option.ne_none_iff_exists'.mp hsome
    have hd : d'' = d := Option.some.inj ((answersOf_take_end hT hd'').symm.trans hx)
    subst hd
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hy
    exact hT ⟨k, hk, x, d'', hd'', Or.inl ⟨hnone, Or.inr ⟨(y, e),
      lookupEval_mem (answersOf_take_le hT he k htk), hc⟩⟩⟩
  · rw [← Option.some.inj ((answersOf_take_end hT hxt).symm.trans hx)]

/-- The SHAKE256-320 answers at a prefix. -/
abbrev shakeAt (T : PermutationTranscript) : Bytes → Option Digest320 :=
  fun z ↦ answersOf T (z ++ [shakeTag])

/-- **The nodes of an opening that climbs to a root known at a prefix are known there**: every
message the end answers with the climb's start is answered with it at the prefix. -/
theorem climb_known {r : Digest320} :
    ∀ (path : List Digest320) (n : Digest320) (q : ℕ),
      Merkle.climb (m := Option) (shakeAt T) n q path = some r →
      (∀ z, shakeAt T z = some r → shakeAt (T.take t) z = some r) →
      Merkle.climb (m := Option) (shakeAt (T.take t)) n q path = some r ∧
        ∀ z, shakeAt T z = some n → shakeAt (T.take t) z = some n
  | [], n, q, h, hr => by
    simp only [Merkle.climb, pure, Option.some.injEq] at h
    subst h
    exact ⟨rfl, hr⟩
  | s :: ss, n, q, h, hr => by
    rw [Rom.climb_cons, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, hc⟩ := h
    obtain ⟨hc', hpk⟩ := climb_known ss p (q / 2) hc hr
    have hpt := hpk _ hp
    refine ⟨?_, fun z hz ↦ chunk_known hT ht (x := z ++ [shakeTag])
      (y := Rom.nodeInput n s q ++ [shakeTag]) hz (by
        show shakeAt (T.take t) (Rom.nodeInput n s q) ≠ none
        rw [hpt]
        simp) ?_⟩
    · rw [Rom.climb_cons, hpt]
      exact hc'
    · simp only [Rom.nodeInput, chunk40]
      split
      · left
        rw [List.append_assoc, List.drop_zero, List.take_left' (Rom.Merkle.digestBytes_length n)]
      · right
        rw [List.append_assoc, List.drop_left' (Rom.Merkle.digestBytes_length s),
          List.take_left' (Rom.Merkle.digestBytes_length n)]

/-- **The word under a root known at a prefix is the word under it at the end.** -/
theorem wordUnder_take_eq (shape : LeanPcs.Shape) {r : Digest320} {z₀ : Bytes}
    (hr : shakeAt (T.take t) z₀ = some r) :
    wordUnder (answersOf (T.take t)) shape r = wordUnder (answersOf T) shape r := by
  have hrk : ∀ z, shakeAt T z = some r → shakeAt (T.take t) z = some r := fun z hz ↦
    preimage_known hT ht (x := z ++ [shakeTag]) (x' := z₀ ++ [shakeTag]) hz hr
  have hmono : ∀ x v, shakeAt (T.take t) x = some v → shakeAt T x = some v := fun _ _ h ↦
    answersOf_take_end hT h
  unfold wordUnder Rom.extract
  funext p
  show Rom.pickLeaf _ _ = Rom.pickLeaf _ _
  congr 1
  funext o
  refine propext ⟨Rom.openOne_mono hmono, fun h ↦ ?_⟩
  rw [Rom.openOne_eq_some_true_iff] at h ⊢
  obtain ⟨hw, hl, ld, hld, hc⟩ := h
  obtain ⟨hc', hldk⟩ := climb_known hT ht o.path ld p hc hrk
  exact ⟨hw, hl, ld, hldk _ hld, hc'⟩

end Known

/-! ## In the random-permutation model -/

/-- **The bad set's size**: three digests for each evaluation before. -/
theorem card_stableBad_le (L : Evals) (m : Bytes) [Fintype {d // stableBad L m d}] :
    Fintype.card {d // stableBad L m d} ≤ 3 * L.length := by
  classical
  let outs : Finset Digest320 := (L.map Prod.snd).toFinset
  let chunks : List Bytes := L.flatMap fun p ↦ [chunk40 0 p.1, chunk40 40 p.1]
  let pre : Finset Digest320 := Finset.univ.filter fun d ↦ Merkle.digestBytes d ∈ chunks
  have hsub : Finset.univ.filter (stableBad L m) ⊆ outs ∪ pre := fun d hd ↦ by
    rw [Finset.mem_filter] at hd
    rcases hd.2 with ⟨p, hp, rfl⟩ | ⟨p, hp, hc⟩
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map_of_mem hp))
    · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        List.mem_flatMap.mpr ⟨p, hp, ?_⟩⟩)
      rcases hc with hc | hc
      · rw [← hc]
        exact List.mem_cons_self
      · rw [← hc]
        exact List.mem_cons_of_mem _ List.mem_cons_self
  have hpre : pre.card ≤ chunks.toFinset.card :=
    Finset.card_le_card_of_injOn (fun d ↦ Merkle.digestBytes d)
      (fun d hd ↦ List.mem_toFinset.mpr (Finset.mem_filter.mp hd).2)
      (fun a _ b _ h ↦ Rom.Merkle.digestBytes_injective h)
  calc Fintype.card {d // stableBad L m d}
      = (Finset.univ.filter (stableBad L m)).card := Fintype.card_subtype _
    _ ≤ (outs ∪ pre).card := Finset.card_le_card hsub
    _ ≤ outs.card + pre.card := Finset.card_union_le _ _
    _ ≤ L.length + chunks.length :=
        Nat.add_le_add ((List.toFinset_card_le _).trans (le_of_eq (List.length_map _)))
          (hpre.trans (List.toFinset_card_le _))
    _ = 3 * L.length := by
        simp only [chunks, List.length_flatMap, List.length_cons, List.length_nil, List.map_const',
          List.sum_replicate, smul_eq_mul]
        ring

/-- **A root known at a prefix whose word changes after it.** -/
def Unstable (T : PermutationTranscript) : Prop :=
  ∃ t ≤ T.length, ∃ (shape : LeanPcs.Shape) (r : Digest320) (z : Bytes),
    shakeAt (T.take t) z = some r ∧ wordUnder (answersOf (T.take t)) shape r ≠ wordUnder (answersOf T) shape r

open Classical in
/-- **The words under the roots are fixed when the roots are known**, in the random-permutation
model: in a recorded game of at most `Q` calls of `π`, `π⁻¹`, the word under a root known at a
prefix of the transcript differs from the word under it at the end with probability at most
`Q · 3Q / 2^320 + Q² / 2^508`. -/
theorem stable_le {α : Type} (G : Rpm.Comp α) {Q : ℕ}
    (hG : G.QueryCostAtMost Rpm.permutationCallCost Q) :
    Rpm.Pr (Rpm.run (Security.Frame.recorded G)) (fun p ↦ Unstable (commitQueries p.2)) ≤
      (Q : ℚ) * ((3 * Q : ℕ) : ℚ) / 2 ^ 320 + (Q : ℚ) ^ 2 / 2 ^ 508 :=
  (Pr_run_mono _ fun _ h ↦ by
    by_contra hf
    obtain ⟨t, ht, shape, r, z, hr, hne⟩ := h
    exact hne (wordUnder_take_eq hf ht shape hr)).trans
    (fresh_le G hG stableBad fun L m hL ↦
      (card_stableBad_le L m).trans (Nat.mul_le_mul_left 3 hL.le))

/-! ## On the statement's logs -/

/-- **The permutation queries of a prefix of a log are a prefix of its permutation queries.** -/
theorem commitQueries_take (log : Rpm.Log) (k : ℕ) :
    ∃ t ≤ (commitQueries log).length, commitQueries (log.take k) = (commitQueries log).take t := by
  have hp : commitQueries (log.take k) <+: commitQueries log :=
    (List.take_prefix k log).filterMap _
  exact ⟨_, hp.length_le, List.prefix_iff_eq_take.mp hp⟩

/-- **Without an unstable root, the word under a root known at a prefix of a log is the word under
it in the whole log**, both read off the logs' hash answers as leanPCS's extractor reads them. -/
theorem wordUnder_prefix_eq {log : Rpm.Log} (hs : ¬ Unstable (commitQueries log)) (k : ℕ)
    (shape : LeanPcs.Shape) {r : Digest320} {z : Bytes}
    (hr : lookupEval (commitEvals (log.take k)) (z ++ [shakeTag]) = some r) :
    wordUnder (lookupEval (commitEvals (log.take k))) shape r =
      wordUnder (lookupEval (commitEvals log)) shape r := by
  obtain ⟨t, ht, he⟩ := commitQueries_take log k
  have hr' : shakeAt ((commitQueries log).take t) z = some r := by
    rw [← he]
    exact hr
  by_contra hne
  exact hs ⟨t, ht, shape, r, z, hr', by
    show wordUnder (answersOf ((commitQueries log).take t)) shape r ≠
      wordUnder (answersOf (commitQueries log)) shape r
    rw [← he]
    exact hne⟩

/-- **leanPCS's extractor returns a candidate's words** of the word under the commitment's root. -/
theorem pcsExtractor_mem_candidates {shape : LeanPcs.Shape} {c : LeanPcs.Commitment} {log : Rpm.Log}
    {words : Vector K (2 ^ shape.n)} (h : pcsExtractor shape c log = some words) :
    ∃ q ∈ LeanVM.Protocol.EndToEnd.Candidates shape.n shape.logInvRate (thr0 shape)
      (wordUnder (lookupEval (commitEvals log)) shape c.root), q.values = words := by
  unfold pcsExtractor extractOn extractAt at h
  split at h
  · rename_i hex
    refine ⟨hex.choose, ?_, Option.some.inj h⟩
    have hmem : hex.choose ∈ survivors shape.n shape.logInvRate (thr0 shape)
        (wordUnder (lookupEval (commitEvals log)) shape c.root)
        (pointOf (lookupEval (commitEvals log)) shape.n c.root) c.oodValue :=
      (Set.ext_iff.mp hex.choose_spec _).mpr (Set.mem_singleton _)
    exact hmem.1
  · cases h

end PcsUse

/-- info: 'PcsUse.stable_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.stable_le

/-- info: 'PcsUse.wordUnder_prefix_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.wordUnder_prefix_eq

/-- info: 'PcsUse.pcsExtractor_mem_candidates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.pcsExtractor_mem_candidates

end
