module

public import Recursion.Complete.Needs.WordsUnique
public import PcsUse.Stable
public import LeanVM.Pcs.OpenPruned

/-!
# A tree under a known root is known

Off fresh answers in `PcsUse.stableBad` (an earlier answer, or the 40 bytes at `0` or `40` of an earlier message):
no two tagged SHAKE256-320 messages share an answer at any prefix (`shakeInj_take`); and the honest tree of a word,
read off the answers at the end, is read off the answers at a prefix where its root is known (`rootOf_known`: each
node's children are answered before it, `PcsUse.chunk_known`). A root named by the 40 bytes at `152` of a message
known at a prefix is known there, off fresh answers in `namedBad` (`named_known`).
-/

@[expose] public section

/- The enumerations of the digests must never be unfolded by unification. -/
attribute [local irreducible] LeanVM.Protocol.Compile.instFintypeDigest instFintypeVector

namespace Recursion.Complete

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open PcsUse (FreshBad BadSet answersOf stableBad chunk40)
open LeanPcs (Digest320)
open LeanVM (PermutationTranscript)
open LeanVM.Protocol.Compile (Word)

/-- **A root named at byte `152`** of an earlier message (the `α`-message names `W`'s root there). -/
def namedBad : BadSet := fun L _ d ↦ ∃ p ∈ L, chunk40 152 p.1 = Compile.Merkle.digestBytes d

theorem merkle_digestBytes (d : Digest320) : Compile.Merkle.digestBytes d = LeanPcs.digestBytes d := rfl

/-- **A digest known at a prefix**: every SHAKE256-320 message the end answers with it is answered with it there. -/
def Known (T : PermutationTranscript) (t : ℕ) (d : Digest320) : Prop :=
  ∀ z, answersOf T (z ++ [LeanPcs.shakeTag]) = some d → answersOf (T.take t) (z ++ [LeanPcs.shakeTag]) = some d

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {bs : List β}, List.Forall₂ R l bs → (∀ a b, b ∈ bs → R a b → S a b) →
      List.Forall₂ S l bs
  | [], [], _, _ => List.Forall₂.nil
  | _ :: _, _ :: _, List.Forall₂.cons hr hrest, h =>
    List.Forall₂.cons (h _ _ List.mem_cons_self hr)
      (forall₂_imp_mem hrest fun a b hb hab ↦ h a b (List.mem_cons_of_mem _ hb) hab)

theorem getD_toArray_mem {α : Type} {l : List α} {b : α} (hb : b ∈ l) (d : α) :
    ∃ i < l.length, l.toArray.getD i d = b := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  exact ⟨i, hi, by simp [Array.getD_eq_getD_getElem?, hi]⟩

section Stable

variable {T : PermutationTranscript} (hT : ¬ FreshBad stableBad T)
include hT

/-- **No two tagged SHAKE256-320 messages with one answer at a prefix.** -/
theorem shakeInj_take (t : ℕ) : ShakeInj (answersOf (T.take t)) := by
  intro x y r hx hy
  by_contra hne
  have hne' : x ++ [LeanPcs.shakeTag] ≠ y ++ [LeanPcs.shakeTag] := fun h ↦ hne (List.append_cancel_right h)
  have ha := PcsUse.answersOf_take_end hT hx
  have ha' := PcsUse.answersOf_take_end hT hy
  obtain ⟨k, hkT, hk0, hk1⟩ :=
    PcsUse.exists_birth_nil (by rw [ha]; simp : answersOf T (x ++ [LeanPcs.shakeTag]) ≠ none)
  obtain ⟨k', hkT', hk0', hk1'⟩ :=
    PcsUse.exists_birth_nil (by rw [ha']; simp : answersOf T (y ++ [LeanPcs.shakeTag]) ≠ none)
  have key : ∀ {m m' : Bytes} {k k' : ℕ}, m ≠ m' → answersOf T m = some r → answersOf T m' = some r →
      k < k' →
      k' < T.length → answersOf (T.take (k + 1)) m ≠ none → answersOf (T.take k') m' = none →
      answersOf (T.take (k' + 1)) m' ≠ none → False := by
    intro m m' k k' _ ham ham' hlt hk'T h1 h0' h1'
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp h1
    have he' : answersOf (T.take k') m = some e := PcsUse.answersOf_take_le hT he k' (by omega)
    have hed : e = r := Option.some.inj ((PcsUse.answersOf_take_end hT he).symm.trans ham)
    obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.mp h1'
    have hfd : f = r := Option.some.inj ((PcsUse.answersOf_take_end hT hf).symm.trans ham')
    subst hed hfd
    exact hT ⟨k', hk'T, m', f, hf, Or.inl ⟨h0', Or.inl ⟨(m, f), PcsUse.lookupEval_mem he', rfl⟩⟩⟩
  rcases lt_trichotomy k k' with hlt | heq | hgt
  · exact key hne' ha ha' hlt hkT' hk1 hk0' hk1'
  · subst heq
    exact hne' (PcsUse.eq_of_born_same hkT hk0 hk1 hk0' hk1')
  · exact key (Ne.symm hne') ha' ha hgt hkT hk1' hk0 hk1

variable {t : ℕ} (ht : t ≤ T.length)
include ht

/-- **A digest answered at a prefix is known there.** -/
theorem known_of_answer {z₀ : Bytes} {d : Digest320}
    (h : answersOf (T.take t) (z₀ ++ [LeanPcs.shakeTag]) = some d) :
    Known T t d :=
  fun _ hz ↦ PcsUse.preimage_known hT ht hz h

/-- **A tree's levels under a known top are known.** -/
theorem levelsOf_known : ∀ (k : ℕ) (level : Array Digest320) (ls : List (Array Digest320)),
    Pi2.Sound.levelsOf (answersOf T) k level = some ls → Known T t ((ls.toArray.getD k #[]).getD 0 default) →
    Pi2.Sound.levelsOf (answersOf (T.take t)) k level = some ls ∧ ∀ i < 2 ^ k, Known T t (level.getD i default)
  | 0, level, ls, e, hk => by
    simp only [Pi2.Sound.levelsOf, Option.some.injEq] at e
    subst e
    refine ⟨rfl, fun i hi ↦ ?_⟩
    simp only [pow_zero, Nat.lt_one_iff] at hi
    subst hi
    simpa using hk
  | k + 1, level, ls, e, hk => by
    simp only [Pi2.Sound.levelsOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
    obtain ⟨ps, hps, rest, hrest, e⟩ := e
    obtain rfl : level :: rest = ls := Option.some.inj e
    rw [getD_toArray_cons] at hk
    obtain ⟨hrest', hkn⟩ := levelsOf_known k ps.toArray rest hrest hk
    have hl := mapM_length hps
    simp only [List.length_range] at hl
    have hmem : ∀ b ∈ ps, Known T t b := fun b hb ↦ by
      obtain ⟨i, hi, rfl⟩ := getD_toArray_mem hb default
      have := hkn i (hl ▸ hi)
      simpa using this
    have f := (Pi2.Sound.mapM_option_some_iff _ _ _).mp hps
    have hps' := (Pi2.Sound.mapM_option_some_iff (fun j ↦ answersOf (T.take t)
      (LeanPcs.digestBytes (level.getD (2 * j) default) ++ LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++
        [LeanPcs.shakeTag])) _ _).mpr (forall₂_imp_mem f fun _ b hb hab ↦ hmem b hb _ hab)
    refine ⟨?_, fun i hi ↦ ?_⟩
    · simp only [Pi2.Sound.levelsOf, Option.bind_eq_bind, hps', Option.bind_some, hrest']
      rfl
    · obtain ⟨j, hij⟩ : ∃ j, i = 2 * j ∨ i = 2 * j + 1 := by
        obtain ⟨j, h | h⟩ := Nat.even_or_odd' i
        · exact ⟨j, Or.inl h⟩
        · exact ⟨j, Or.inr h⟩
      have hj : j < 2 ^ k := by rw [pow_succ] at hi; omega
      have a := List.forall₂_iff_get.mp ((Pi2.Sound.mapM_option_some_iff _ _ _).mp hps')
      have g := a.2 j (by simpa using hj) (by rw [hl]; exact hj)
      simp only [List.get_eq_getElem, List.getElem_range] at g
      intro z hz
      refine PcsUse.chunk_known hT ht hz (y := LeanPcs.digestBytes (level.getD (2 * j) default) ++
        LeanPcs.digestBytes (level.getD (2 * j + 1) default) ++ [LeanPcs.shakeTag]) (by rw [g]; simp) ?_
      simp only [chunk40, merkle_digestBytes, List.append_assoc]
      rcases hij with rfl | rfl
      · left
        rw [List.drop_zero, List.take_left' (digestBytes_len _)]
      · right
        rw [List.drop_left' (digestBytes_len _), List.take_left' (digestBytes_len _)]

/-- **A tree under a known root is read off the answers there.** -/
theorem rootOf_known {h : ℕ} {word : Word} {r : Digest320} (hr : Pi2.Sound.rootOf (answersOf T) h word = some r)
    (hk : Known T t r) : Pi2.Sound.rootOf (answersOf (T.take t)) h word = some r := by
  simp only [Pi2.Sound.rootOf, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
  obtain ⟨ls, hls, lv, hlv, e⟩ := hr
  have e' := Option.some.inj e
  rw [← e'] at hk
  obtain ⟨hlv', hkn⟩ := levelsOf_known hT ht h _ _ hlv hk
  have hl := mapM_length hls
  simp only [List.length_range] at hl
  have hmem : ∀ b ∈ ls, Known T t b := fun b hb ↦ by
    obtain ⟨i, hi, rfl⟩ := getD_toArray_mem hb default
    have := hkn i (hl ▸ hi)
    simpa using this
  have hls' := (Pi2.Sound.mapM_option_some_iff (fun x ↦ answersOf (T.take t)
    (Pi2.Sound.leafBytes word x ++ [LeanPcs.shakeTag])) _ _).mpr
    (forall₂_imp_mem ((Pi2.Sound.mapM_option_some_iff _ _ _).mp hls) fun _ b hb hab ↦ hmem b hb _ hab)
  simp only [Pi2.Sound.rootOf, Option.bind_eq_bind, hls', Option.bind_some, hlv']
  exact e

end Stable

/-- **A root named at byte `152` of a message known at a prefix is known there.** -/
theorem named_known {T : PermutationTranscript} (hT : ¬ FreshBad stableBad T) (hN : ¬ FreshBad namedBad T) {t : ℕ}
    (ht : t ≤ T.length) {y : Bytes} {d : Digest320} (hy : answersOf (T.take t) y ≠ none)
    (hc : chunk40 152 y = Compile.Merkle.digestBytes d) : Known T t d := by
  intro z hx
  rcases hxt : answersOf (T.take t) (z ++ [LeanPcs.shakeTag]) with _ | d'
  · exfalso
    obtain ⟨k, htk, hk, hnone, hsome⟩ := PcsUse.exists_birth ht hxt (by rw [hx]; simp)
    obtain ⟨d'', hd''⟩ := Option.ne_none_iff_exists'.mp hsome
    have hd : d'' = d := Option.some.inj ((PcsUse.answersOf_take_end hT hd'').symm.trans hx)
    subst hd
    obtain ⟨e, he⟩ := Option.ne_none_iff_exists'.mp hy
    exact hN ⟨k, hk, _, d'', hd'', Or.inl ⟨hnone, ⟨(y, e),
      PcsUse.lookupEval_mem (PcsUse.answersOf_take_le hT he k htk), hc⟩⟩⟩
  · rw [← Option.some.inj ((PcsUse.answersOf_take_end hT hxt).symm.trans hx)]

open Classical in
/-- **The named roots' bad set**: one digest for each evaluation before. -/
theorem card_namedBad_le (L : PcsUse.Evals) (m : Bytes) : (Finset.univ.filter (namedBad L m)).card ≤ L.length := by
  have hsub : Finset.univ.filter (namedBad L m) ⊆
      (L.map fun p ↦ LeanPcs.digestOfBytes (chunk40 152 p.1)).toFinset :=
    fun d hd ↦ by
      obtain ⟨p, hp, hc⟩ := (Finset.mem_filter.mp hd).2
      refine List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, ?_⟩)
      rw [hc, merkle_digestBytes, LeanPcs.digestOfBytes_digestBytes]
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

end Recursion.Complete

/-- info: 'Recursion.Complete.rootOf_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.rootOf_known

/-- info: 'Recursion.Complete.shakeInj_take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.shakeInj_take

/-- info: 'Recursion.Complete.named_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.named_known

end
