-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Ball.Fips

/-!
# FIPS 204's loop as one scan of the bytes

FIPS 204's SampleInBall picks its `j`s first and updates `c` with them (`fipsLoop_eq`: `fipsLoop` is `applyPicks` of
`picks`). The picks are what the circuit's selection accepts: one pass over the bytes accepting `b` iff
`196 + a < 256` and `b ≤ 196 + a`, `a` the number accepted so far (`scanStep`). `scan_picks`: when the loop finishes
within the bytes the scan accepts exactly its picks, otherwise fewer than 60 bytes. Each pick `j_t ≤ 196 + t`
(`picks_le`) and there are as many as iterations (`picks_length`).
-/

@[expose] public section

namespace Mldsa.Ball

/-- The loop's `j`s, `n` iterations from `i` on the bytes `bs`. -/
def picks : Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _ => some []
  | n + 1, i, bs =>
    match nextJ i bs with
    | none => none
    | some (j, bs') => (picks n (i + 1) bs').map (j :: ·)

/-- The loop's updates of `c` by given `j`s from `i` on. -/
def applyPicks (s : Nat → Bool) : Nat → (Nat → Int) → List Nat → (Nat → Int)
  | _, c, [] => c
  | i, c, j :: js => applyPicks s (i + 1) (fipsStep s i c j) js

/-- The selection's scan: accept `b` iff `196 + a < 256` and `b ≤ 196 + a`, `a` the bytes accepted so far. -/
def scanStep (acc : List Nat) (b : Nat) : List Nat :=
  if 196 + acc.length < 256 ∧ b ≤ 196 + acc.length then acc ++ [b] else acc

/-- A scan step accepts at most one byte. -/
theorem scanStep_length (acc : List Nat) (b : Nat) : (scanStep acc b).length ≤ acc.length + 1 := by
  unfold scanStep
  split
  · simp only [List.length_append, List.length_singleton, le_refl]
  · exact Nat.le_succ _

/-- FIPS's loop picks its `j`s, then updates `c`. -/
theorem fipsLoop_eq (s : Nat → Bool) (n i : Nat) (c : Nat → Int) (bs : List Nat) :
    fipsLoop s n i c bs = (picks n i bs).map (applyPicks s i c) := by
  induction n generalizing i c bs with
  | zero => rfl
  | succ n ih =>
    simp only [fipsLoop, picks]
    cases nextJ i bs with
    | none => rfl
    | some p =>
      obtain ⟨j, bs'⟩ := p
      simp only [ih, Option.map_map]
      rfl

/-- There are as many picks as iterations. -/
theorem picks_length {n i : Nat} {bs js : List Nat} (h : picks n i bs = some js) : js.length = n := by
  induction n generalizing i bs js with
  | zero => simp only [picks, Option.some.injEq] at h; subst h; rfl
  | succ n ih =>
    simp only [picks] at h
    split at h
    · cases h
    · obtain ⟨js', h', rfl⟩ := Option.map_eq_some_iff.mp h
      simp only [List.length_cons, ih h']

/-- The scan's `j` is at most `i`. -/
theorem nextJ_le {i : Nat} {bs bs' : List Nat} {j : Nat} (h : nextJ i bs = some (j, bs')) : j ≤ i := by
  induction bs with
  | nil => cases h
  | cons b bs ih =>
    simp only [nextJ] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      omega
    · exact ih h

/-- The `t`-th pick is at most `i + t`. -/
theorem picks_le {n i : Nat} {bs js : List Nat} (h : picks n i bs = some js) :
    ∀ t (ht : t < js.length), js[t] ≤ i + t := by
  induction n generalizing i bs js with
  | zero => simp only [picks, Option.some.injEq] at h; subst h; intro t ht; cases ht
  | succ n ih =>
    simp only [picks] at h
    split at h
    · cases h
    · rename_i j bs' hj
      obtain ⟨js', h', rfl⟩ := Option.map_eq_some_iff.mp h
      intro t ht
      cases t with
      | zero => simpa only [List.getElem_cons_zero, Nat.add_zero] using nextJ_le hj
      | succ t =>
        have := ih h' t (by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using ht)
        simp only [List.getElem_cons_succ]
        omega

/-- Past 60 accepted bytes the scan accepts nothing. -/
theorem foldl_scanStep_full (acc bs : List Nat) (h : 60 ≤ acc.length) : bs.foldl scanStep acc = acc := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have : scanStep acc b = acc := by unfold scanStep; rw [ite_eq_right (by omega)]
    rw [List.foldl_cons, this, ih]

/-- Skipping a byte above `i` leaves the picks. -/
theorem picks_skip {n i b : Nat} {bs : List Nat} (hb : ¬ b ≤ i) : picks (n + 1) i (b :: bs) = picks (n + 1) i bs := by
  simp only [picks, nextJ, ite_eq_right hb]

/-- The scan accepts FIPS's picks when the loop finishes within the bytes, and fewer than 60 bytes otherwise. -/
theorem scan_picks (bs acc : List Nat) (n : Nat) (hn : acc.length + n = 60) :
    (∀ js, picks n (196 + acc.length) bs = some js → bs.foldl scanStep acc = acc ++ js) ∧
    (picks n (196 + acc.length) bs = none → (bs.foldl scanStep acc).length < 60) := by
  induction bs generalizing acc n with
  | nil =>
    cases n with
    | zero =>
      refine ⟨fun js h ↦ ?_, fun h ↦ (by cases h)⟩
      simp only [picks, Option.some.injEq] at h
      subst h
      simp only [List.foldl_nil, List.append_nil]
    | succ n =>
      refine ⟨fun js h ↦ (by cases h), fun _ ↦ ?_⟩
      simp only [List.foldl_nil]
      omega
  | cons b bs ih =>
    cases n with
    | zero =>
      refine ⟨fun js h ↦ ?_, fun h ↦ (by cases h)⟩
      simp only [picks, Option.some.injEq] at h
      subst h
      rw [List.foldl_cons, List.append_nil]
      have : scanStep acc b = acc := by unfold scanStep; rw [ite_eq_right (by omega)]
      rw [this, foldl_scanStep_full acc bs (by omega)]
    | succ n =>
      by_cases hb : b ≤ 196 + acc.length
      · have hs : scanStep acc b = acc ++ [b] := by unfold scanStep; rw [ite_eq_left ⟨by omega, hb⟩]
        have hp : picks (n + 1) (196 + acc.length) (b :: bs) =
            (picks n (196 + (acc ++ [b]).length) bs).map (b :: ·) := by
          simp only [picks, nextJ, ite_eq_left hb, List.length_append, List.length_singleton]
          rfl
        have ih' := ih (acc ++ [b]) n (by simp only [List.length_append, List.length_singleton]; omega)
        rw [List.foldl_cons, hs, hp]
        refine ⟨fun js h ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨js', h', rfl⟩ := Option.map_eq_some_iff.mp h
          rw [ih'.1 js' h', List.append_assoc, List.singleton_append]
        · exact ih'.2 (Option.map_eq_none_iff.mp h)
      · have hs : scanStep acc b = acc := by unfold scanStep; rw [ite_eq_right (by omega)]
        rw [List.foldl_cons, hs, picks_skip hb]
        exact ih acc (n + 1) hn

end Mldsa.Ball
