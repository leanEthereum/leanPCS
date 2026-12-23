-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-H).
import MerkleHide.Step

/-!
# Counting: a coordinate free in a set of answers

`card_fiber_mul_le`: in a set `F` closed under setting one coordinate to any value of `A`, each value of that
coordinate is taken by at most a `1/|A|` share of `F`. For the hybrid's answers, given the digests and the revealed
leaves' answers, an unrevealed leaf's answer `k < L` is free in `S`, its last answer free in the digest's fibre of
`out`: `card_ys_free`, `card_ys_last`.
-/

open OracleComp OracleSpec Common
open scoped ENNReal

namespace MerkleHide

/-- **A free coordinate takes each value on at most a `1/|A|` share.** -/
theorem card_fiber_mul_le {β κ : Type} [DecidableEq κ] (F : Finset β) (get : β → κ) (set : β → κ → β)
    (A : Finset κ) (hget : ∀ f ∈ F, get f ∈ A) (hset : ∀ f ∈ F, ∀ a ∈ A, set f a ∈ F)
    (hgs : ∀ f a, get (set f a) = a) (hss : ∀ f a, set (set f a) (get f) = f) (v : κ) :
    (F.filter (get · = v)).card * A.card ≤ F.card := by
  classical
  by_cases hv : v ∈ A
  · have hfib : ∀ a ∈ A, (F.filter (get · = a)).card = (F.filter (get · = v)).card := by
      intro a ha
      refine Finset.card_bij' (fun f _ ↦ set f v) (fun f _ ↦ set f a) ?_ ?_ ?_ ?_
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨hset f hf.1 v hv, hgs f v⟩
      · intro f hf
        rw [Finset.mem_filter] at hf ⊢
        exact ⟨hset f hf.1 a ha, hgs f a⟩
      · intro f hf
        rw [Finset.mem_filter] at hf
        have := hss f v
        rwa [hf.2] at this
      · intro f hf
        rw [Finset.mem_filter] at hf
        have := hss f a
        rwa [hf.2] at this
    calc (F.filter (get · = v)).card * A.card = ∑ a ∈ A, (F.filter (get · = a)).card := by
          rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul, mul_comm]
      _ = F.card := (Finset.card_eq_sum_card_fiberwise hget).symm
      _ ≤ F.card := le_rfl
  · have : F.filter (get · = v) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun f hf h ↦ hv (h ▸ hget f hf)
    simp [this]

variable {S Row Dg : Type} {N L : ℕ}

/-- Setting leaf `i`'s answer `k`. -/
def setY (ys : Ys N L S) (i : Fin N) (k : Fin (L + 1)) (a : S) : Ys N L S :=
  Function.update ys i (Function.update (ys i) k a)

theorem setY_get (ys : Ys N L S) (i : Fin N) (k : Fin (L + 1)) (a : S) : setY ys i k a i k = a := by
  simp [setY]

theorem setY_set (ys : Ys N L S) (i : Fin N) (k : Fin (L + 1)) (a : S) : setY (setY ys i k a) i k (ys i k) = ys := by
  funext j m
  by_cases hj : j = i
  · subst hj
    by_cases hm : m = k
    · subst hm; simp [setY]
    · simp [setY]
  · simp [setY, hj]

theorem setY_ne (ys : Ys N L S) (i : Fin N) (k : Fin (L + 1)) (a : S) (j : Fin N) (hj : j ≠ i) :
    setY ys i k a j = ys j := by
  simp [setY, hj]

theorem setY_ne' (ys : Ys N L S) (i : Fin N) (k : Fin (L + 1)) (a : S) (m : Fin (L + 1)) (hm : m ≠ k) :
    setY ys i k a i m = ys i m := by
  simp [setY, hm]

end MerkleHide
