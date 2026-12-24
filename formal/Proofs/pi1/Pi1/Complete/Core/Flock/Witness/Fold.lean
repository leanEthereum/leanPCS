-- New here: folds of writes, read back.
module

public import Mathlib.Data.List.Basic

/-!
# Folds of writes

A fold whose step at `i` changes only the words `W i` (and keeps the size) leaves every other word
(`fold_other`); a word written by exactly one step `s` (whatever the array, the same value) reads that value after
the fold (`fold_hit`). A fold of pairs whose components step independently is the pair of the folds (`foldl_pair`).
-/

@[expose] public section

namespace Pi1.Complete.FlockWitness

variable {α : Type}

/-- **Words no step writes are kept.** -/
theorem fold_other (step : Array α → ℕ → Array α) (W : ℕ → ℕ → Prop) (w : ℕ)
    (hstep : ∀ z i, ¬ W i w → (step z i)[w]? = z[w]?) :
    ∀ (L : List ℕ) (z : Array α), (∀ i ∈ L, ¬ W i w) → (L.foldl step z)[w]? = z[w]?
  | [], _, _ => rfl
  | i :: L, z, h => by
    rw [List.foldl_cons, fold_other step W w hstep L _ (fun k hk ↦ h k (List.mem_cons_of_mem _ hk)),
      hstep z i (h i List.mem_cons_self)]

theorem fold_size (step : Array α → ℕ → Array α) (hsize : ∀ z i, (step z i).size = z.size) :
    ∀ (L : List ℕ) (z : Array α), (L.foldl step z).size = z.size
  | [], _ => rfl
  | i :: L, z => by rw [List.foldl_cons, fold_size step hsize L, hsize]

/-- **A word only step `s` writes reads its value.** -/
theorem fold_hit (step : Array α → ℕ → Array α) (W : ℕ → ℕ → Prop) (w n : ℕ)
    (hsize : ∀ z i, (step z i).size = z.size) (hstep : ∀ z i, ¬ W i w → (step z i)[w]? = z[w]?)
    (s : ℕ) (v : α) (hv : ∀ z : Array α, z.size = n → (step z s)[w]? = some v) :
    ∀ (L : List ℕ) (z : Array α), z.size = n → s ∈ L → (∀ i ∈ L, W i w → i = s) →
      (L.foldl step z)[w]? = some v
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | i :: L, z, hz, hs, hW => by
    rw [List.foldl_cons]
    by_cases hsL : s ∈ L
    · exact fold_hit step W w n hsize hstep s v hv L _ (by rw [hsize, hz]) hsL
        (fun k hk ↦ hW k (List.mem_cons_of_mem _ hk))
    · have his : i = s := by
        rcases List.mem_cons.mp hs with h | h
        · exact h.symm
        · exact absurd h hsL
      subst his
      rw [fold_other step W w hstep L _ (fun k hk hWk ↦ hsL (hW k (List.mem_cons_of_mem _ hk) hWk ▸ hk)),
        hv z hz]

/-- **A fold of independent pairs** is the pair of the folds. -/
theorem foldl_pair {β γ δ : Type} (f : β → δ → β) (g : γ → δ → γ) :
    ∀ (L : List δ) (b : β) (c : γ),
      L.foldl (fun (p : β × γ) i ↦ (f p.1 i, g p.2 i)) (b, c) = (L.foldl f b, L.foldl g c)
  | [], _, _ => rfl
  | i :: L, b, c => by rw [List.foldl_cons, List.foldl_cons, List.foldl_cons, foldl_pair f g L]

/-- A write elsewhere keeps a word. -/
theorem set!_other (z : Array α) {i w : ℕ} (x : α) (h : i ≠ w) : (z.set! i x)[w]? = z[w]? := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne h]

/-- A write in bounds is read back. -/
theorem set!_self (z : Array α) {w : ℕ} (x : α) (h : w < z.size) : (z.set! w x)[w]? = some x := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_self_of_lt h]

theorem size_set! (z : Array α) (i : ℕ) (x : α) : (z.set! i x).size = z.size := by
  simp [Array.set!_eq_setIfInBounds]

end Pi1.Complete.FlockWitness

end

/-- info: 'Pi1.Complete.FlockWitness.fold_hit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.FlockWitness.fold_hit
