module

public import Pi2.Complete.Iface

/-!
# Inverses at once

`Spec.Pi2.batchInverse` (Montgomery's trick) gives the elementwise inverses when no entry is zero.
-/

@[expose] public section

namespace Pi2.Complete.Alg

open Finset LeanVM.Parameters Spec Spec.Pi2

theorem prod_take (l : List K) : ∀ j ≤ l.length, (l.take j).prod = ∏ i ∈ range j, l.getD i 0
  | 0, _ => by simp
  | j + 1, hj => by
    rw [List.take_add_one, List.prod_append, prod_take l j (by omega), prod_range_succ,
      List.getElem?_eq_getElem (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j < l.length by omega)]

/-- **The prefix products' fold.** -/
theorem prefix_fold : ∀ (l : List K) (P : Array K) (a : K),
    (l.foldl (fun (r : Array K × K) x ↦ (r.1.push r.2, r.2 * x)) (P, a)).1.size = P.size + l.length ∧
    (∀ i < P.size, (l.foldl (fun (r : Array K × K) x ↦ (r.1.push r.2, r.2 * x)) (P, a)).1.getD i 0 = P.getD i 0) ∧
    (∀ i < l.length,
      (l.foldl (fun (r : Array K × K) x ↦ (r.1.push r.2, r.2 * x)) (P, a)).1.getD (P.size + i) 0 =
        a * (l.take i).prod) ∧
    (l.foldl (fun (r : Array K × K) x ↦ (r.1.push r.2, r.2 * x)) (P, a)).2 = a * l.prod
  | [], P, a => by simp
  | x :: l, P, a => by
    obtain ⟨h1, h2, h3, h4⟩ := prefix_fold l (P.push a) (a * x)
    rw [List.foldl_cons]
    refine ⟨by rw [h1]; simp; omega, fun i hi ↦ ?_, fun i hi ↦ ?_, by rw [h4]; simp [mul_assoc]⟩
    · rw [h2 i (by simp; omega)]
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hi, hi]
    · cases i with
      | zero =>
        rw [h2 _ (by simp), Nat.add_zero]
        simp [Array.getD_eq_getD_getElem?]
      | succ i =>
        rw [show P.size + (i + 1) = (P.push a).size + i by simp; omega, h3 i (by simp at hi; omega)]
        simp [mul_assoc]

/-- **The inverses' fold**, from the top index down. -/
theorem suffix_fold (x : Nat → K) {n : Nat} (pre : Array K) (hpre : ∀ j < n, pre.getD j 0 = ∏ i ∈ range j, x i)
    (hne : ∀ j < n, x j ≠ 0) : ∀ k ≤ n, ∀ out : Array K, out.size = n →
    (∀ i < k, ((List.range k).reverse.foldl (fun (b : K × Array K) a ↦ (b.1 * x a, b.2.set! a (b.1 * pre.getD a 0)))
      ((∏ i ∈ range k, x i)⁻¹, out)).2.getD i 0 = (x i)⁻¹) ∧
    (∀ i, k ≤ i → ((List.range k).reverse.foldl (fun (b : K × Array K) a ↦ (b.1 * x a, b.2.set! a (b.1 * pre.getD a 0)))
      ((∏ i ∈ range k, x i)⁻¹, out)).2.getD i 0 = out.getD i 0)
  | 0, _, out, _ => ⟨fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ rfl⟩
  | k + 1, hk, out, hout => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    have hxk := hne k (by omega)
    have hP : (∏ i ∈ range k, x i) ≠ 0 := prod_ne_zero_iff.mpr fun i hi ↦ hne i (by have := mem_range.mp hi; omega)
    have e1 : (∏ i ∈ range (k + 1), x i)⁻¹ * x k = (∏ i ∈ range k, x i)⁻¹ := by
      rw [prod_range_succ]; field_simp
    have e2 : (∏ i ∈ range (k + 1), x i)⁻¹ * pre.getD k 0 = (x k)⁻¹ := by
      rw [hpre k (by omega), prod_range_succ]; field_simp
    simp only [e1, e2]
    have hs : (out.set! k (x k)⁻¹).size = n := by rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds, hout]
    obtain ⟨ih1, ih2⟩ := suffix_fold x pre hpre hne k (by omega) _ hs
    refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rcases Nat.lt_or_ge i k with h | h
      · exact ih1 i h
      · obtain rfl : i = k := by omega
        rw [ih2 i le_rfl, Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?,
          Array.getElem?_setIfInBounds_self_of_lt (by omega)]
        rfl
    · rw [ih2 i (by omega), Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?,
        Array.getElem?_setIfInBounds_ne (by omega)]

/-- With no zero entry, `batchInverse` gives each entry's inverse. -/
theorem batchInverse_getD (xs : Array K) (hne : ∀ i < xs.size, xs.getD i 0 ≠ 0) {p : Nat} (hp : p < xs.size) :
    (batchInverse xs).getD p 0 = (xs.getD p 0)⁻¹ := by
  unfold batchInverse
  simp only [Id.run, Array.forIn_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, pure_bind]
  obtain ⟨hs, -, h3, h4⟩ := prefix_fold xs.toList (Array.emptyWithCapacity xs.size) 1
  have he : (Array.emptyWithCapacity xs.size : Array K).size = 0 := rfl
  rw [Array.foldl_toList] at hs h3 h4
  have hpre : ∀ j < xs.size, (Array.foldl (fun (b : Array K × K) a ↦ (b.1.push b.2, b.2 * a))
      (Array.emptyWithCapacity xs.size, 1) xs).1.getD j 0 = ∏ i ∈ range j, xs.getD i 0 := by
    intro j hj
    have := h3 j (by simpa using hj)
    simp only [he, zero_add, one_mul] at this
    rw [this, prod_take _ j (by simpa using hj.le)]
    refine prod_congr rfl fun i _ ↦ ?_
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have htot : (Array.foldl (fun (b : Array K × K) a ↦ (b.1.push b.2, b.2 * a))
      (Array.emptyWithCapacity xs.size, 1) xs).2 = ∏ i ∈ range xs.size, xs.getD i 0 := by
    have ht := prod_take xs.toList xs.size (by simp)
    rw [List.take_of_length_le (by simp)] at ht
    rw [h4, one_mul, ht]
    refine prod_congr rfl fun i _ ↦ ?_
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  rw [htot]
  exact (suffix_fold (fun i ↦ xs.getD i 0) _ hpre hne xs.size le_rfl _ (by simp)).1 p hp

end Pi2.Complete.Alg

/-- info: 'Pi2.Complete.Alg.batchInverse_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.Alg.batchInverse_getD

end
