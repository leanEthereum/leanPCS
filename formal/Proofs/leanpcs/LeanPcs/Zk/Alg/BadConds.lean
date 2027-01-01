module

public import LeanPcs.Zk.Alg.Conds
public import LeanPcs.Zk.Alg.Interp
public import LeanPcs.Zk.Alg.Sep

/-!
# The conditions of the cancelling mask outside the bad challenges

For data in the layout, a point that hides the data and challenges with no coordinate in `K`, the
conditions of the cancelling mask (`Conds`) hold unless the challenges are bad (`Bad`).
-/

open LeanPCS

@[expose] public section

open Spec.LeanPcs Spec.LeanPcs.Zk

namespace LeanPcs.Zk

open Spec.Field LeanPcs.Protocol.Whir LeanPcs.ZkAlg LeanPcs.Field

/-! ## Helpers -/

private theorem one_mem_range : (1 : E) ∈ Set.range (algebraMap K E) := ⟨1, map_one _⟩

private theorem getD_eq {l : List E} {i : ℕ} (h : i < l.length) : l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem getD_mem {l : List E} {i : ℕ} (h : i < l.length) : l.getD i 0 ∈ l := by
  rw [getD_eq h]
  exact List.getElem_mem h

/-- A list with two elements that satisfy `q` has two positions that do. -/
private theorem exists_two_pos {L : List E} {q : E → Bool} (h : 2 ≤ (L.filter q).length) :
    ∃ i j : ℕ, ∃ (hi : i < L.length) (hj : j < L.length), i ≠ j ∧ q L[i] = true ∧
      q L[j] = true := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : q x = true
    · rw [List.filter_cons_of_pos hx, List.length_cons] at h
      have h1 : 0 < (L.filter q).length := by omega
      obtain ⟨y, hy⟩ := List.exists_mem_of_length_pos h1
      rw [List.mem_filter] at hy
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hy.1
      exact ⟨0, j + 1, by simp, by simp [hj], by omega, hx, hy.2⟩
    · rw [List.filter_cons_of_neg hx] at h
      obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := ih h
      exact ⟨i + 1, j + 1, by simp [hi], by simp [hj], by omega, hqi, hqj⟩

/-- A point that hides the data has two distinct cell coordinates outside `K`. -/
theorem exists_two_notK {e : ℕ} (p : Vector E (e + 5)) (hp : hides p = true) :
    ∃ b₁ b₂ : Fin e, b₁ ≠ b₂ ∧ p.toList.getD b₁ 0 ∉ Set.range (algebraMap K E) ∧
      p.toList.getD b₂ 0 ∉ Set.range (algebraMap K E) := by
  have h : 2 ≤ ((p.toList.take e).filter fun x ↦ !inK x).length := by
    simpa [hides] using hp
  obtain ⟨i, j, hi, hj, hij, hqi, hqj⟩ := exists_two_pos h
  have hlen : (p.toList.take e).length = e := by simp
  have key : ∀ (k : ℕ) (hk : k < (p.toList.take e).length),
      (!inK (p.toList.take e)[k]) = true → p.toList.getD k 0 ∉ Set.range (algebraMap K E) := by
    intro k hk hq
    have hk' : k < p.toList.length := by simp at hk ⊢; omega
    rw [getD_eq hk']
    refine notMem_range_of_inK_eq_false ?_
    simpa [List.getElem_take] using hq
  refine ⟨⟨i, by omega⟩, ⟨j, by omega⟩, fun h ↦ hij (by simpa using h), key i hi hqi, key j hj hqj⟩

/-- A cube point of `6` bits whose last bit is clear is below `32`. -/
private theorem bitsToNat_lt_32 (u : Fin 6 → Bool) (hu : u 5 = false) : bitsToNat u < 32 := by
  simp only [bitsToNat, Fin.sum_univ_six, hu]
  have := Bool.toNat_le (u 0)
  have := Bool.toNat_le (u 1)
  have := Bool.toNat_le (u 2)
  have := Bool.toNat_le (u 3)
  have := Bool.toNat_le (u 4)
  simp
  omega

/-- The weights `eq(α, ·)` of the lanes below `47` span `E` over `K`: the lanes whose last bit is
clear are below `32`, and their weights are `1 - α_5` times those of the first five coordinates,
two of which are outside `K`. -/
private theorem blockSpan_aux (α : Fin 6 → E) (h0 : α 0 ∉ Set.range (algebraMap K E))
    (h1 : α 1 ∉ Set.range (algebraMap K E)) (h5 : α 5 ≠ 1) :
    ∀ x : E, ∃ lam : (Fin 6 → Bool) → K, (∀ u, 47 ≤ bitsToNat u → lam u = 0) ∧
      ∑ u, algebraMap K E (lam u) * cubeEq α u = x := by
  classical
  intro x
  have h5' : (1 : E) - α 5 ≠ 0 := sub_ne_zero.2 (Ne.symm h5)
  obtain ⟨V, hV⟩ := mleK_surjective_of_two (fun b : Fin 5 ↦ α (Fin.castAdd 1 b))
    (b₁ := 0) (b₂ := 1) (by decide) h0 h1 (x / (1 - α 5))
  simp only at hV
  refine ⟨fun u ↦ if u (Fin.natAdd 5 (0 : Fin 1)) = false then V (fun b ↦ u (Fin.castAdd 1 b))
    else 0, fun u hu ↦ ?_, ?_⟩
  · have : u (Fin.natAdd 5 (0 : Fin 1)) ≠ false := fun h ↦ by
      have := bitsToNat_lt_32 u h
      omega
    dsimp only
    split_ifs with h
    · exact absurd h this
    · rfl
  · have hα : α = Fin.append (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ α 5) := by
      funext b; fin_cases b <;> rfl
    rw [show (∑ u : Fin 6 → Bool, _) = ∑ u : Fin (5 + 1) → Bool,
        algebraMap K E (if u (Fin.natAdd 5 (0 : Fin 1)) = false then
          V (fun b ↦ u (Fin.castAdd 1 b)) else 0) *
          cubeEq (Fin.append (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) (fun _ : Fin 1 ↦ α 5)) u by
      rw [← hα]]
    rw [sum_cube_append]
    simp only [Fin.append_right, Fin.append_left, cubeEq_append]
    rw [Finset.sum_eq_single (fun _ ↦ false) (fun y _ hy ↦ ?_) (by simp)]
    · simp only [↓reduceIte]
      have hq : cubeEq (fun _ : Fin 1 ↦ α 5) (fun _ ↦ false) = 1 - α 5 := by simp [cubeEq]
      rw [hq]
      simp_rw [← mul_assoc]
      rw [← Finset.sum_mul]
      rw [show (∑ x : Fin 5 → Bool, algebraMap K E (V x) *
        cubeEq (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) x) =
        mleK V (fun b : Fin 5 ↦ α (Fin.castAdd 1 b)) from rfl, hV]
      exact div_mul_cancel₀ _ h5'
    · have hy0 : y 0 = true := by
        by_contra h
        exact hy (funext fun i ↦ by rw [Subsingleton.elim i 0]; simpa using h)
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      simp [hy0]

/-- **The conditions of the cancelling mask hold outside the bad challenges**: for a point that
hides the data, fold challenges of level `0` with no coordinate in `K`, and query positions that
give fewer than `2^lowBits` points. -/
theorem conds_of_not_bad {e : ℕ} (he : 11 ≤ e) (he' : e + 7 ≤ 64) (p : Vector E (e + 5))
    (hp : hides p = true) (αs : List E) (hα : αs.length = 6) (hαK : ∀ x ∈ αs, inK x = false)
    (Q : List ℕ) (hQ : Q.length + 2 ≤ 2 ^ lowBits) (hbad : ¬ Bad p αs) :
    Conds (fun b : Fin 6 ↦ αs.getD b 0) (rowPoints Q)
      (fun k : Fin (e + 5) ↦ p.toList.getD k 0) := by
  have hαK' : ∀ b : Fin 6, αs.getD b 0 ∉ Set.range (algebraMap K E) := fun b ↦
    notMem_range_of_inK_eq_false (hαK _ (getD_mem (by have := b.2; omega)))
  unfold Bad at hbad
  simp only [not_exists] at hbad
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine interp_of_card (by omega) (Q.toFinset.image K.ofBits) ?_ (rowPoints Q) ?_
    · calc _ ≤ Q.toFinset.card := Finset.card_image_le
        _ ≤ Q.length := List.toFinset_card_le Q
        _ ≤ 2 ^ lowBits := by omega
        _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by simp only [lowBits]; omega)
    · rintro y ⟨q, hq, rfl⟩
      simpa using ⟨q, hq, rfl⟩
  · exact mleK_surjective_of_two _ (b₁ := 0) (b₂ := 1) (by decide) (hαK' (Fin.succ 0))
      (hαK' (Fin.succ 1))
  · obtain ⟨b₁, b₂, hb, h₁, h₂⟩ := exists_two_notK p hp
    exact mleK_surjective_of_two _ hb h₁ h₂
  · have h := linearIndependent_linePts (D := 5) (by norm_num)
      (pB fun k : Fin (e + 5) ↦ p.toList.getD k 0)
      (αB fun b : Fin 6 ↦ αs.getD b 0) (fun b ↦ hαK' b.succ) hbad
    convert h using 1
    funext i
    rcases i with i | t <;> rfl
  · intro h
    apply hαK' 0
    rw [h]
    exact ⟨0, map_zero _⟩
  · exact fun b h ↦ hbad b ⟨0, h⟩
  · refine blockSpan_aux _ (hαK' 0) (hαK' 1) fun h ↦ hαK' 5 ?_
    rw [h]
    exact one_mem_range

end LeanPcs.Zk

end
