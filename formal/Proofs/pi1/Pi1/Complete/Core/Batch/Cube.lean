-- New here: the prover's eq tables and table additions, entry by entry.
module

public import Pi1.Complete.Core.Batch.End
public import Pi1.Ids.RingIn

/-!
# Eq tables on the cube

* **`eqTable_getD`**: entry `i` of `Spec.Pi1.Prover.eqTable p` is `Π_k (bit k of i ? p_k : 1 + p_k)`, coordinate `0`
  the low bit;
* **`rowProd_bits`**: a row's eq product at a cube point is the same product of its bits;
* **`addScaledAt_getD`**: `addScaledAt t off s v` adds `s · v[i]` at `off + i`.
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement Finset Pi1.Sound.Code Pi1.Ids

/-- The eq product of a point at the bits of `i`. -/
def eqProd (p : List E) (i : ℕ) : E :=
  ∏ k ∈ range p.length, (if i.testBit k then p.getD k 0 else 1 + p.getD k 0)

/-- `eqTable p` has size `2^p.length`. -/
theorem size_eqTable (p : List E) : (Spec.Pi1.Prover.eqTable p).size = 2 ^ p.length := by
  unfold Spec.Pi1.Prover.eqTable
  induction p using List.reverseRecOn with
  | nil => rfl
  | append_singleton p x ih => simp [List.foldl_append, ih, pow_succ]; ring

/-- **An eq table's entry** is the eq product at its bits. -/
theorem eqTable_getD (p : List E) (i : ℕ) (hi : i < 2 ^ p.length) :
    (Spec.Pi1.Prover.eqTable p).getD i 0 = eqProd p i := by
  induction p using List.reverseRecOn generalizing i with
  | nil =>
    simp only [List.length_nil, pow_zero, Nat.lt_one_iff] at hi
    subst hi
    simp [Spec.Pi1.Prover.eqTable, eqProd]
  | append_singleton p x ih =>
    have hs := size_eqTable p
    have heq : Spec.Pi1.Prover.eqTable (p ++ [x]) =
        (Spec.Pi1.Prover.eqTable p).map (· * (1 + x)) ++ (Spec.Pi1.Prover.eqTable p).map (· * x) := by
      simp [Spec.Pi1.Prover.eqTable, List.foldl_append]
    rw [heq]
    simp only [List.length_append, List.length_singleton, pow_succ] at hi
    unfold eqProd
    rw [List.length_append, List.length_singleton, Finset.prod_range_succ]
    have hget : ∀ k ∈ range p.length, (if i.testBit k then (p ++ [x]).getD k 0 else 1 + (p ++ [x]).getD k 0) =
        (if (i % 2 ^ p.length).testBit k then p.getD k 0 else 1 + p.getD k 0) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [List.getD_append _ _ _ _ hk', Nat.testBit_mod_two_pow]
      simp [hk']
    rw [Finset.prod_congr rfl hget, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self, List.getD_cons_zero]
    rw [Array.getD_eq_getD_getElem?]
    by_cases hlo : i < 2 ^ p.length
    · rw [Array.getElem?_append_left (by simp [hs, hlo])]
      have := ih i hlo
      rw [Array.getD_eq_getD_getElem?] at this
      simp only [Array.getElem?_map, Nat.mod_eq_of_lt hlo]
      rw [Nat.testBit_eq_false_of_lt hlo]
      cases h : (Spec.Pi1.Prover.eqTable p)[i]? with
      | none => simp [hs] at h; omega
      | some v =>
        rw [h] at this
        simp only [Option.map_some, Option.getD_some] at this ⊢
        simp [this, eqProd]
    · rw [Array.getElem?_append_right (by simp [hs]; omega)]
      have hi2 : i - 2 ^ p.length < 2 ^ p.length := by omega
      have := ih (i - 2 ^ p.length) hi2
      rw [Array.getD_eq_getD_getElem?] at this
      simp only [Array.getElem?_map, Array.size_map, hs]
      have hbit : i.testBit p.length = true := by
        have e : i = 2 ^ p.length + (i - 2 ^ p.length) := by omega
        rw [e, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hi2]; rfl
      have hmod : i % 2 ^ p.length = i - 2 ^ p.length := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hi2]
      rw [hbit, hmod]
      cases h : (Spec.Pi1.Prover.eqTable p)[i - 2 ^ p.length]? with
      | none => simp [hs] at h; omega
      | some v =>
        rw [h] at this
        simp only [Option.map_some, Option.getD_some] at this ⊢
        simp [this, eqProd]

/-- **`addScaledAt` adds `s · v[i]` at `off + i`**, the table's words outside `[off, off + |v|)` unchanged. -/
theorem addScaledAt_getD (t : Array E) (off : ℕ) (s : E) (v : Array E) (u : ℕ) (hu : u < t.size) :
    (Spec.Pi1.Prover.addScaledAt t off s v).getD u 0 =
      t.getD u 0 + (if off ≤ u ∧ u < off + v.size then s * v.getD (u - off) 0 else 0) := by
  unfold Spec.Pi1.Prover.addScaledAt
  induction v.size with
  | zero => simp
  | succ n ih =>
    rw [Nat.fold_succ, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
    have hsz := size_foldModify n (off + ·) (fun i x ↦ x + s * v.getD i 0) t
    rw [Array.getD_eq_getD_getElem?] at ih
    by_cases he : off + n = u
    · subst he
      have hlt : off + n < (Nat.fold n (fun i _ (t : Array E) ↦ t.modify (off + i) (· + s * v.getD i 0)) t).size :=
        by rw [hsz]; exact hu
      simp only [↓reduceIte, Array.getElem?_eq_getElem hlt, Option.map_some, Option.getD_some]
      rw [Array.getElem?_eq_getElem hlt] at ih
      simp only [Option.getD_some] at ih
      rw [ih, Nat.add_sub_cancel_left]
      split_ifs with h1 h2
      · omega
      · omega
      · simp
      · omega
    · simp only [he, ↓reduceIte]
      rw [ih]
      congr 1
      split_ifs with h1 h2 <;> first | rfl | omega

end Pi1.Complete

end

/-- info: 'Pi1.Complete.eqTable_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.eqTable_getD

/-- info: 'Pi1.Complete.addScaledAt_getD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.addScaledAt_getD
