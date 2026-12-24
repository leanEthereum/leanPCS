-- New here: the zerocheck's coset values are the skip polynomial at the coset's nodes.
module

public import Pi1.Complete.Core.Flock.Skip.Loop
public import Pi1.Complete.Core.Flock.Skip.InK
public import Pi1.Complete.Core.Flock.Term.Ring

/-!
# The coset values

**`cosetValues_getD`**: the prover's coset value `i` is the skip polynomial at `φ(8 + i)`, when the eq point's
first three coordinates lie in `K`. The loop's sums (`cvLoop_eq`) are read in `E` (`ofK_tableOf`, `productsOf_get`,
`ofK_lowOf`, `restOf_get`), the cube is cut in words of eight bytes (`sum_range_blocks`), the eq weight split
(`cubeEq_append`), and the words and bytes the loop skips contribute zero (`byteVal_zero`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.Skip

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Finset UniSound Polynomial

/-- A byte's value at a point whose weights are `L`: its bits' weights. -/
noncomputable def byteVal (L : Nat → E) (byte : Nat) : E := ∑ s ∈ range 8, if byte.testBit s then L s else 0

theorem byteVal_zero (L : Nat → E) : byteVal L 0 = 0 := by simp [byteVal]

theorem byteOf_zero (j : Nat) : byteOf 0 j = 0 := by simp [byteOf]

/-- The cube cut in words of eight bytes. -/
theorem sum_range_blocks (f : Nat → E) : ∀ M : Nat,
    ∑ x ∈ range (8 * M), f x = ∑ w ∈ range M, ∑ j ∈ range 8, f (j + 8 * w)
  | 0 => by simp
  | M + 1 => by
    rw [show 8 * (M + 1) = 8 * M + 8 by ring, Finset.sum_range_add, sum_range_blocks f M,
      Finset.sum_range_succ (fun w ↦ ∑ j ∈ range 8, f (j + 8 * w)) M]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by rw [add_comm]

/-- `hatP` at a coset node, at the cube point of byte `j` of word `w`. -/
theorem eval_hatP_coset (t : Array UInt64) (w j : Nat) (hj : j < 8) (z : E) :
    (hatP t (j + 8 * w)).eval z = byteVal (fun s ↦ (lagrange 8 z).getD s 0) (byteOf t[w]! j) := by
  rw [eval_hatP, byteVal]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bitE, show (j + 8 * w) / 8 = w by omega, show (j + 8 * w) % 8 = j by omega]
  split <;> simp

/-- **The prover's coset values are the skip polynomial at the coset's nodes.** -/
theorem cosetValues_getD (r : List E) (n : Nat) (hr : r.length = n) (h3 : 3 ≤ n)
    (hK : ∀ k, InK ((r.take 3).getD k 0)) (a b cz : Array UInt64) {i : Nat} (hi : i < 8) :
    (cosetValues n r a b cz).getD i 0 = (skP r n a b cz).eval (Spec.Pi1.phi (8 + i)) := by
  set L : Nat → E := fun s ↦ (lagrange 8 (Spec.Pi1.phi (8 + i))).getD s 0 with hL
  have htake : (r.take 3).length = 3 := by rw [List.length_take, hr]; omega
  have hdrop : (r.drop 3).length = n - 3 := by rw [List.length_drop, hr]
  rw [cosetValues_eq, cvLoop_eq, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
    Option.map_some, Option.getD_some]
  rw [skP, Polynomial.eval_finsetSum, show 2 ^ n = 8 * 2 ^ (n - 3) by
    rw [show (8 : Nat) = 2 ^ 3 from rfl, ← pow_add]; congr 1; omega, sum_range_blocks]
  refine Finset.sum_congr rfl fun w hw ↦ ?_
  have hw' : w < 2 ^ (r.drop 3).length := by rw [hdrop]; exact Finset.mem_range.mp hw
  have hcube : ∀ j < 8, cubeEq r n (j + 8 * w) = cubeEq (r.take 3) 3 j * cubeEq (r.drop 3) (n - 3) w := by
    intro j hj
    have h := FlockCore.cubeEq_append (r.take 3) (r.drop 3) htake (n - 3) (w := j) (by simpa using hj) w
    rw [List.take_append_drop, show 3 + (n - 3) = n by omega] at h
    exact h
  have hterm : ∀ j ∈ range 8, (Polynomial.C (cubeEq r n (j + 8 * w)) *
      (hatP a (j + 8 * w) * hatP b (j + 8 * w) + hatP cz (j + 8 * w))).eval (Spec.Pi1.phi (8 + i)) =
      cubeEq (r.take 3) 3 j * cubeEq (r.drop 3) (n - 3) w *
        (byteVal L (byteOf a[w]! j) * byteVal L (byteOf b[w]! j) + byteVal L (byteOf cz[w]! j)) := by
    intro j hj
    have hj' := Finset.mem_range.mp hj
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_mul, eval_hatP_coset _ _ _ hj',
      eval_hatP_coset _ _ _ hj', eval_hatP_coset _ _ _ hj', hcube j hj']
  rw [Finset.sum_congr rfl hterm]
  split
  · rename_i hnz
    rw [scaleK_eq, restOf_get r hw', hdrop, uSum, show ofK = ofKHom from rfl, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj' := Finset.mem_range.mp hj
    split
    · rw [map_mul, map_add, productsOf_get hi (byteOf_lt _ _) (byteOf_lt _ _), map_mul]
      show ofK _ * (ofK _ * ofK _ + ofK _) * _ = _
      rw [ofK_lowOf r htake hK hj', ofK_tableOf (byteOf_lt _ _) hi, ofK_tableOf (byteOf_lt _ _) hi,
        ofK_tableOf (byteOf_lt _ _) hi]
      simp only [byteVal, hL]
      ring
    · rename_i hz
      have h0 : byteOf a[w]! j = 0 ∧ byteOf b[w]! j = 0 ∧ byteOf cz[w]! j = 0 := by omega
      rw [h0.1, h0.2.1, h0.2.2, byteVal_zero, map_zero]
      ring
  · rename_i hz
    simp only [ne_eq, Decidable.not_not, UInt64.or_eq_zero_iff] at hz
    obtain ⟨⟨ha, hb⟩, hc⟩ := hz
    refine (Finset.sum_eq_zero fun j _ ↦ ?_).symm
    rw [ha, hb, hc, byteOf_zero, byteVal_zero]
    ring

end Pi1.Complete.FlockCore.Skip

end
