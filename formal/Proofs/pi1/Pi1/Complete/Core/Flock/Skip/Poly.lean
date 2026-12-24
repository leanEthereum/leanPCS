-- New here: the zerocheck's skip polynomial on the honest tables.
module

public import Pi1.Complete.Core.Flock.Skip.Lag
public import Pi1.Complete.Core.Flock.Defs

/-!
# The skip polynomial

A packed table `t` (word `w`, byte `j`, bit `s` at the cube point `x = 8w + j` and skip index `s`) has at `x` the
univariate extension `hatP t x = Σ_s bit_s · L_s` over the skip's nodes `φ(0) … φ(7)` (`L_s` their Lagrange basis);
the prover's `hatOf z n t` is it at `z` (`hatOf_getD`, `eval_hatP`). The skip polynomial `skP r n a b c =
Σ_x eq(r, x) (hatP a x · hatP b x + hatP c x)` has degree at most `14` (`natDegree_skP`), is the zerocheck's sum at
`z` (`eval_skP`), and at a node `φ(s)` is the residual's sum (`eval_skP_node`).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete.FlockCore.Skip

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.FlockProver Finset Polynomial UniSound

/-! ## Bytes -/

/-- A byte of a word is below `256`. -/
theorem byteOf_lt (w : UInt64) (j : Nat) : byteOf w j < 256 := by
  unfold byteOf
  rw [UInt64.toNat_and]
  exact Nat.lt_of_le_of_lt (Nat.and_le_right) (by decide)

/-- Bit `s` of byte `x % 8` of word `x / 8` of a packed table, in `E`. -/
def bitE (t : Array UInt64) (x s : Nat) : E := if (byteOf t[x / 8]! (x % 8)).testBit s then 1 else 0

/-- `byteValue` is the sum of the weights of the byte's bits. -/
theorem byteValue_eq {α : Type} [AddCommMonoid α] [Inhabited α] (weights : Array α) (byte : Nat) :
    byteValue weights byte = ∑ s ∈ range 8, (if byte.testBit s then weights[s]! else 0) := by
  have h : ∀ (l : List Nat) (a : α), l.foldl (fun acc s ↦ if byte.testBit s then acc + weights[s]! else acc) a =
      a + (l.map fun s ↦ if byte.testBit s then weights[s]! else 0).sum := by
    intro l
    induction l with
    | nil => intro a; simp
    | cons x l ih =>
      intro a
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      split
      · rw [add_assoc]
      · rw [zero_add]
  rw [byteValue, h, zero_add, list_sum_map_range]

theorem lagrange_size (count : Nat) (p : E) : (lagrange count p).size = count := by simp [lagrange]

/-- **The prover's extension of a packed table** at `x` and `z`: the bits' weights. -/
theorem hatOf_getD (z : E) (n : Nat) (t : Array UInt64) {x : Nat} (hx : x < 2 ^ n) :
    (hatOf z n t).getD x 0 = ∑ s ∈ range 8, bitE t x s * (lagrange 8 z).getD s 0 := by
  unfold hatOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hx, ↓reduceDIte, Option.getD_some]
  rw [ofFn_getElem! _ (byteOf_lt _ _), byteValue_eq]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  have hs8 : s < (lagrange 8 z).size := by rw [lagrange_size]; exact Finset.mem_range.mp hs
  rw [bitE, Array.getD_eq_getD_getElem?, getElem!_pos (lagrange 8 z) s hs8, Array.getElem?_eq_getElem hs8]
  split <;> simp

/-! ## The polynomial -/

/-- The skip's Lagrange basis over `φ(0) … φ(7)`. -/
noncomputable def L8 (s : Fin 8) : E[X] := Lagrange.basis univ node8 s

/-- **A packed table's extension at `x`** in the skip's variable. -/
noncomputable def hatP (t : Array UInt64) (x : Nat) : E[X] := ∑ s : Fin 8, C (bitE t x s) * L8 s

/-- `hatP t x` at `z` is the Lagrange combination of the `8` bits. -/
theorem eval_hatP (t : Array UInt64) (x : Nat) (z : E) :
    (hatP t x).eval z = ∑ s ∈ range 8, bitE t x s * (lagrange 8 z).getD s 0 := by
  rw [hatP, Polynomial.eval_finsetSum, ← Fin.sum_univ_eq_sum_range (fun s ↦ bitE t x s * (lagrange 8 z).getD s 0) 8]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, L8, ← lagrange_eval]

/-- **The skip polynomial** of packed tables `a`, `b`, `c` at the eq point `r` (`n` coordinates). -/
noncomputable def skP (r : List E) (n : Nat) (a b c : Array UInt64) : E[X] :=
  ∑ x ∈ range (2 ^ n), C (cubeEq r n x) * (hatP a x * hatP b x + hatP c x)

/-- **The zerocheck's sum is the skip polynomial at the skip's challenge.** -/
theorem eval_skP (r : List E) (a b c : Array UInt64) (z : E) :
    (skP r r.length a b c).eval z =
      zcSum r (hatOf z r.length a) (hatOf z r.length b) (hatOf z r.length c) := by
  simp only [skP, zcSum, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    eval_hatP]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' := Finset.mem_range.mp hx
  rw [hatOf_getD z _ a hx', hatOf_getD z _ b hx', hatOf_getD z _ c hx']

/-- The nodes `φ(0) … φ(7)` are distinct. -/
theorem node8_injective : Function.Injective node8 := by
  intro p q h
  exact Fin.ext (FlockSound.Uni.phi_injOn (by omega) (by omega) h)

theorem natDegree_L8 (s : Fin 8) : (L8 s).natDegree ≤ 7 := by
  have hv : Set.InjOn node8 ((univ : Finset (Fin 8)) : Set (Fin 8)) := fun a _ b _ h ↦ node8_injective h
  rw [L8, Lagrange.natDegree_basis hv (mem_univ _), card_univ, Fintype.card_fin]

theorem natDegree_hatP (t : Array UInt64) (x : Nat) : (hatP t x).natDegree ≤ 7 :=
  natDegree_sum_le_of_forall_le _ _ fun s _ ↦ (natDegree_C_mul_le _ _).trans (natDegree_L8 s)

/-- **The skip polynomial has degree at most `14`.** -/
theorem natDegree_skP (r : List E) (n : Nat) (a b c : Array UInt64) : (skP r n a b c).natDegree ≤ 14 := by
  refine natDegree_sum_le_of_forall_le _ _ fun x _ ↦ (natDegree_C_mul_le _ _).trans ?_
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact natDegree_mul_le.trans (by have := natDegree_hatP a x; have := natDegree_hatP b x; omega)
  · exact (natDegree_hatP c x).trans (by omega)

theorem eval_L8_node (s q : Fin 8) : (L8 s).eval (node8 q) = if s = q then 1 else 0 := by
  have hv : Set.InjOn node8 ((univ : Finset (Fin 8)) : Set (Fin 8)) := fun a _ b _ h ↦ node8_injective h
  split_ifs with h
  · subst h; exact Lagrange.eval_basis_self hv (mem_univ _)
  · exact Lagrange.eval_basis_of_ne h (mem_univ _)

theorem eval_hatP_node (t : Array UInt64) (x : Nat) (q : Fin 8) : (hatP t x).eval (node8 q) = bitE t x q := by
  simp only [hatP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, eval_L8_node, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, mem_univ, ↓reduceIte]

/-- **The skip polynomial at a node** of the skip's domain: the residuals' sum. -/
theorem eval_skP_node (r : List E) (n : Nat) (a b c : Array UInt64) (q : Fin 8) :
    (skP r n a b c).eval (node8 q) =
      ∑ x ∈ range (2 ^ n), cubeEq r n x * (bitE a x q * bitE b x q + bitE c x q) := by
  simp only [skP, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
    eval_hatP_node]

end Pi1.Complete.FlockCore.Skip

end
