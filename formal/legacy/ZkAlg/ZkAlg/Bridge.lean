-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A): the abstract algebra on mumbai's fields and `V5zCore`'s tables.
import ZkAlg.Novel
import V5zCore.View

/-!
# The bridge to `V5zCore`: tables, `eq`, the concrete fields

* `eqEval_ofFn_boolPoint`: mumbai's `eqEval (List.ofFn p) (boolPoint n i)` is `Π_b (1 + p_b + bit_b i)`, i.e.
  `cubeEq p (bitsOf n i)` (`cubeEq_charTwo`);
* `Table.eval_eq_mleK`: `V5zCore.Table.eval t p = mleK (ofIdx t) p`, so the cube lemmas (`mle_append`,
  `mle_tensor`, Lemma 4) apply to `V5zCore`'s tables;
* `Table.eval_append`: **the lane–in-lane split** of a table of `d + 6` variables: with `p = p^in ++ p^lane`,
  `f(p) = Σ_s eq(p^lane, s) · L_s(p^in)`, `L_s` lane `s` (words `x + 2^d s`).
* The abstract statements hold at mumbai's `K = BF64`, `E = BF64.Ext3` (`V5zCore.CubicOver` instance; examples
  below).
-/

set_option linter.unusedSectionVars false

namespace ZkAlg

open LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.Verifier LeanVM.Protocol.EndToEnd V5zCore

theorem eqEval_ofFn_boolPoint {n : ℕ} (p : Fin n → E) (i : ℕ) :
    eqEval (List.ofFn p) (boolPoint n i) = ∏ b : Fin n, (1 + p b + if i.testBit b then 1 else 0) := by
  rw [eqEval, ← List.prod_eq_foldl]
  have h : List.zipWith (fun x z ↦ 1 + x + z) (List.ofFn p) (boolPoint n i) =
      List.ofFn (fun b : Fin n ↦ 1 + p b + if i.testBit b then 1 else 0) := by
    apply List.ext_getElem
    · simp [boolPoint]
    · intro j h1 h2
      simp [boolPoint]
  rw [h, List.prod_ofFn]

theorem eqEval_eq_cubeEq {n : ℕ} (p : Fin n → E) (i : ℕ) :
    eqEval (List.ofFn p) (boolPoint n i) = cubeEq p (bitsOf n i) := by
  rw [eqEval_ofFn_boolPoint, cubeEq_charTwo]
  rfl

/-- **`V5zCore`'s table evaluation is the cube's multilinear extension.** -/
theorem Table.eval_eq_mleK {n : ℕ} (t : Table n) (p : Fin n → E) : t.eval p = mleK (ofIdx t) p := by
  unfold Table.eval mleK mle
  refine sum_idx_eq_sum_cube _ _ fun i ↦ ?_
  simp only
  rw [eqEval_eq_cubeEq, ofIdx_bitsOf, ofK_eq_algebraMap, mul_comm]

/-- **The lane–in-lane split of a table**: `f(p^in ++ p^lane) = Σ_s eq(p^lane, s) · L_s(p^in)`, lane `s` the words
`x + 2^d s`. -/
theorem Table.eval_append {d s : ℕ} (t : Table (d + s)) (pin : Fin d → E) (plane : Fin s → E) :
    t.eval (Fin.append pin plane) =
      ∑ y, cubeEq plane y * mleK (fun x ↦ ofIdx t (Fin.append x y)) pin := by
  rw [Table.eval_eq_mleK, mleK, mle_append]
  rfl

/-- The word index of in-lane `x` and lane `y` (`x + 2^d y`) is the cube point `bits x ++ bits y`. -/
theorem ofIdx_append {d s : ℕ} {S : Type*} (t : Fin (2 ^ (d + s)) → S) (x : Fin (2 ^ d)) (y : Fin (2 ^ s)) :
    ofIdx t (Fin.append (bitsOf d x) (bitsOf s y)) =
      t ⟨x + 2 ^ d * y, by
        have := x.isLt; have := y.isLt
        calc (x : ℕ) + 2 ^ d * y < 2 ^ d + 2 ^ d * y := by omega
          _ = 2 ^ d * (y + 1) := by ring
          _ ≤ 2 ^ d * 2 ^ s := Nat.mul_le_mul_left _ this
          _ = 2 ^ (d + s) := (pow_add 2 d s).symm⟩ := by
  rw [← bitsOf_add (y : ℕ) x.isLt]
  exact ofIdx_bitsOf t ⟨_, _⟩

/-! ## On mumbai's fields -/

example : (frob K E)^[3] = id := funext fun x ↦ frob_iter_three (K := K) x

example (ℓ : Module.Dual K E) : ∃! θ : E, ∀ x, ℓ x = trK (θ * x) := exists_unique_trK_repr ℓ

end ZkAlg
