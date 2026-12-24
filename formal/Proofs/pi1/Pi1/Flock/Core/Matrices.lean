-- Ported from `b928045d:formal/legacy/FlockSound/FlockSound/Matrices.lean`: leanVM module style,
-- imports renamed, declarations unchanged. Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Flock.Core.Lincheck

@[expose] public section

/-!
# The lincheck's terminal, the matrices' reduction, and its merged form

The lincheck's terminal at its point `χ'` is `Σ_cy colW(cy) s(cy)` (`colW`, the column weight's
extension at `χ'`), which splits (`colW_eq`) into the matrices' part `matPart(cy)`, the identity's
`α² eq(χ_in, χ') e(cy)` and the constant position's `α³ eq(χ', cpos.2) [cy = cpos.1]`. The two
known terms are the verifier's (`reduce_terminal`'s `known`); the matrices' part is the **product
sum** `Σ_(x, y) L(x) s(y) G(x, y)` over the skip's `k` row bits and the column's `k + l` packing
bits (`matSum`, `cubeSum_matFun`), a sumcheck of the product of two multilinear functions
(`matFun`, degree `2`), whose terminal at `(ρ, σ)` is `L̂(ρ) ŝ(σ) (Â0 + α B̂0)(ρ, r_l, r_h, σ, χ')`
(`matFun_append`): the claims `a`, `b` on the setup matrices (`matMle`).

* **`matrices_sound`** (milestone 1): its own `k + (k + l)` rounds; a false product-sum claim and
  true `a`, `b` make the verifier's terminal check fail, unless a round's challenge is bad.
* **`batched_sound`** (iteration 2, lever 4a): the same sum as one component of a `λ`-combined
  sumcheck of several (`Σ_i λ^i Φ_i`), zero-extended to the batch's variables (`zeroExt`); a false
  component claim makes some component's terminal claim false, unless `λ` (at most `K - 1`
  values, `lambdaBad`) or a round's challenge is bad.

Nothing here transcribes a source.
-/

namespace FlockSound

open Polynomial Finset

variable {F : Type*} [Field F] {k l m κ : ℕ}

section Defs

variable (A B : Pos k l m → Pos k l m → Bool) (cpos : Pos k l m) (node : Bool × Cube k → F) (z : F)
  (rl : Fin l → F) (rh : Fin m → F) (χ' : Fin m → F)

/-- The column weight at the lincheck's point. -/
noncomputable def colW (α : F) (cy : Cube (k + l)) : F :=
  mle (fun ch ↦ linW A B cpos node z rl rh α (cy, ch)) χ'

/-- The matrices' part of the column weight. -/
noncomputable def matPart (α : F) (cy : Cube (k + l)) : F :=
  mle (fun ch ↦ ∑ row, rowW node z rl rh row * (bit (A row (cy, ch)) + α * bit (B row (cy, ch)))) χ'

/-- The low weights `e(cy)`: the skip's Lagrange weight at `z`, `eq` on the other packing bits. -/
noncomputable def lowW (cy : Cube (k + l)) : F := (lag node (lowPart cy)).eval z * eqP rl (highPart cy)

end Defs

theorem colW_eq (A B : Pos k l m → Pos k l m → Bool) (cpos : Pos k l m) (node : Bool × Cube k → F)
    (z : F) (rl : Fin l → F) (rh : Fin m → F) (χ' : Fin m → F) (α : F) (cy : Cube (k + l)) :
    colW A B cpos node z rl rh χ' α cy = matPart A B node z rl rh χ' α cy +
      α ^ 2 * eqEval rh χ' * lowW node z rl cy +
      α ^ 3 * (if cy = cpos.1 then eqP χ' cpos.2 else 0) := by
  have hrow : ∀ ch : Cube m, rowW node z rl rh (cy, ch) = lowW node z rl cy * eqP rh ch := fun ch ↦ rfl
  have hpin : mle (fun ch : Cube m ↦ if ((cy, ch) : Pos k l m) = cpos then (1 : F) else 0) χ' =
      if cy = cpos.1 then eqP χ' cpos.2 else 0 := by
    rw [mle]
    split_ifs with h
    · rw [Finset.sum_eq_single cpos.2]
      · simp [h]
      · intro b _ hb
        simp [Prod.ext_iff, hb]
      · simp
    · refine Finset.sum_eq_zero fun b _ ↦ ?_
      simp [Prod.ext_iff, h]
  unfold colW linW
  rw [mle_add, mle_add, mle_smul, mle_smul, hpin]
  simp only [hrow, mle_smul, mle_eqP]
  unfold matPart
  ring

/-- The lincheck's terminal is the column weights against the slices. -/
theorem linFun_eq_colW (A B : Pos k l m → Pos k l m → Bool) (Z : Cube (k + l) → Cube m → Cube κ → F)
    (cpos : Pos k l m) (node : Bool × Cube k → F) (z : F) (rl : Fin l → F) (rh : Fin m → F)
    (rt : Fin κ → F) (α : F) (χ' : Fin m → F) :
    linFun A B Z cpos node z rl rh rt α χ' =
      ∑ cy, colW A B cpos node z rl rh χ' α cy * strue Z rt χ' cy := rfl

end FlockSound

end
