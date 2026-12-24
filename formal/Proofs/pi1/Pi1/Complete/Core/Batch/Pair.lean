-- New here: the prover's pair round polynomial (`prove_pairs`) as the sum of products it stands for.
module

public import Spec.Pi1.Prover.Batch
public import Pi1.Rounds.Pairs
public import Pi1.Ids.BatchRun

/-!
# A pair round of the batch, its algebra

`Spec.Pi1.Prover.pairPolynomial g` is `G(X) = Σ_(i,j ≤ 2) g_ij y_0(X)^i y_1(X)^j` (`pairPolynomial_eval`), and
`pairCoefficients w c` the coefficients of `Σ_q W_q(u_0, u_1) C_q(u_0, u_1)`, each table's quadruple `q` as its
bilinear form (`pairForm_pairCoefficients`), the two variables bound low first (`foldT_foldT`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 UniSound UniStatement

/-- **A pair's bilinear-in-each form** of nine coefficients `g_(3i+j)`: `Σ_(i,j ≤ 2) g_ij u_0^i u_1^j`. -/
def pairForm (g : Array E) (u0 u1 : E) : E :=
  ∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range 3, g.getD (3 * i + j) 0 * u0 ^ i * u1 ^ j

set_option maxRecDepth 20000 in
/-- **The pair polynomial at `x`** is the form at `pair_point(x)`. -/
theorem pairPolynomial_eval (g : Array E) (x : E) :
    Spec.Pi1.Prover.polyEvalE (Spec.Pi1.Prover.pairPolynomial g) x =
      pairForm g (x + Spec.Pi1.cantorBeta1 * (x * x + x)) (x * x + x) := by
  simp only [Spec.Pi1.Prover.polyEvalE, Spec.Pi1.Prover.pairPolynomial, Spec.Pi1.Prover.polyMulE, pairForm,
    List.range_succ, List.range_zero, List.map, List.foldl, List.foldr, List.length, Finset.sum_range_succ,
    Finset.sum_range_zero, List.nil_append, List.cons_append, List.getD_cons_zero, List.getD_cons_succ,
    List.getD_nil, Nat.reduceSub, Nat.reduceAdd, Nat.reduceMul]
  ring

/-! ## A table's quadruple -/

/-- **A table's quadruple `q` as a bilinear form**: `a + b u_0 + c u_1 + d u_0 u_1` of its words `4q … 4q + 3`
(`pairCoefficients`' `a, b, c, d`). -/
def quadForm (f : ℕ → E) (q : ℕ) (u0 u1 : E) : E :=
  f (4 * q) + (f (4 * q) + f (4 * q + 1)) * u0 + (f (4 * q) + f (4 * q + 2)) * u1 +
    (f (4 * q) + f (4 * q + 1) + f (4 * q + 2) + f (4 * q + 3)) * (u0 * u1)

/-- **Two low variables bound** (`u_0`, then `u_1`): the quadruple's form. -/
theorem foldT_foldT (f : ℕ → E) (u0 u1 : E) (q : ℕ) : foldT (foldT f u0) u1 q = quadForm f q u0 u1 := by
  simp only [foldT, quadForm]
  ring_nf

theorem two_eq_zero_E : (2 : E) = 0 := CharTwo.two_eq_zero

/-- Numerals of `E` reduced modulo two (`E` has characteristic two). -/
theorem numeral_E (n : ℕ) : (n : E) = if n % 2 = 0 then 0 else 1 := by
  conv_lhs => rw [← Nat.mod_add_div n 2]
  push_cast
  rw [two_eq_zero_E, zero_mul, add_zero]
  rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

theorem ofNat_E (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : E) = if n % 2 = 0 then 0 else 1 := by
  rw [← numeral_E n]; rfl

/-- `pairCoefficients`' step on quadruple `q`. -/
def pairStep (w c : Array E) (q : ℕ) (g : Array E) : Array E :=
  let at_ := fun (t : Array E) (k : ℕ) ↦ t.getD (4 * q + k) 0
  let (w0, w1, w2, w3) := (at_ w 0, at_ w 1, at_ w 2, at_ w 3)
  let (c0, c1, c2, c3) := (at_ c 0, at_ c 1, at_ c 2, at_ c 3)
  let (a, b, cc, d) := (w0, w0 + w1, w0 + w2, w0 + w1 + w2 + w3)
  let (a', b', cc', d') := (c0, c0 + c1, c0 + c2, c0 + c1 + c2 + c3)
  let g00 := a * a'
  let g20 := b * b'
  let g02 := cc * cc'
  let g22 := d * d'
  let g10 := (a + b) * (a' + b') + g00 + g20
  let g01 := (a + cc) * (a' + cc') + g00 + g02
  let g21 := (b + d) * (b' + d') + g20 + g22
  let g12 := (cc + d) * (cc' + d') + g02 + g22
  let g11 := (a + d) * (a' + d') + (b + cc) * (b' + cc') + g00 + g22 + g20 + g02
  #[g.getD 0 0 + g00, g.getD 1 0 + g01, g.getD 2 0 + g02, g.getD 3 0 + g10, g.getD 4 0 + g11, g.getD 5 0 + g12,
    g.getD 6 0 + g20, g.getD 7 0 + g21, g.getD 8 0 + g22]

theorem pairCoefficients_eq (w c : Array E) :
    Spec.Pi1.Prover.pairCoefficients w c = Nat.fold (w.size / 4) (fun q _ g ↦ pairStep w c q g)
      (Array.replicate 9 0) := rfl

/-- The form of a literal of nine. -/
theorem pairForm_lit (a0 a1 a2 a3 a4 a5 a6 a7 a8 u0 u1 : E) :
    pairForm #[a0, a1, a2, a3, a4, a5, a6, a7, a8] u0 u1 =
      a0 + a1 * u1 + a2 * u1 ^ 2 + a3 * u0 + a4 * u0 * u1 + a5 * u0 * u1 ^ 2 + a6 * u0 ^ 2 +
        a7 * u0 ^ 2 * u1 + a8 * u0 ^ 2 * u1 ^ 2 := by
  simp only [pairForm, Finset.sum_range_succ, Finset.sum_range_zero, Array.getD_eq_getD_getElem?,
    List.getElem?_toArray, Nat.reduceMul, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
    Option.getD_some]
  ring

/-- The step's algebra: `Karatsuba`'s products less their squares are the cross terms (characteristic two). -/
theorem pairStep_alg (g0 g1 g2 g3 g4 g5 g6 g7 g8 a b c d a' b' c' d' u0 u1 : E) :
    pairForm #[g0 + a * a', g1 + ((a + c) * (a' + c') + a * a' + c * c'), g2 + c * c',
      g3 + ((a + b) * (a' + b') + a * a' + b * b'),
      g4 + ((a + d) * (a' + d') + (b + c) * (b' + c') + a * a' + d * d' + b * b' + c * c'),
      g5 + ((c + d) * (c' + d') + c * c' + d * d'), g6 + b * b', g7 + ((b + d) * (b' + d') + b * b' + d * d'),
      g8 + d * d'] u0 u1 =
      pairForm #[g0, g1, g2, g3, g4, g5, g6, g7, g8] u0 u1 +
        (a + b * u0 + c * u1 + d * (u0 * u1)) * (a' + b' * u0 + c' * u1 + d' * (u0 * u1)) := by
  rw [pairForm_lit, pairForm_lit]
  linear_combination ((a * a' + b * b') * u0 + (a * a' + c * c') * u1 + (b * b' + d * d') * u0 ^ 2 * u1 +
    (c * c' + d * d') * u0 * u1 ^ 2 + (a * a' + b * b' + c * c' + d * d') * u0 * u1) * two_eq_zero_E

/-- **A quadruple's step adds its forms' product.** -/
theorem pairForm_pairStep (w c g : Array E) (q : ℕ) (u0 u1 : E) :
    pairForm (pairStep w c q g) u0 u1 =
      pairForm g u0 u1 + quadForm (fun i ↦ w.getD i 0) q u0 u1 * quadForm (fun i ↦ c.getD i 0) q u0 u1 := by
  have hg : pairForm g u0 u1 = pairForm #[g.getD 0 0, g.getD 1 0, g.getD 2 0, g.getD 3 0, g.getD 4 0, g.getD 5 0,
      g.getD 6 0, g.getD 7 0, g.getD 8 0] u0 u1 := by
    simp only [pairForm, Finset.sum_range_succ, Finset.sum_range_zero, Array.getD_eq_getD_getElem?,
      List.getElem?_toArray, Nat.reduceMul, Nat.reduceAdd, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
  rw [hg, pairStep, quadForm, quadForm]
  simp only [Nat.add_zero]
  rw [← pairStep_alg]

end Pi1.Complete

end
