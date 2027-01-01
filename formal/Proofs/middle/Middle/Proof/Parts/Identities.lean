module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Fintype.Card

/-!
# M's identities, the gate table, the copy argument with the shuffle and the identities at `t`

The statements that the soundness of M takes from its checks before the joint sumcheck, in the order of the
transcript. Each is over any finite field `F`, so M's proof uses it at `E`.

1. `GateSound`: a relation that fails on its domain leaves at most `n − 1` values of `γ` for `Q_W`.
2. `PoleSound`: a nonzero residue leaves at most `2 |P| − 1` values of `α` that are a root or a pole, `P` the poles.
3. `ShuffleSound`: zero residues at every pole give a permutation of the records and zero copy residues.
4. `IdentitiesSound`: a nonzero identity leaves at most `(d + n − 1) |F|` pairs `(t, η)`.
5. `RhoSound`: a false χ claim, bus claim or bytecode term leaves at most `4` values of `ρ`.
-/

@[expose] public section

namespace Middle.Statement

open Finset Polynomial

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

open Classical in
/-- 1. **The gate table with `Q_W`.** `W = w_G` and `D k = w_(r_k)` are monic, `D k` divides `W`, and `M k` is
relation `k` lifted to a polynomial. If a relation fails on its domain (`D k ∤ M k`), at most `n − 1` values of `γ`
make the batch `Σ_(k<n) γ^k (W / D_k) M_k` a multiple of `W`, which `W Q_W` cancels. -/
def GateSound : Prop :=
  ∀ (W : F[X]) (D M : ℕ → F[X]) (n : ℕ), W.Monic → (∀ k < n, (D k).Monic ∧ D k ∣ W) → (∃ k < n, ¬D k ∣ M k) →
    (univ.filter fun γ : F ↦ W ∣ ∑ k ∈ range n, C γ ^ k * (W /ₘ D k) * M k).card ≤ n - 1

/-- 2. **The poles.** The terms `r_k / (α + p_k)`, `k ∈ S`, have a nonzero residue at some pole `q`, the sum of the
`r_k` with `p_k = q`. Then at most `2 |P| − 1` values of `α` are a pole or make the sum zero, `P` the distinct poles,
the tags and the values of `ord`. -/
def PoleSound : Prop :=
  ∀ (ι : Type) [DecidableEq ι] (S : Finset ι) (p r : ι → F), (∃ q, ∑ k ∈ S with p k = q, r k ≠ 0) →
    (univ.filter fun α : F ↦ (∃ k ∈ S, α + p k = 0) ∨ ∑ k ∈ S, r k / (α + p k) = 0).card ≤
      2 * (S.image p).card - 1

/-- 3. **The shuffle in characteristic 2.** The first half of the records pulls at the distinct shuffle tags `s x`
the fields `a x`, the second half pushes the fields `b y` at `ord y`, and `c q` is the copy argument's residue at the
pole `q`, zero at every shuffle tag. If the residue at every pole is zero as a polynomial in `ζ`, its constant term
`c q + #{x : s x = q} + #{y : ord y = q}` and the field `i`'s coefficient, then `ord` is a permutation onto the shuffle
tags that keeps the fields, and every copy residue is zero. -/
def ShuffleSound [CharP F 2] : Prop :=
  ∀ (m : ℕ) (s ord : ℕ → F) (a b : ℕ → Fin 3 → F) (c : F → F),
    Set.InjOn s (range (2 ^ m)) → (∀ x < 2 ^ m, c (s x) = 0) →
    (∀ q, c q + ((range (2 ^ m)).filter fun x ↦ s x = q).card + ((range (2 ^ m)).filter fun y ↦ ord y = q).card = 0) →
    (∀ q i, ∑ x ∈ range (2 ^ m) with s x = q, a x i + ∑ y ∈ range (2 ^ m) with ord y = q, b y i = 0) →
      (∃ π : ℕ → ℕ, Set.InjOn π (range (2 ^ m)) ∧ ∀ y < 2 ^ m, π y < 2 ^ m ∧ ord y = s (π y) ∧ b y = a (π y)) ∧
        ∀ q, c q = 0

/-- 4. **The identities at `t`.** `n` identities `I_i` of degree at most `d` in `t`, batched by `η`, `t` and `η` from
one wide draw. If one is not zero, at most `(d + n − 1) |F|` pairs `(t, η)` give `Σ_(i<n) η^i I_i(t) = 0`. -/
def IdentitiesSound : Prop :=
  ∀ (I : ℕ → F[X]) (n d : ℕ), (∀ i < n, (I i).natDegree ≤ d) → (∃ i < n, I i ≠ 0) →
    (univ.filter fun te : F × F ↦ ∑ i ∈ range n, te.2 ^ i * (I i).eval te.1 = 0).card ≤ (d + n - 1) * Fintype.card F

/-- 5. **The `ρ` batch.** The target less the true sum is `Σ_(i<5) ρ^i e_i`, `e_0` the χ claim's error, `e_1, e_2`
the sent bus values' errors, `e_3` the bus claim's error and `e_4` the bytecode term's error. If one is not zero, at
most `4` values of `ρ` make the batch true. -/
def RhoSound : Prop :=
  ∀ e : ℕ → F, (∃ i < 5, e i ≠ 0) → (univ.filter fun ρ : F ↦ ∑ i ∈ range 5, ρ ^ i * e i = 0).card ≤ 4

end Middle.Statement

end
