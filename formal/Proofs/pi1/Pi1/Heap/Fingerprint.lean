-- Copied from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, files `lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean`,
-- `ToArkLib/GrandProductPoly.lean` and `Fingerprint.lean` (as vendored in b928045d:formal/legacy/leanervm), concatenated,
-- in the namespace `LeanVM.Protocol.Eq4`: leanVM `3f48028f`'s files of those names state a linear fingerprint on
-- sixteen weights, while π1's bus fingerprints a tuple by the equality kernel at `α ∈ E⁴` (the legacy `Heap.Bus`).
-- MIT OR Apache-2.0. Copyright (c) 2026 leanerVM Contributors; derived-source notice: Copyright (c) 2026 Leanth
-- Contributors (Verified-zkEVM/leanth 23929f8c, `Leanth/ProofSystem/Logup.lean`).
module

public import LeanVM.Protocol.ToCompPoly.Multilinear
public import LeanVM.Protocol.FieldOracle
public import Common.FieldLaws
public import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv
public import VCVio.OracleComp.Constructions.SampleableType.Measure

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/ToCompPoly/Fingerprint.lean`.

/-!
# Multilinear fingerprints

Candidate for CompPoly: the symbolic multilinear extension of a hypercube value table,
with coordinate `j` reading the low-order bit `j`. Evaluation agrees with CompPoly's
mixed-ring evaluator. No base/extension-field protocol assembly is defined here.

Derived from Verified-zkEVM/leanth at 23929f8c922cd4461ab22dbfaa6520f3ad23a3b2,
by Aristotle (Harmonic), Stefano Rocca and Elias Judin,
`Leanth/ProofSystem/Logup.lean:275-444`: `fingerprintPoly`, `eval_fingerprintPoly`,
`fingerprintPoly_injective`, and `totalDegree_fingerprintPoly`. The original notice above
is retained for this derived algebra. No logarithmic derivative or
characteristic-versus-multiplicity assumption enters this module.

The fingerprint has `n` variables. The grand-product challenge is a separate polynomial
variable over this coefficient ring, so it cannot be confused with a fingerprint coordinate.
-/

namespace LeanVM.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

end
end LeanVM.Protocol.Eq4

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/ToArkLib/GrandProductPoly.lean`.

/-!
# Grand products of multilinear fingerprints

A tuple is a table on `n` variables, and its fingerprint is the symbolic multilinear extension
`fingerprintPoly` (`LeanVM.Protocol.ToCompPoly.Fingerprint`). The grand product of a multiset
`M` of tuples is `grandProductPoly M = Π_{t ∈ M} (X − fingerprint(t))`, a polynomial in the `n`
fingerprint variables and one more, `X`, indexed by `none`.

* Over an integral domain the polynomial determines the multiset, multiplicities included
  (`grandProductPoly_injective`): read as a polynomial in `X` over the fingerprint variables, it
  is monic and its roots are the fingerprints, and fingerprints determine their tuples. No bound
  relates the characteristic to the multiset's size.
* Each factor has total degree at most `max 1 n`, so two different multisets of at most `cap`
  tuples differ by a nonzero polynomial of degree at most `max 1 n · cap`, which vanishes at no
  more than `max 1 n · cap · |F|ⁿ` of the `|F|ⁿ⁺¹` points over a finite field `F`
  (`card_grandProduct_collision_le`, by ArkLib's counting Schwartz-Zippel). The multisets are
  fixed before the point.

The fingerprint is derived from leanth PR 16, revision
`23929f8c922cd4461ab22dbfaa6520f3ad23a3b2`, as attributed in `ToCompPoly/Fingerprint.lean`; the
product argument is new and uses Mathlib's `Polynomial.roots_multiset_prod_X_sub_C`. Requested
upstream as [ArkLib #901](https://github.com/Verified-zkEVM/ArkLib/issues/901).
-/

namespace LeanVM.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R : Type*} [CommRing R] {n : ℕ}

section Domain

variable [IsDomain R]

end Domain

section FiniteField

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

end FiniteField

end
end LeanVM.Protocol.Eq4

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanVM/Protocol/Fingerprint.lean`.

/-!
# Fingerprints and the products of the bus

Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex:22-59` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). A bus tuple is sixteen elements of `K`. The verifier
draws `α ∈ E⁴` and maps a tuple `t` to `π_α(t) = Σ_{i<16} eq(α, i)·t_i` (`fingerprint`), where
`eq(α, i)` is the equality kernel at `α` and the four bits of `i`, low bit first: the tuple read
as a table on four variables and evaluated at `α`. The bit order is the one §5.2 now states
(`:24-26`), the specification's convention for an integer's bits (Annex D,
`d-novel-basis.tex:6`; §8, `08-end-to-end-protocol.tex:9`), and that of the deployed weights (the
prover's `crates/leanvm_core/src/leaf.rs:81-90`, the verifier's `eq_kernel`,
`crates/verifier/src/multilinear.rs:7-19`, at `crates/verifier/src/bus.rs:114`). It then draws
`β ∈ E`, and a side of the bus with the multiset `P` of tuples has the product
`Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).

Over the five formal variables `A_0, …, A_3, X` the product is the polynomial
`Π_P = grandProductPoly P` of `LeanVM.Protocol.ToArkLib.GrandProductPoly`, with coefficients in
`K`; `sideProduct` is its value at `(α, β)` (`sideProduct_eq_eval₂`).

* Lemma 5.2 (`sideProduct_poly_eq_iff`): `Π_P = Π_Q` exactly when `P = Q`, multiplicities
  included. The specification leaves its proof `TODO`; it is unique factorization, carried out
  on the roots of `Π_P` as a polynomial in `X`.
* Theorem 5.1 (`card_sideProduct_collision_le`, `sideProduct_collision`): for `P ≠ Q` of at most
  `N` tuples each, at most `4·N·|E|⁴` of the `|E|⁵` challenges give equal products, so a uniform
  challenge does with probability at most `4·N / |E|`. The `4` is the total degree of a factor
  `β − π_α(t)` in `(α, β)`: `π_α` is multilinear in the four coordinates of `α`, and `β` is a
  separate term of degree one. The bound is nearly attained: a tuple whose fingerprint is
  `α_0 α_1 α_2 α_3` and the zero tuple collide at more than `3·|E|⁴` challenges. The multisets
  are fixed before the challenge is drawn.
* Proposition `prop:pad` (`card_paddedSideProduct_collision_le`): a side whose padding rows add
  leaves `π_α(u)` (`padProduct`) for tuples `u` that are not zero collides with another at no
  more than the same `4·N·|E|⁴` challenges when its tuples `P ≠ Q`, `N` now counting the padding
  leaves too: a padded product is a nonzero polynomial in `α` times `Π_P`, so it still determines
  `P` (`paddedProductPoly_eq`). The padding tuples may be anything else, chosen by the prover.

Written from the specification; the bit order of the weights was then checked against the
deployed verifier.
-/

namespace LeanVM.Protocol.Eq4

open LeanVM.Parameters CompPoly CMlPolynomialEval OracleComp
open scoped ENNReal

@[expose] public section

/-- The fingerprint's weights: `eq(α, i)` for the sixteen coordinates `i`, the bits of `i` low
first. -/
def fingerprintWeights (α : Fin 4 → E) : CMlPolynomialEval E 4 := lagrangeBasis (Vector.ofFn α)

/-- The fingerprint of a bus tuple (§5.2): `π_α(t) = Σ_{i<16} eq(α, i)·t_i`, the weights computed
once. -/
def fingerprint (α : Fin 4 → E) (t : Vector K 16) : E :=
  let w := fingerprintWeights α
  ∑ i : Fin 16, w[i.val] * ofK t[i]

/-- The product of one side of the bus at the challenges `(α, β)`: `Π_{t ∈ P} (β − π_α(t))`. -/
def sideProduct (α : Fin 4 → E) (β : E) (P : Multiset (Vector K 16)) : E :=
  (P.map fun t ↦ β - fingerprint α t).prod

end
end LeanVM.Protocol.Eq4
