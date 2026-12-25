-- Copied from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, files `lean_vm/LeanPcs/Protocol/ToCompPoly/Fingerprint.lean`,
-- `ToArkLib/GrandProductPoly.lean` and `Fingerprint.lean`, concatenated, in the namespace `LeanPcs.Protocol.Eq4`:
-- leanVM `3f48028f`'s files of those names state a linear fingerprint on sixteen weights, while π1's bus fingerprints
-- a tuple by the equality kernel at `α ∈ E⁴`. MIT OR Apache-2.0. Copyright (c) 2026 leanerVM Contributors;
-- derived-source notice: Copyright (c) 2026 Leanth Contributors (Verified-zkEVM/leanth 23929f8c,
-- `Leanth/ProofSystem/Logup.lean`).
module

public import LeanPcs.Protocol.ToCompPoly.Multilinear
public import LeanPcs.Protocol.FieldOracle
public import LeanPcs.Common.FieldLaws
public import ToMathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.MvPolynomial.Equiv
public import VCVio.OracleComp.Constructions.SampleableType.Measure

namespace LeanPcs.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S] {n : ℕ}

end
end LeanPcs.Protocol.Eq4

namespace LeanPcs.Protocol.Eq4

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R : Type*} [CommRing R] {n : ℕ}

end
end LeanPcs.Protocol.Eq4

-- From leanerVM `mumbai` 6175f1a0, `lean_vm/LeanPcs/Protocol/Fingerprint.lean`.

/-!
# Fingerprints and the products of the bus

Specification §5.2 (`doc/leanvm/body/05-arithmetization.tex:22-59` at leanVM
`127510d14c98ade4e8a97646c44fa7f1ff5e752d`). A bus tuple is sixteen elements of `K`. The verifier
draws `α ∈ E⁴` and maps a tuple `t` to `π_α(t) = Σ_{i<16} eq(α, i)·t_i` (`fingerprint`), where
`eq(α, i)` is the equality kernel at `α` and the four bits of `i`, low bit first: the tuple read
as a table on four variables and evaluated at `α` (`fingerprintWeights`). It then draws `β ∈ E`, and a side of the
bus with the multiset `P` of tuples has the product `Π_{t ∈ P} (β − π_α(t))` (`sideProduct`).
-/

namespace LeanPcs.Protocol.Eq4

open Spec.Field CompPoly CMlPolynomialEval OracleComp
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
end LeanPcs.Protocol.Eq4
