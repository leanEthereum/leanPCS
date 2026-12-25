/-
  LeanPcs.Protocol.ToCompPoly.BitProductTable

  Hypercube tables whose entries factor over the bits of the index, and their multilinear
  extension, which factors over the coordinates. Candidate for CompPoly.
-/

module

public import CompPoly.Multilinear.Basic

/-!
# Tables that factor over the index bits

`bitProductTable f` has, at index `i`, the product over the coordinates `k` of `f k b`, where `b`
is bit `k` of `i`. Its multilinear extension at `x` is the product over `k` of the one-variable
interpolants `(1 - x_k) * f k false + x_k * f k true` (`evalMle_bitProductTable`): a product
over the cube's coordinates never needs the `2 ^ n` entries. Over an arbitrary commutative
ring. Candidate for CompPoly, beside `CompPoly.Multilinear.Basic`. Nothing here transcribes a
source.

Two tables of this shape:

* the Lagrange basis `lagrangeBasis w`, whose extension CompPoly writes as the equality kernel
  (`eqTilde_eq_prod`);
* the geometric table `powersTable a n`, entry `i` being `a ^ i`
  (`powersTable_eq_bitProductTable`, from the binary expansion `pow_eq_prod_testBit`), whose
  extension is `∏ k, ((1 - x_k) + x_k * a ^ 2 ^ k)` (`evalMle_powersTable`).

Coordinate `k` is bit `k` of the index, low bit first, so the order of the coordinates is part
of every statement.
-/

namespace LeanPcs.Protocol

open CompPoly CMlPolynomialEval

@[expose] public section

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The geometric table: entry `i` is `a ^ i`. -/
def powersTable (a : R) (n : ℕ) : CMlPolynomialEval R n :=
  Vector.ofFn fun i ↦ a ^ i.val

end
end LeanPcs.Protocol
