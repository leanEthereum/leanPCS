-- Ported from b928045d:formal/legacy/QuotientSecurity/CantorExists.lean: leanVM module style, imports renamed to `Base.*`,
-- declarations unchanged. Its origin, as the legacy header gave it:
-- Adapted from leanVM (https://github.com/leanEthereum/leanVM), branch PCS-openings-aggregation, commit 651453c6,
-- file formal/quotient/QuotientSecurity/CantorExists.lean. MIT OR Apache-2.0; see AGENTS.md.
module

public import Base.QuotientSecurity.Cantor
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

/-!
# A Cantor basis exists

In a field of `2^64` elements, `S` applied 64 times is `x ↦ x^(2^64) + x`, which is zero. So the
kernels of the iterates of `S` grow by a factor of exactly two at each step, and an element of
the `n`-th kernel outside the one before gives a Cantor basis of `n` vectors, for every `n` up
to 64. A ring homomorphism carries it to any larger field, such as the cubic extension.
-/

set_option linter.unusedSectionVars false

open Finset

namespace QuotientSecurity

variable {F : Type*} [Field F] [CharP F 2]

variable [Fintype F] [DecidableEq F]

omit [Fintype F] [DecidableEq F] in
/-- A ring homomorphism carries a Cantor basis to the larger field. -/
def CantorBasis.map {E : Type*} [Field E] {n : ℕ} (B : CantorBasis F n) (f : F →+* E) :
    CantorBasis E n where
  β := fun k => f (B.β k)
  zero := by rw [B.zero, map_one]
  succ := fun k hk => by
    have := congrArg f (B.succ k hk)
    simpa [sq] using this

end QuotientSecurity

end
