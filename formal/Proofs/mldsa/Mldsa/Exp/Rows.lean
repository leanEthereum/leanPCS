-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Exp.Order
public import Mldsa.Bits.Gadgets

/-!
# The rows the exponent gadgets use, over `K`

Membership's gate `V = Y + C + X·C` (`Mldsa.Bits.gate`) on the rows of `gadgets.rs` that the exponent integers use,
as equations on cell values:

- `mul(a, b) = (a, b, b)` gives `a·b` (`gate_mul`); `sqr(a) = (a, a, a)` gives `a²` (`gate_sqr`);
- the **factor row** of a bit `b` of weight `w`, `(b, g^w, g^w + 1)`, gives `1 + b(g^w + 1)` (`factor`), which is
  `g^w` when `b = 1` and `g^0 = 1` when `b = 0` (`factor_eq`; a bit cell, `v² = v`, is `0` or `1`:
  `Mldsa.Bits.isBit_of_mul_self`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Exp

open Spec.Field LeanPcs.Common
open Mldsa.Bits (gate)

/-- `mul(a, b)`, the row `(a, b, b)`, outputs `a·b`. -/
theorem gate_mul (a b : K) : gate a b b = a * b := by
  rw [gate, CharTwo.add_self_eq_zero, zero_add]

/-- `sqr(a)`, the row `(a, a, a)`, outputs `a²`. -/
theorem gate_sqr (a : K) : gate a a a = a * a := gate_mul a a

/-- The factor row of a bit `b` of weight `w`: `(b, g^w, g^w + 1)`, output `1 + b(g^w + 1)`. -/
def factor (b : K) (w : ℤ) : K := gate b (gz w) (gz w + 1)

/-- The factor of a bit is `g^(w·b)`: `g^w` if `b = 1`, `g^0` if `b = 0`. -/
theorem factor_eq {b : K} (hb : b * b = b) (w : ℤ) : factor b w = gz (if b = 1 then w else 0) := by
  rcases Mldsa.Bits.isBit_of_mul_self hb with rfl | rfl
  · rw [ite_eq_right zero_ne_one, gz_zero, factor, gate, zero_mul, add_zero, ← add_assoc,
      CharTwo.add_self_eq_zero, zero_add]
  · rw [ite_eq_left rfl, factor, gate, one_mul, add_assoc, CharTwo.add_self_eq_zero, add_zero]

end Mldsa.Exp

end
