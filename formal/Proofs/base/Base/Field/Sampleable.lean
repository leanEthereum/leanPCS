-- Ported from b928045d:formal/legacy/Field/Sampleable.lean (this repository; MIT OR Apache-2.0, see AGENTS.md). The samplers are
-- leanerVM `mumbai`'s (`lean_vm/LeanVM/Protocol/Field.lean`, MIT OR Apache-2.0), restated on `Primitives.F64`, `Primitives.F192`.
-- Changes: module style; `VCVio.OracleComp.Constructions.SampleableType.Basic`.
module

public import Base.Field.F192
public import VCVio.OracleComp.Constructions.SampleableType.Basic

@[expose] public section

/-!
# Uniform sampling of `F64` and `F192`

`F64` as the `2^64` bit patterns of a uniform `Fin (2^64)`; `F192` as three independent uniform
limbs. Neither enumerates its field.
-/

namespace Primitives

/-- `F192` as its three limbs. -/
def limbsEquiv : Vector F64 3 ≃ F192 where
  toFun v := CompPoly.Extension.Ext.ofVector (P := BF64.ext3Params) v
  invFun x := CompPoly.Extension.Ext.coeffs (P := BF64.ext3Params) x
  left_inv _ := rfl
  right_inv _ := rfl

end Primitives
