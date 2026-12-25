/-
  LeanPcs.Protocol.Field

  The proof system's columns over `K` and `E`, and the size of the challenge field.
-/

module

public import LeanPcs.Common.FieldLaws
public import LeanPcs.Field
public import CompPoly.Multilinear.Basic

/-!
# Fields for the proof system

The columns take values in `K` and the challenges in `E`, the cubic extension of `K`
(`Spec.Field`).

* `Column n`: the value table of a `K`-multilinear on `n` variables, the stack's content.
* `Spec.Field.E.card`: `Fintype.card E = 2^192`, the one cardinality fact every error bound rewrites with.

The instances that make them usable by ArkLib's oracle-reduction framework, the uniform samplers
and the inner-product oracle on a column, are in `LeanPcs.Protocol.FieldOracle`.
-/

namespace LeanPcs.Protocol

open Spec.Field CompPoly

@[expose] public section

/-! ## Columns -/

/-- A column of height `2^n`: the values of a `K`-multilinear on the cube, low bit first. A
structure rather than an abbreviation so that its oracle interface (`innerProductOracle`) does not
overlap ArkLib's position-query interface on `Vector`. -/
structure Column (n : ℕ) where
  /-- The value table, CompPoly's hypercube representation. -/
  values : CMlPolynomialEval K n

end
end LeanPcs.Protocol
