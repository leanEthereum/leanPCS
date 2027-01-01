/-
  LeanPcs.Field

  Lemmas about sums and products in the fields `K` and `E` of `LeanVM.Parameters.Field` in
  characteristic two.
-/

module

public import LeanVM.Parameters.Field
public import Mathlib.Algebra.CharP.Two
public import LeanVM.Protocol.Keccak.Words
public import LeanVM.Protocol.Whir.Complete.Tables

@[expose] public section

namespace LeanPcs.Field

open LeanVM.Parameters

/-- `x + x = 0` in `E`. -/
theorem add_self_E (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- `x + x = 0` in `K`. -/
theorem add_self_K (x : K) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- `ofK` of a finite sum is the sum of the `ofK`s. -/
theorem ofK_sum {ι : Type*} (s : Finset ι) (f : ι → K) : ofK (∑ i ∈ s, f i) = ∑ i ∈ s, ofK (f i) :=
  map_sum (algebraMap K E) f s

/-- `ofK` of a finite product is the product of the `ofK`s. -/
theorem ofK_prod {ι : Type*} (s : Finset ι) (f : ι → K) : ofK (∏ i ∈ s, f i) = ∏ i ∈ s, ofK (f i) :=
  map_prod (algebraMap K E) f s

end LeanPcs.Field

end
