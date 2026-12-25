/-
  LeanPcs.Protocol.Keccak.Linear

  The round's linear map over `E` and its transpose: bits as `0/1` field elements, `L` on
  vectors, and `⟨w, L v⟩ = ⟨keccakLinearTranspose w, v⟩`.
-/

module

public import LeanPcs.Protocol.Keccak.Bits
import LeanPcs.Field
public import LeanPcs.Common.FieldLaws
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.List.GetD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
import LeanPcs.ToMathlib.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# The linear map over `E` and its transpose

A layer of the reduction (`verify_layer`, `crates/verifier/src/keccak.rs`) moves a claim's
position weights across the round's linear map with `linear_transpose`
(`keccak.rs`, `keccakLinearTranspose`), whose defining property is
`⟨w, L(a)⟩ = ⟨Lᵀ(w), a⟩` (Annex C of leanVM's specification, §`keccak:layer`, step 6). This module proves it:

* `bitE`: a bit as `0` or `1` of `E`; in characteristic two XOR is `+`, AND is `·` and NOT is
  `1 + ·` (`bitE_xor`, `bitE_and`, `bitE_not`);
* `Llin`: `L` on vectors `ℕ → E` (θ is the identity plus two column sums, ρπ a permutation of
  the positions), and `bitE (Lb f j) = Llin (bitE ∘ f) j` (`bitE_Lb`);
* `keccakLinearTranspose_getD`: the verifier's array program in closed form;
* `transpose`: `Σ_j w_j (L v)_j = Σ_j (Lᵀ w)_j v_j` over the `1600` positions, for every `v`.
-/

namespace LeanPcs.Protocol.KeccakGkr

open Spec.Field LeanPcs.Semantics LeanPcs.Protocol.Verifier Finset

@[expose] public section

/-! ## Bits in `E` -/

/-- A bit as a field element. -/
def bitE (b : Bool) : E := if b then 1 else 0

@[simp] theorem bitE_true : bitE true = 1 := rfl
@[simp] theorem bitE_false : bitE false = 0 := rfl

/-! ## The linear map on vectors -/

/-! ## Reindexing sums -/

/-! ## The transpose of θ -/

/-! ## The verifier's transpose in closed form -/

end
end LeanPcs.Protocol.KeccakGkr
