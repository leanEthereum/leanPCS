/-
  LeanPcs.WhirProver.Ntt

  The additive NTT computes the encoder of the binary Reed-Solomon code: the executable
  committed words are the specification's, at every position.
-/

module

public import Spec.Prover.Ntt
public import LeanVM.Protocol.Whir.Complete.Encoding
import LeanPcs.Field
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.Array
public import LeanVM.Prover.Ntt
public import LeanPcs.Protocol.Compile.Prog

/-!
# The additive NTT is the encoder

* `hatAt_eq`: the table of `Ŵ_c(e_m)` (by the recurrence `W_{c+1}(a) = W_c(a)·(W_c(a) +
  W_c(e_c))`) gives `Ŵ_c(x_n)` by additivity.
* `ntt_getD`: the transform's entry at `p < 2^(κ+R)` is `encKAt κ msg p`. The invariant
  (`stageVal`): after the variables `κ-1, …, i` are folded, position `p` holds the lane
  `p mod 2^i` of the message folded at `Ŵ_i(x_p), …, Ŵ_{κ-1}(x_p)` in the monomial basis
  (`mono`); a stage keeps it (`stageVal_step`) because `Ŵ_m` is additive and vanishes on `U_m`,
  and `Ŵ_i(e_i) = 1`.
* `ntt_getD'`: past the domain, the transform's array reads `0`, as the specification's words
  hold there.
* `stackWordFast_eq`: the executable stack word is `stackWord μ R q` at every position, for the
  stack array `q.values.toArray`; `levelWordFast_eq`: the executable level word is
  `levelWord κ k R g` at every position.
-/


open LeanVM.Prover

namespace LeanPcs.WhirProver.Enc
open LeanVM.Prover

open LeanVM.Parameters LeanPcs.Protocol LeanPcs.Field
  LeanVM.Protocol.Whir LeanVM.Protocol.Whir.Complete LeanVM.Protocol
open Finset LeanVM.Protocol.EndToEnd

@[expose] public section

/-! ## Arrays -/


/-! ## The subspace polynomials on the basis -/









/-! ## The monomial-basis fold -/








/-! ## The subspace polynomials on positions -/





/-! ## The stages -/




/-! ## The sum over the cube -/



/-! ## The transform -/







/-! ## The stack's word -/


/-- The stack word at `64` lanes, lane by lane. -/
theorem stackWordFast_eq_range (μ R : ℕ) (stack : Array K) (p : ℕ) :
    stackWordFast μ R 64 stack p =
      (List.range 64).map fun u ↦ ((stackCodes μ R 64 stack).getD u #[]).getD p 0 := by
  have hs : (stackCodes μ R 64 stack).size = 64 := by simp only [stackCodes, Array.size_ofFn]
  simp only [stackWordFast, stackWordFast.stackWordOf]
  refine List.ext_getElem (by simp [hs]) fun i _ h ↦ ?_
  have hi : i < (stackCodes μ R 64 stack).size := by simpa [hs] using h
  simp [Array.getD_eq_getD_getElem?, hi]


/-! ## The level words -/







end
end LeanPcs.WhirProver.Enc
