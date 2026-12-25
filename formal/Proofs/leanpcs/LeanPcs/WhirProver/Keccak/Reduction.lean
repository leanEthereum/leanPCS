module

import Spec.Prover.Script
import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.WhirProver.Mle
public import Spec.Prover.Mle
public import Spec.Prover.Witness
public import LeanPcs.MulN
public import LeanPcs.Protocol.Keccak.Linear
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import LeanPcs.Protocol.Keccak.Multilinear
public import LeanPcs.Protocol.Compile.SpecRules.Leaves
public import LeanPcs.Protocol.FieldOracle
public import Spec.Verifier.Keccak
import LeanPcs.ToMathlib.Finset
import LeanPcs.ToMathlib.List
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash

/-!
# The equality table at a point of the cube

`eqKernel_getD_lt`: entry `w < 2^n` of `eqKernel pt`, `pt` of `n` coordinates, is `eqAt pt w`.
-/

namespace LeanPcs.WhirProver.KeccakGkr

@[expose] public section

section

open Spec.Field LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakGkr Finset

variable {P : ℕ} {col' col : ℕ → K}

theorem eqKernel_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqKernel pt).getD w 0 = eqAt pt w := by
  rw [eqKernel_getD, ite_eq_left hw]

end

end

end LeanPcs.WhirProver.KeccakGkr
