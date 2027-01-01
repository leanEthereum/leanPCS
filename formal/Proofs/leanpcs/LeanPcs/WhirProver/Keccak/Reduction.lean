module

import Spec.Prover.Script
import LeanVM.Protocol.EndToEnd.Complete.Sumcheck
import LeanVM.Prover.Mle
public import Spec.Prover.Mle
public import Spec.Prover.Witness
public import LeanVM.Parameters.MulN
public import LeanVM.Protocol.Keccak.Linear
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import LeanVM.Protocol.Keccak.Multilinear
public import LeanPcs.Protocol.Compile.Prog
public import LeanVM.Protocol.Compile.Spec
public import LeanVM.Protocol.Compile.SpecRules.Basic
public import Mathlib.Tactic.GCongr
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import LeanVM.Protocol.Compile.SpecRules.Bind
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import LeanVM.Protocol.Compile.SpecRules.Leaves
public import LeanVM.Protocol.FieldOracle
public import Spec.Verifier.Keccak
import LeanVM.ToMathlib.Finset
import LeanVM.ToMathlib.List
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash
public import LeanPcs.Protocol.Compile.Prover

/-!
# The equality table at a point of the cube

`eqKernel_getD_lt`: entry `w < 2^n` of `eqKernel pt`, `pt` of `n` coordinates, is `eqAt pt w`.
-/

namespace LeanPcs.WhirProver.KeccakGkr
open LeanVM.Prover

@[expose] public section

section

open LeanVM.Parameters LeanVM.Protocol.Verifier LeanVM.Protocol.KeccakGkr Finset

variable {P : ℕ} {col' col : ℕ → K}

theorem eqKernel_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqKernel pt).getD w 0 = eqAt pt w := by
  rw [eqKernel_getD, ite_eq_left hw]

end

end

end LeanPcs.WhirProver.KeccakGkr
