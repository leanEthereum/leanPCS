module

public import Pi2.Eval.Circuit.Graph

/-!
# `Pi2.Circuit.Expand`: the definitions of the evaluated checks

The definitions of `Pi2.Circuit.Expand` that `pi1-witness-check` evaluates, without the proofs about them
(which stay in `Pi2.Circuit.Expand`), so that the runner compiles no proof module.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Record
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Parameters Spec.Pi1

variable (iv P S : Spec.Bytes)

/-- An element node: not a seed or a hash. -/
def isElemOf (g : Graph) (j : Nat) : Bool := !isHashNode (g.nodes.getD j default)

/-- **The graph is typed** (`compile.rs`'s `assert_typed`): every node reads earlier nodes; sums, products, bit fields
and ring weights read elements; a ring weight's kernel has `2n + 6` operands (six stages). -/
def typedOk (g : Graph) : Bool :=
  (List.range g.nodes.size).all fun i ↦
    let n := g.nodes.getD i default
    (nodeReads g n).all (· < i) &&
      match n with
      | .add a b | .mul a b => isElemOf g a && isElemOf g b
      | .bits v _ _ => isElemOf g v
      | .ringWeight k m => (g.kernels[k]!).length == 2 * m + 6 && (g.kernels[k]!).all (isElemOf g)
      | _ => true

end Pi2.Circuit

end
