module

public import Spec.Evm.Run
public import Spec.Chacha
public import Spec.Frame.Oracle
public import Spec.Membership.Prover
public import Spec.Membership.Contract
public import Spec.Membership.Index
public import Spec.Membership.Data.Circuit
public import Spec.Membership.Data.Index
public import Spec.Membership.Data.Layout
public import Spec.Pi1.Prover
public import Spec.Pi1.Data.Graph
public import Spec.Pi1.Data.Graph8
public import Spec.Pi1.Data.Shapes
public import Spec.Pi2.Compile
public import Spec.Pi2.Contract
public import Spec.Pi2.Verifier
public import Spec.Pi2.Prover
public import Spec.Pi2.Data.D8tCircuit
public import Spec.Pi2.Data.S32Circuit
public import Spec.Pi2.Data.Setup
public import Spec.Recursion
public import Common.Fast.Arith
public import Fast.Keccak
import Fast.Copy

/-!
# The statement compiled with the fast forms, for the runners

The statement (`Spec/`) is compiled with `K`'s bit-by-bit product, `E`'s product through it and the Keccak round as
loops. Here every definition of `Spec/` that reaches one of them is copied (`Fast/Copy.lean`), callee-first, and
compiled with the fast forms: `K`'s product four bits at a time (`Fast/Field.lean`), Keccak's (`Fast/Keccak.lean`) and
`E`'s product and powers on machine words (`Common/Fast/Arith.lean`). Each copy `f.fast` has `f`'s value, the kernel
checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as `f.fast` where this module is imported: every runner
(`Test/`) imports it, so its compiled code calls the copies. Nothing is trusted beyond the compiler.
-/

@[expose] public section

fast_copy_modules_complete Spec
