module

public import Test.Fast.Field
public import Fast.Keccak
public import Spec.Evm.Run
public import Spec.Chacha
public import Spec.Frame.Oracle
public import Spec.Schemes.LeanPcsProver
public import Spec.Verifier.RingSwitch
public import Spec.Membership.Domain
import Fast.Copy

/-!
# The statement compiled with the fast forms: the frame, the EVM, ChaCha12 and leanPCS

The statement (`Spec/`) is compiled with `K`'s bit-by-bit product and the Keccak round as loops. Here every definition
of the modules below that reaches one of them is copied, callee-first, and compiled with the fast forms: `K`'s and `E`'s
products and inverses on `mulK` (`Test/Fast/Field.lean`) and Keccak's (`Fast/Keccak.lean`). The modules after this one
(`Pi1`, `Membership`, `Pi2`) copy the rest; every runner (`Test/`) imports the one it needs. Each copy `f.fast` has `f`'s value, the kernel checks `f = f.fast`, and a `@[csimp]` lemma compiles `f` as
`f.fast` where this module is imported (`Fast/Copy.lean`).
-/

@[expose] public section

fast_copy_modules_complete Spec
