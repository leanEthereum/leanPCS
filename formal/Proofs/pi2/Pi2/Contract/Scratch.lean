import Pi2.Contract.Replay
import Pi2.Contract.Data.D8tSpec
open Spec Spec.Pi2 LeanVM.Parameters Pi2.Contract Base.Evm
def LL := Spec.Pi2.Data.d8tNodes0.toList ++ Spec.Pi2.Data.d8tNodes1.toList ++ Spec.Pi2.Data.d8tNodes2.toList
#eval (verifyR (Index.of LL) Pi2.Contract.Data.d8tSpec).map fun (r, s) => (r.witness, r.quotient, r.setup, r.head.hashes, r.head.witnessRoot, r.head.quotientRoot, r.head.witnessOod, r.head.quotientOod, s.cursor, s.nonzero)
