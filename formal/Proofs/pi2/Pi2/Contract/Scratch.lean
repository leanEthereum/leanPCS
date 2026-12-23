import Pi2.Contract.Replay
import Pi2.Contract.Data.S32Spec
open Spec Spec.Pi2 LeanVM.Parameters Pi2.Contract Base.Evm
def LL := Spec.Pi2.Data.s32Nodes0.toList ++ Spec.Pi2.Data.s32Nodes1.toList ++ Spec.Pi2.Data.s32Nodes2.toList ++ Spec.Pi2.Data.s32Nodes3.toList ++ Spec.Pi2.Data.s32Nodes4.toList ++ Spec.Pi2.Data.s32Nodes5.toList
#eval (verifyR (Index.of LL) Pi2.Contract.Data.s32Spec).map fun (r, s) => (r.witness, r.witness2, r.quotient, r.setup, r.head.hashes, r.head.witnessRoot, r.head.quotientRoot, r.head.witnessOod, r.head.quotientOod, s.cursor, s.nonzero)
#eval Spec.Pi2.Data.s32Graph.claims.map fun c => (repr c.rootHead, repr c.ood, c.point.length)
#eval (Spec.Pi2.Data.s32Graph.inputLen, Spec.Pi2.Data.s32Graph.given, Spec.Pi2.Data.s32Graph.nonzero)
