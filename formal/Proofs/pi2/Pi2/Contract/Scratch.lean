import Pi2.Contract.Replay
import Pi2.Contract.Data.D8tSpec

open Spec Spec.Pi2 LeanVM.Parameters Pi2.Contract Base.Evm
set_option profiler true
set_option maxHeartbeats 0
#eval (verifyR (Index.of (Spec.Pi2.Data.d8tNodes0.toList ++ Spec.Pi2.Data.d8tNodes1.toList ++ Spec.Pi2.Data.d8tNodes2.toList)) Pi2.Contract.Data.d8tSpec).map fun (r, s) => (r.witness, s.nonzero)
theorem x : (verifyR (Index.of (Spec.Pi2.Data.d8tNodes0.toList ++ Spec.Pi2.Data.d8tNodes1.toList ++ Spec.Pi2.Data.d8tNodes2.toList)) Pi2.Contract.Data.d8tSpec).isSome = true := by decide +kernel
