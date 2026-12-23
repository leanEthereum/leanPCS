import Pi2.Contract.Replay
open Spec Spec.Pi2 Pi2.Contract Base.Evm Spec.Evm
set_option profiler true
set_option profiler.threshold 50
set_option maxHeartbeats 0
def LL := Spec.Pi2.Data.d8tNodes0.toList ++ Spec.Pi2.Data.d8tNodes1.toList ++ Spec.Pi2.Data.d8tNodes2.toList
theorem x : (verifyR (Index.of LL) (referenceInstance .values).spec).isSome = true := by decide +kernel
