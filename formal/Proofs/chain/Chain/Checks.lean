module

import Chain
meta import LeanPCS.Security.Pi1.Protocol
meta import LeanPCS.Security.Recursion
meta import LeanPCS.Spec.Pi2.VerifierSpec

open LeanPCS

open Security Security.Pi1

example (m : Protocol) (i : Input) : ¬ Extracts m i none := by
  simp [Extracts]

example (i : Input) (s : Spec.Bytes) : pi1Attempt i s [] = none := rfl

#guard digest ⟨(Array.range 32).map Nat.toUInt8, by simp⟩ ==
  #v[0x0706050403020100, 0x0f0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918]

#guard soundBudget .verifier 0 < 1 && soundBudget .recorded 0 < 1
#guard Recursion.pi2Bound .values 0 < 1 && Recursion.pi2Bound .block 0 < 1
#guard Pi1.completenessBound 0 < 1 && Recursion.completenessBound .block 0 < 1
