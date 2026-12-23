-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Stack.Mapping
public import Pi1.Stack.Setup
public import Pi1.Stack.Basis
public import Pi1.Stack.SetupValue
public import Pi1.Sound.Stack
public import Pi1.Sound.Decode

/-!
# `C1`'s words, the Keccak VM's stack, the decoding

`Pi1.Stack.Mapping` (`C1`'s words as the Keccak VM's stack), `Pi1.Sound.Stack` (round `0`'s relation `RelK`),
`Pi1.Sound.Decode` (the witness decoded from `C1`'s words, the first link), `Pi1.Stack.Setup` (the setup's words
read back as its blocks), `Pi1.Stack.Basis` (the basis-`B` coefficients interpolate their values; the setup's
address block at `ω_i`), `Pi1.Stack.SetupValue` (the setup's tuple block at a slot and `ω_i`).
-/
