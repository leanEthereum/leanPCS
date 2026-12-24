-- New here: the values at `t` the honest prover sends read back, and the bridge to the novel-basis polynomial.
module

public import Pi1.Complete.Core.Rel.Values.Bridge
public import Pi1.Complete.Core.Rel.Values.Layout
public import Pi1.Complete.Core.Rel.Values.Sent
public import Pi1.Complete.Core.Rel.Values.ReadBack
public import Pi1.Complete.Core.Rel.Values.Check
public import Pi1.Complete.Core.Rel.Values.Linearise
public import Pi1.Complete.Core.Rel.Values.Tables
public import Pi1.Complete.Core.Rel.Values.Main
public import Pi1.Complete.Core.Rel.Values.Tuple

/-!
# The values at `t`

The multilinear of basis-`B` coefficients at the digits of `t` is the novel-basis polynomial at `t` (`Bridge`); a
column's blocks in a stack and its value (`Layout`).
-/
