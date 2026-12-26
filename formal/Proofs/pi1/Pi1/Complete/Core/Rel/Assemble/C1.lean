-- New here: `C1`'s honest reads at `t` and the constraint relation (completeness).
module

public import Pi1.Complete.Core.Rel.Assemble.C1.Block
public import Pi1.Complete.Core.Rel.Assemble.C1.Sent
public import Pi1.Complete.Core.Rel.Assemble.C1.Constraint

/-!
# `C1` read back, and the constraint relation

`C1`'s honest columns read back at the digits of `t` (`Block`), the honest parts' sent values (`Sent`), and the
honest constraint relation from them and the exact quotients (`Constraint`: `constraint_holds_honest`,
`constraint_piece`), given the value the verifier reads for the constraint quotient.
-/
