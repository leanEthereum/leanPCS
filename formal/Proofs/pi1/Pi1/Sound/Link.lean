-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Sound.Link.Bound
public import Pi1.Sound.Link.Cost
public import Pi1.Sound.Link.Glue
public import Pi1.Sound.Link.First
public import Pi1.Sound.Link.Shapes

/-!
# π1's instance of the Fiat–Shamir chain

The chain specification of a laid-out chain program (`Link.Spec`), the trace of its successful run in a recorded
game (`Link.Ok`, `Link.Trace`, `Link.Facts`), π1's accepted verifier traced through the code link (`Link.Verifier`),
its chunks and chain (`Link.Chunks`), and the rounds' bound from π1's instance (`Link.Rounds`, `Link.Bound`:
`Parts`, `roundsBound_of`).
-/
