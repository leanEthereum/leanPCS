module

public import Pi2.Complete.Iface
public import Pi2.Complete.Algebra
public import Pi2.Complete.Algebra.BlockFacts
public import Pi2.Complete.Witness

/-!
# π2's completeness

`Pi2.Complete.Iface`: the honest prover's parts and the facts each gives (`AlgebraFacts`). `Pi2.Complete.Algebra`:
`AlgebraFacts .values` (`algebraFacts_values`). `Pi2.Complete.Algebra.BlockFacts`: `AlgebraFactsBlock`
(`algebraFactsBlock`). `Pi2.Complete.Witness`: the plan's witness facts from the evaluated checks (`hashPorts`,
`reads_honest`, `satAll_honest`).
-/
