-- New here: π1's quotients are exact and fit (completeness).
module

public import Pi1.Complete.Core.Rel.Quot.Basic
public import Pi1.Complete.Core.Rel.Quot.Values
public import Pi1.Complete.Core.Rel.Quot.Interp
public import Pi1.Complete.Core.Rel.Quot.On
public import Pi1.Complete.Core.Rel.Quot.Div
public import Pi1.Complete.Core.Rel.Quot.Prefix
public import Pi1.Complete.Core.Rel.Quot.Public
public import Pi1.Complete.Core.Rel.Quot.Part
public import Pi1.Complete.Core.Rel.Quot.Sum
public import Pi1.Complete.Core.Rel.Quot.Coord
public import Pi1.Complete.Core.Rel.Quot.Cube
public import Pi1.Complete.Core.Rel.Quot.PartSha3
public import Pi1.Complete.Core.Rel.Quot.Tree
public import Pi1.Complete.Core.Rel.Quot.Leaf

/-!
# The quotients

`c2Of`'s quotients (`Spec.Pi1.Prover.Quotients`) on the honest stacks:

* the novel basis on the points (`Quot.Basic`: `nov_eq_of_eq`, `eq_of_eval_points`, `point_add_of_dvd`);
* the prover's coset evaluations are the polynomial's values (`Quot.Values`: `valuesOnK_getD`, `valuesOnE_getD`);
* the prefix interpolation returns the coefficients (`Quot.Interp`: `interpolatePrefix_eq`);
* a quotient whose pieces are a polynomial's values is that polynomial, its check holds, it fits (`Quot.On`:
  `quotientOn_exact`);
* a numerator vanishing on `V_d` is `Q · w_d` and the pieces off `V_d` are `Q`'s values (`Quot.Div`:
  `div_of_vanishing`, `piece_of_div`); so `prefixQuotient` on such a numerator is exact and fits
  (`Quot.Prefix`: `prefixQuotient_exact`);
* `Q_W`'s public part (`Quot.Public`: `publicQuotient_exact`, `publicQuotient_honest`);
* `Q_W`'s part of a table without lane copies (`Quot.Part`: `constraintPart_exact`, from `JUMP`'s constraints and the
  counters' inverse column), and of `SHA3` with its lane copies (`Quot.PartSha3`: `constraintPartSha3_exact`, through
  the coordinates `y(x)` (`Quot.Coord`, `y_l(ω_i)` the bits of `i`, kernel-checked at `r = 11, 15`) and `shiftedCube`
  (`Quot.Cube`)); `Q_W` the sum of its parts (`Quot.Sum`: `sumParts_ok`).
-/
