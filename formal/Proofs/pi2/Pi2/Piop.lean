module

public import Pi2.Piop.Basic
public import Pi2.Piop.Pole
public import Pi2.Piop.Fold
public import Pi2.Piop.Copy
public import Pi2.Piop.Vanishing
public import Pi2.Piop.Layout
public import Pi2.Piop.Quotient
public import Pi2.Piop.Fraction
public import Pi2.Piop.FormulaPoly
public import Pi2.Piop.Groups
public import Pi2.Piop.Subspace
public import Pi2.Piop.Indicator
public import Pi2.Piop.Constants
public import Pi2.Piop.Runs
public import Pi2.Piop.Pushes
public import Pi2.Piop.Values
public import Pi2.Piop.Setting
public import Pi2.Piop.Identity
public import Pi2.Piop.Relation
public import Pi2.Piop.Gamma
public import Pi2.Piop.Multilinear
public import Pi2.Piop.Sumcheck
public import Pi2.Piop.Solve
public import Pi2.Piop.Theta
public import Pi2.Piop.ThetaSpec
public import Pi2.Piop.S32
public import Pi2.Piop.SumPlan
public import Pi2.Piop.BlockForm
public import Pi2.Piop.Block

/-!
# π2's PIOP

The soundness of π2v10's PIOP at the polynomial level, both folds (D8t's fold values, S32's sumcheck), in counting form
(each round: at most so many bad challenges), for the soundness proof to compose with leanPCS's extraction and the
Fiat–Shamir layer. `Pi2.Piop.Relation` lists the rounds.
-/
