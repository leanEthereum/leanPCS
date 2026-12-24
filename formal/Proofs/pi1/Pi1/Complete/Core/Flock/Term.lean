-- New here: Flock's terminal and its ring-switch claim on the honest prover.
module

public import Pi1.Complete.Core.Flock.Term.Fold
public import Pi1.Complete.Core.Flock.Term.Defs
public import Pi1.Complete.Core.Flock.Term.Marginal
public import Pi1.Complete.Core.Flock.Term.ZFold
public import Pi1.Complete.Core.Flock.Term.Ring
public import Pi1.Complete.Core.Flock.Term.Rows
public import Pi1.Complete.Core.Flock.Term.Eq

/-!
# Flock's terminal and the slices' meaning

* **The slices' meaning** (`Term/Ring`): the lincheck's slices are `z`'s bit tables folded at Flock's point
  (`slices_getD`), so the ring switch's target of them is `Σ_k d_k ẑ(φ^k(p))` (`target_honest`), and Flock's relation
  of `reduce` holds on `C1`'s words whose `q_flock` block is `z` (`ringInnerHolds_honest`, `ringInnerHolds_dep`:
  `RingInnerHolds`).
* **The structured terminal** (`Term/Eq`): the verifier's structured terminal against the slices is the honest
  column marginal folded against them (`termEq_len`, `termEqL_holds`), the prover's rows being the Keccak-f block's
  (`Term/Rows`: `rows_perm`) and its row weights the terminal's (`rowWeights_getD`).
* The parts: the lincheck's top folds (`Term/Fold`), `z` folded at the instance point (`Term/ZFold`), the column
  marginal on `N` positions (`Term/Defs`, `Term/Marginal`), entry by entry.
-/
