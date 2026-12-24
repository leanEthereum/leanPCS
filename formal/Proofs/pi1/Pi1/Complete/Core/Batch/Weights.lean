-- New here: each weight table the prover writes is its claim's weight on the batch's cube (WP-π1c, core fork D2).
module

public import Pi1.Complete.Core.Batch.Weights.OnCube

/-!
# The weight tables on the cube

`Spec.Pi1.Prover.weightTable` against the verifier's `weightAtE` at the cube's points (fork D's `WeightsOnCube`):

* `Weights/Ring.lean`: the prover's ring-switch map (`ringCoefficients`, `linearImages`, `applyLinear`) is
  `Φ(x) = Σ_k d_k x^(2^k)` of the map's tower-order coefficients (`ringCoefficients_getD`,
  `applyLinear_linearImages`), and at an eq product of a cube point the verifier's weight (`phi_eqProd`);
* `Weights/Table.lean`: a weight table's word is the sum of its terms' entries, its eq-table cache sound
  (`weightTable_getD`);
* `Weights/Entry.lean`: on a good layout (`LayoutGood`) a term's entry is its contribution `Pi1.Ids.contrib` at the
  cube point, for the terms read as written (`TermGood`): **`weightTable_cube`**;
* `Weights/Layout.lean`: π1's layouts are good at every shape (`layoutGood_layoutsOf`);
* `Weights/OnCube.lean`: **`weightsOnCube_of`**, **`weightsOnCube_layoutsOf`** (at the reference shapes, from the
  claims' `TermGood`), and the batch's side conditions (`vars_layoutsOf`, `limbsSmall_layoutsOf`, `slotsShortIn_of`,
  `batchVars_shapes`).
-/
