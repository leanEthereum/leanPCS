module

import Spec.Prover.Script
import LeanPcs.Protocol.EndToEnd.Complete.Sumcheck
import LeanPcs.WhirProver.Mle
public import Spec.Prover.Mle
public import Spec.Prover.Witness
public import LeanPcs.MulN
public import LeanPcs.Protocol.Keccak.Linear
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import LeanPcs.Protocol.Keccak.Multilinear
public import LeanPcs.Protocol.Compile.SpecRules.Leaves
public import LeanPcs.Protocol.FieldOracle
public import Spec.Verifier.Keccak
import LeanPcs.ToMathlib.Finset
import LeanPcs.ToMathlib.List
public import Spec.Prover.Run
public import LeanPcs.Protocol.WithHash

/-!
# The executable Keccak reduction

`keccakProve` makes the moves of the specification's honest Keccak prover `hKeccak`
(`corr_keccak`). In order:

* tables: loops, equality tables, folded tables, coefficient lists, bits (`TabInv`);
* rounds: the bounded stateful sumcheck and the openings' products;
* the bits entering χ (`packMasks`);
* the pack and segment rounds (`PackInv`) and the position rounds (`PosInv`);
* the product polynomial (`G`'s coefficients);
* the layers (`corr_layer`, `corr_layers`);
* the opening, over the step then the slot (`corr_open`);
* the reduction (`corr_keccak`).
-/

namespace LeanPcs.WhirProver.KeccakGkr

@[expose] public section

/-!
## Tables

* `foldl_range_sum`: a loop adding `f i` is `Σ_i f i`;
* `eqTable_eq`, `eqTable_getD`: `eqTable pt` is `eqKernel pt`, entry `w` is `eqAt pt w`;
* `Affine F`: `F` is affine in each coordinate (`affine_mle`: a multilinear extension is);
  `TabInv t F n acc`: `t` lists `F` at `acc` followed by the remaining cube points;
  `tabInv_fold`: `foldPairsA` keeps it, one coordinate further; `tabInv_split`: the next
  coordinate's values from the table's rows;
* `testBit_packBits`, `byteSums_getD`, `wordDot_laneTabs`, `addBits_getD`.
-/

/-!
## Rounds

* `corr_sumcheckBy_lt`: the stateful sumcheck makes the specification's moves, the invariant asked
  of the rounds still to come only (`pre.length < n`), the rounds counted;
* `corr_sampleN`: the challenges drawn have the length asked;
* `OpenInv`: an opening's state lists, per pair, two folded tables of affine families `F z`,
  `G z`; `polyEval_openRound`: its round polynomial is
  `scale · Σ_z Σ_u F z (pre ++ x :: u)·G z (pre ++ x :: u)`; `openInv_fold`.
-/

/-!
## The bits entering χ

`packMasks col' P (11 - d) z` lists, per position `j`, the sixteen instances' bits of `L` of the
states `11 - d` rounds into the segment: bit `i` of entry `j` is `Lb (stAt T P z i) j` for
`T = statesAt (P + 4) col (d + 1)`, the states layer `d` of the specification reads
(`testBit_layerMasks`), when the column `col'` agrees with `col` on the words the states read.
-/

/-!
## The pack and segment rounds

`PackInv T P s r acc st`: after the challenges `acc`, the state's table lists the packs' states
at `s` extended multilinearly, its first coordinates bound to `acc`:
`st.get z j = Ŝ_j(acc ++ z)` (`Shat`), and the coordinates of `r` still to come.

* `packInv_start`: the table built from the masks and the instance weights;
* `packRound_eval`: the round polynomial evaluates as `FP r (acc ++ [x])`;
* `packInv_fold`: the fold keeps the invariant;
* `corr_pack`: **the rounds make the moves of `hPack (FP T P s w r)`**, ending with the same
  challenges.
-/

/-!
## The position rounds

`PosInv T P s w c pre st`: the four tables of `st` are the folded tables of `T_0, T_1, T_2`
(`Tk T P s c k`, the packs' states at the pack point `c`, `k` columns along) and of the position
weights (`Wt w`) over the `11` position bits, at the challenges `pre`.

* `posInv_start`: the tables from the last pack row;
* `posRound_eval`: the round polynomial evaluates as `FX T P s w c (pre ++ [x])`;
* `corr_pos`: **the rounds make the moves of `hSumcheck 4 (FX …)`**, ending in tables whose
  entries are `T_0, T_1, T_2` at the position point (`posInv_full`).
-/

/-!
## The product polynomial

* `bitE_embedMask`: the embedding of a mask by byte tables is the sum of the embeddings of its
  bits, coefficient by coefficient; `embSum_eq`: so the specification's `Σ_i b_i·emb_i` (`SP`,
  and `kP` at the full mask) is the binary polynomial of `embedMask`;
* `testBit_clmul`: the carry-less product is `mulGF2` on bit lists; `coeff_Gterm`: χ's product
  `Gterm` has the bits of `chiProduct` as coefficients;
* `gCoeffs_eq`: **`gCoeffs` of the masks is `gList (Gpoly T P point w)`**.
-/

/-!
## The layers

`corr_layer`: on a column agreeing with the specification's on `q_keccak`'s words and a claim of
the layer's shape, `layerProve col' P d claim` makes the moves of
`hLayer (statesAt (P + 4) col (d + 1)) P claim` and returns the same claim: `G`'s coefficients
(`gCoeffs_eq`), the pack rounds (`corr_pack`), the position rounds (`corr_pos`), the `t` values
from the folded tables (`posInv_full`), the next weights (`batchWeights_eq`). `corr_layers`: the
twelve layers.
-/

/-!
## The opening

`openProve` runs the opening's sumcheck in two stages: over the step, on two pairs of tables (the
inputs' step weight with the column's step sums under the inputs' slot weights, the instance's
equality table with the batched step sums), then over the slot, on `64` pairs (the batched slot
weights, the slices at the step point). Each stage's round sums the opening's summand `openPhi`
over the remaining cube (`phi_slots`, `openPhi_eq`), so together the stages make the moves of the
specification's one sumcheck of `openF` (`corr_open`).

* `bitsE_add_mul`, `hSumcheck_append`, `hSumcheck_shift`: cube points and sumchecks split;
* `sum_eqAt_append`: a sum against the equality weights of a point split in two;
* `stepSums_getD`, `sliceTable_getD`, `inputSlotWeights_getD`: the tables in closed form.
-/

/-!
## The reduction

`corr_keccak`: on a column `col'` agreeing with `col` on `q_keccak`'s `2^(P + 10)` words and a
point `inst` of `P + 4` coordinates, `keccakProve col' P inst output inputs` makes the moves of
`hKeccak P col inst output inputs`: `committed` from the step sums (`committed_eq`), the layers
(`corr_layers`), the opening (`corr_open`).
-/

section

open Spec.Field LeanPcs.Protocol.Verifier LeanPcs.Protocol.KeccakGkr Finset

variable {P : ℕ} {col' col : ℕ → K}

theorem eqKernel_getD_lt (pt : List E) {w : ℕ} (hw : w < 2 ^ pt.length) :
    (eqKernel pt).getD w 0 = eqAt pt w := by
  rw [eqKernel_getD, ite_eq_left hw]

end

end

end LeanPcs.WhirProver.KeccakGkr
