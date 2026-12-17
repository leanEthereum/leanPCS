-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (v5z, `docs/LEAN_V5Z_PLAN.md` WP-A).
import ZkAlg.Frobenius
import ZkAlg.Lemma4
import ZkAlg.Cube
import ZkAlg.Separation
import ZkAlg.Novel
import ZkAlg.Bridge
import ZkAlg.Axioms

/-!
# `ZkAlg`: the algebra of zero knowledge over plain WHIR (WP-A of `docs/LEAN_V5Z_PLAN.md`)

Over abstract finite fields `K ⊂ E` with `[E : K] = 3` (`V5zCore.CubicOver`), as `docs/ZK_PLAIN_WHIR.md` uses them;
the bridge carries it to mumbai's `K = BF64`, `E = BF64.Ext3` and `V5zCore`'s tables.

| File | What |
|---|---|
| `Frobenius.lean` | `frob` (`x ↦ x^|K|`, `E →ₐ[K] E`), `frob^[3] = id`, fixed points `= K`; `trK : E →ₗ[K] K` (`ofK (trK x) = x + φ x + φ² x`), nondegenerate; every `K`-form is `trK (θ ·)`; a trace-dual basis |
| `Lemma4.lean` | Lemma 4 (a) `combo_surjective`; (c) `span_rel_eq_annih` (unconditional) |
| `Cube.lean` | `cubeEq`, `prodW`, `mle`; the split `mle_append` (lane–in-lane), `tensor`, `mle_tensor`; `mle_prod_sub`; `bitsOf`, `bitsOf_add`, `bitsEquiv`, `ofIdx` |
| `Separation.lean` | Lemma 4 (b) `linearIndependent_cubeEq`; `frob_iter_cubeEq`, `mleK`, `mleK_pi_surjective(_of_separated)`; (N1)/(N2) `mleK_surjective_of_two` |
| `Novel.lean` | `novel` (a lane at a point), `novel_top` (`h`), `novel_tensor`; `laneEval`, `GQ`, `tensor_mem_GQ`; (N4) `exists_GQ_values(_of_separated)` |
| `Bridge.lean` | `Table.eval_eq_mleK`, `Table.eval_append` (a table's lane–in-lane split), `ofIdx_append` |
| `Axioms.lean` | the axiom checks |
-/
