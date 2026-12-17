-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O at the opening's coins: `CoinsUniform` for `honestG`).
import PlainZkTable.PrefixWhir

/-!
# The coins of an opening over a permutation (`coinsAt`)

`coinsOf L nq p z` reads the run's coins off its final state: the opening's path over the run's edges (`edgeF`), at a
table of the run (`runTable`) and the leaf digests it was started on (`startDigests`). **`coinsAt L nq p F t dg`** is
the same path over any function `F`, at a given table `t` and leaf digests `dg`; `coinsOf` is `coinsAt` at the final
state's edges, table and digests (`coinsOf_eq_coinsAt`, by definition).
-/

namespace V5zCore.PlainZkTable

open LeanVM LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient E2ECompleteness.Pcs WhirView

noncomputable section

/-- **The coins of the opening of `t` at `p`, over `F`, the prover started on the leaf digests `dg`.** -/
def coinsAt (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (F : KeccakState → KeccakState) (t : Table L.n)
    (dg : Fin (nLeaves L) → Digest) : OpenCoins L.n 1 nq :=
  let tree := hybTree F L.n t (Array.ofFn dg)
  let zo := oodPoint F L.n ⟨tree.root, 0⟩
  let com : Commitment := ⟨tree.root, tableEval t.toArray zo⟩
  let point := List.ofFn (L.point p)
  pathCoins L.n nq zo (openTrace F nonceFuel tree t.toArray com ⟨point, tableEval t.toArray point⟩)

theorem coinsOf_eq_coinsAt (L : Layout) (nq : ℕ) (p : Fin L.dv → E) (z : Bool × (honestG L).FState) :
    coinsOf L nq p z = coinsAt L nq p (edgeF z.2.1) (runTable L p z.2.2.1) (startDigests z.2.2.1.1) := rfl

end

end V5zCore.PlainZkTable
