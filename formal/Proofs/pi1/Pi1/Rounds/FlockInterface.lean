-- Ported from b928045d:formal/legacy/UniSound/UniSound/FlockInterface.lean: leanVM module style, imports renamed; only
-- its multilinear extensions are kept. Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Pi1.Rounds.Rbr
public import Pi1.Rounds.FlockStatement
public import LeanVM.Protocol.Field

@[expose] public section

/-!
# A column's multilinear extension over `E`

`cubeEq p n x`, `eq(p, x)` on the first `n` coordinates; `mleE q p`, a column of `K`'s multilinear extension over `E`
at `p`; `twist p k`, the point's coordinates squared `k` times (`φ^k(p)`); `bitsE u n`, a cube point's coordinates.
-/

namespace UniSound

open LeanVM.Parameters LeanVM.Semantics UniStatement
open scoped ENNReal

/-! ## Flock's predicate and the claims it emits -/

/-- `eq(p, x)` on the first `n` coordinates, `x` a cube point by its bits (low first):
`Π_k (1 + p_k + x_k)`. -/
def cubeEq (p : List E) (n x : ℕ) : E :=
  ∏ k ∈ Finset.range n, (1 + p.getD k 0 + if x.testBit k then 1 else 0)

/-- **The multilinear extension over `E`** of a column of `K` at a point (low coordinate first):
`Σ_x eq(p, x) q(x)`. -/
noncomputable def mleE {n : ℕ} (q : LeanVM.Protocol.Column n) (p : List E) : E :=
  ∑ x : Fin (2 ^ n), cubeEq p n x.val * ofK (q.values.get x)

/-- A point's coordinates squared `k` times (`twistedPoints`' `k`-th twist): `φ^k(p)`. -/
def twist (p : List E) (k : ℕ) : List E := p.map fun x ↦ sqn x k

/-- Bit `i` of `u`, the cube point's coordinate, in `E`. -/
def bitsE (u n : ℕ) : List E := (List.range n).map fun i => if u.testBit i then 1 else 0

end UniSound

end
