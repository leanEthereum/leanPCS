-- Ported from b928045d:formal/legacy/UniStatement/UniStatement/Flock.lean: its pure part (the ring switch's tower order,
-- `End`, `Pending`, `Front`), on `KeccakVmProofs.UniStatement.FlockBase`; its channel programs (`zerocheck`,
-- `ringEnd`, over the legacy channel) are not ported: π1's verifier is `Spec.Pi1`'s. Its origin, as the legacy
-- header gave it:
-- Part of this repository. Transcribed from `crates/leanvm/statement/src/flock_min.rs`, `ring_tower.rs` and the parts
-- of `crates/leanvm/statement/src/flock.rs` it calls (`PHI_BASIS`, `fixed_challenges`, `lagrange_weights`,
-- `ring_map`, `ring_switch_weight`), adapted there from leanVM (https://github.com/leanEthereum/leanVM), commit
-- 42422001, `crates/verifier/src/flock.rs`; the tower order of the ring map, the deferred matrices' reduction and
-- `Pending` are new there (iteration 2). MIT OR Apache-2.0; see AGENTS.md.
module

public import KeccakVmProofs.UniStatement.FlockBase

/-!
# Flock's data (`flock_min.rs`, `ring_tower.rs`): the ring map in tower order, the end, the pending reduction

The parts of the legacy `UniStatement.Flock` the round-by-round argument reads.
-/

@[expose] public section

namespace UniStatement.Flock

open LeanVM.Parameters LeanVM.Semantics

/-- The constant column of leanVM 42422001's hash block. -/
def constantColumn : ℕ := 512

/-- What becomes of the lincheck's 64 slices (`Slices`). -/
inductive Slices where
  | inContract
  | weighted
  | claim
  /-- `Slices::Tower` (iteration 2, lever 1a): as `weighted`, the ring map's stages in tower order. -/
  | tower
  deriving DecidableEq, Repr, Inhabited

/-- **A variant** (`Variant`): the skip's variables, and the slices' fate. -/
structure Variant where
  skip : ℕ
  slices : Slices
  deriving DecidableEq, Repr, Inhabited

/-- `MatrixClaim`: `A0`, `B0` at one point (the row's 14 coordinates, then the column's). -/
structure MatrixClaim where
  point : List E
  a : E
  b : E
  deriving Inhabited

/-- `End`. -/
inductive End where
  /-- The ring switch's claim, `Φ` drawn by `map`: `Σ_u W(u) q_flock(u) = target`. -/
  | ring (map : List E) (target : E)
  /-- `Σ_i weights_i ẑ(i, point) = value`. -/
  | combination (weights : List E) (value : E)
  deriving Inhabited

/-- **What the reduction leaves** (`Reduced`). -/
structure Reduced where
  point : List E
  matrices : MatrixClaim
  end_ : End
  deriving Inhabited

/-- `RING_MAP_SHIFTS`: leanVM's order of the map's stages, shift 32 first. -/
def ringMapShifts : List ℕ := [32, 16, 8, 4, 2, 1]

/-- `ring_map(value, challenges)` (leanVM's order): stage by stage, `a ← a + f · a^(2^shift)`. -/
def ringMap (value : E) (challenges : List E) : E :=
  (challenges.zip ringMapShifts).foldl (fun v (f, shift) ↦ v + f * sqn v shift) value

/-- `ring_switch_weight(point, challenges)`'s coefficients (leanVM's order): `Φ(a) = Σ_{k<64} c_k a^(2^k)`,
`c_k = Π_{stage (f, shift) with k & shift ≠ 0} f^(2^(k mod shift))`. -/
def ringSwitchCoefficients (challenges : List E) : List E :=
  (List.range kBits).map fun k ↦
    ((challenges.zip ringMapShifts).filter fun (_, shift) ↦ k &&& shift ≠ 0).foldl
      (fun acc (f, shift) ↦ acc * sqn f (k % shift)) 1

/-! ### The ring switch in tower order (`ring_tower.rs`, iteration 2's lever 1a) -/

/-- `STAGES`: the map's six stages, stage `j` of shift `2^j`. -/
def towerStages : ℕ := 6

/-- **`ring_tower::ring_map(value, map)`**: `Φ(a)` in tower order, stage `0` first,
`a ← a + f_j a^(2^(2^j))`. -/
def towerRingMap (value : E) (map : List E) : E :=
  (map.zip (List.range map.length)).foldl (fun v (f, j) ↦ v + f * sqn v (2 ^ j)) value

/-- `conjugate(c, j) = c^(|F_j|)`, `|F_j| = 2^(2^j)`. -/
def conjugate (c : E) (j : ℕ) : E := sqn c (2 ^ j)

/-- `into_subfield(e, j) = e^((2^64 − 1) / (2^(2^(j+1)) − 1))`, an element of `F_(j+1)` (`e` itself at
`j = 5`). -/
def intoSubfield (e : E) (j : ℕ) : E :=
  if j = towerStages - 1 then e else epow e ((2 ^ 64 - 1) / (2 ^ (2 ^ (j + 1)) - 1))

/-- **`Tower::theta`**: `θ_j = x^((2^64 − 1) / (2^(2^(j+1)) − 1))`, a generator of `F_(j+1)^*` (`x` is
primitive in `K`); `θ_5 = x`. -/
def towerTheta : List E := (List.range towerStages).map (intoSubfield gen)

/-- **`Tower::leaves`**: for each leaf `w < 64` (its bit `j` set where level `j` took `θ_j`'s part), the slices
it sums, as a mask over `i < 64`: `x^i` decomposed over the tower from `F_6 = K` down, each part
`c = c' + θ_j c''`, `c'' = (c + c^(|F_j|)) / (θ_j + θ_j^(|F_j|))`; the leaves are the `GF(2)` coordinates. -/
def towerLeaves : Array ℕ := Id.run do
  let mut leaves : Array ℕ := Array.replicate kBits 0
  for i in [0:kBits] do
    let mut parts : Array E := #[epow gen i]
    for jj in [0:towerStages] do
      let j := towerStages - 1 - jj
      let theta := towerTheta.getD j 0
      let scale := (theta + conjugate theta j)⁻¹
      let mut next : Array E := Array.replicate (2 * parts.size) 0
      for w in [0:parts.size] do
        let c := parts.getD w 0
        let second := (c + conjugate c j) * scale
        let first := c + theta * second
        next := (next.set! (2 * w) first).set! (2 * w + 1) second
      parts := next
    for w in [0:parts.size] do
      if parts.getD w 0 == 1 then leaves := leaves.modify w (· ||| 2 ^ i)
  return leaves

/-- **`ring_tower::target(slices, map)`**: the ring switch's target `Σ_i x^i Φ(s_i)` by the tower: the 64 leaves
(leaf `w` the sum of the slices its mask names; the Rust adds them by its `XOR` network, the same values), then
six levels, level `j` pairing the nodes `(a, b) ↦ (a + θ_j b) + f_j (a^(|F_j|) + θ_j b^(|F_j|))`. -/
def towerTarget (slices map : List E) : E := Id.run do
  let leaves := towerLeaves
  let mut nodes : Array E := Array.ofFn (n := kBits) fun w ↦
    (List.range kBits).foldl (fun acc i ↦
      if (leaves.getD w.val 0).testBit i then acc + slices.getD i 0 else acc) 0
  for j in [0:towerStages] do
    let f := map.getD j 0
    let theta := towerTheta.getD j 0
    nodes := Array.ofFn (n := nodes.size / 2) fun q ↦
      let a := nodes.getD (2 * q.val) 0
      let b := nodes.getD (2 * q.val + 1) 0
      (a + theta * b) + f * (sqn a (2 ^ j) + theta * sqn b (2 ^ j))
  return nodes.getD 0 0

/-- **`ring_tower::coefficients(map)`**: `Φ = Σ_{k<64} d_k F^k`, `d_0 = 1`,
`d_k = d_(k − 2^j) · f_j^(2^(k − k mod 2^(j+1)))`, `j` the lowest set bit of `k`. -/
def towerCoefficients (map : List E) : List E := Id.run do
  let mut d : Array E := Array.replicate kBits 1
  for k in [1:kBits] do
    let j := trailingZeros k
    let exponent := k - k % (2 ^ (j + 1))
    d := d.set! k (d.getD (k - 2 ^ j) 1 * sqn (map.getD j 0) exponent)
  return d.toList

/-- **`ring_tower::weight_at(point, one_plus_r, map)`**: the weight `Φ(eq(p, ·))` at `r`, given
`a_n = 1 + r_n`: the 64 twisted products `G_k = Π_n (a_n + p_n^(2^k))`, then the stages from the inside,
`G_k ← G_k + f_j^(2^k) G_(k + 2^j)` for `k ≡ 0 mod 2^(j+1)`; `G_0`. -/
def towerWeightAt (point onePlusR map : List E) : E := Id.run do
  let mut chain := point
  let mut g : Array E := #[]
  for k in [0:kBits] do
    if k > 0 then chain := chain.map fun c ↦ c * c
    g := g.push ((chain.zip onePlusR).foldl (fun acc (c, a) ↦ acc * (a + c)) 1)
  for j in [0:towerStages] do
    let step := 2 ^ j
    let mut power := map.getD j 0
    for kk in [0:kBits / (2 * step)] do
      let k := kk * (2 * step)
      if k > 0 then power := sqn power (2 * step)
      g := g.set! k (g.getD k 0 + power * g.getD (k + step) 0)
  return g.getD 0 0

/-- **The matrices' reduction, its rounds run by a later sumcheck** (`Pending`, lever 4a): its claim
`Σ_(x, y) G(x, y) L̂(x) ŝ(y)` over the skip's `k` row bits `x` and the column's 6 packing bits `y`,
`G = Â0 + α B̂0` at the row and column points; what its terminal needs; the slices if sent. -/
structure Pending where
  claim : E
  k : ℕ
  skipWeights : List E
  lowWeights : List E
  cWeight : E
  pinWeight : E
  rowLow : List E
  chiIn : List E
  chiInPrime : List E
  alpha : E
  slices : Option (List E)
  deriving Inhabited

/-- `Pending::rounds`: the variables of the sum, the later sumcheck's first ones. -/
def Pending.rounds (p : Pending) : ℕ := p.k + packing

/-- `Pending::has_slices`. -/
def Pending.hasSlices (p : Pending) : Bool := p.slices.isSome

/-- The claims on `A0`, `B0` at the later sumcheck's point: `(ρ, row_low, chi_in, σ, chi_in')`, `(ρ, σ)` its
first `k + 6` coordinates. -/
def Pending.matrixClaim (p : Pending) (point : List E) (a b : E) : MatrixClaim :=
  let rho := (point.take p.rounds).take p.k
  let sigma := (point.take p.rounds).drop p.k
  ⟨rho ++ p.rowLow ++ p.chiIn ++ sigma ++ p.chiInPrime, a, b⟩

/-- `L̂(ρ)`: the skip's Lagrange weights' extension at `ρ` (`1` without a skip). -/
def Pending.skipAt (p : Pending) (point : List E) : E :=
  if p.k > 0 then multilinearEval p.skipWeights ((point.take p.rounds).take p.k) else 1

/-- **`Pending::terminal(point, a, b)`**: at the later sumcheck's point, with `a = Â0`, `b = B̂0` there, the
summand's value `(a + α b) L̂(ρ) ŝ(σ)`, and the claims on `A0`, `B0`. -/
def Pending.terminal (p : Pending) (point : List E) (a b : E) : E × MatrixClaim :=
  let sigma := (point.take p.rounds).drop p.k
  ((a + p.alpha * b) * p.skipAt point * multilinearEval (p.slices.getD []) sigma, p.matrixClaim point a b)

/-- **`Pending::combination(point, a, b, extension, scale)`** (lever 5a, without the slices): the terminal of
the sumcheck that ran the matrices' rounds as its first, at its point, `extension` the matrices' zero extension
and `scale` their power of `λ` there. Each round maps its claim `c` to `c0 + (c + c2) r + c2 r²`, so the slices'
unknown part of the initial claim reaches the last claim times `Λ`, the product of every coordinate of the
point: the terminal is `Σ_i μ_i s_i = rest`,
`μ = scale (extension (a + α b) L̂(ρ) eq(σ, ·) + Λ (c_weight e + pin_weight [· = pin]))`. Returns `μ` and the
claims on `A0`, `B0`. -/
def Pending.combination (p : Pending) (point : List E) (a b extension scale : E) : List E × MatrixClaim :=
  let sigma := (point.take p.rounds).drop p.k
  let lambda := eprod point
  let factor := scale * extension * (a + p.alpha * b) * p.skipAt point
  let lambdaC := scale * lambda * p.cWeight
  let lambdaPin := scale * lambda * p.pinWeight
  let weights := ((eqKernel sigma).toList.zip (p.lowWeights ++ List.replicate kBits 0)).map
    fun (e, low) ↦ factor * e + lambdaC * low
  (weights.modify (constantColumn % kBits) (· + lambdaPin), p.matrixClaim point a b)

/-- **What the zerocheck and the lincheck leave** (`Front`), the slices if sent, and `q_flock`'s word
coordinates of the slices (`point`: the lincheck's column bits, then the instance bits). -/
structure Front where
  zSkip : Option E
  chi : List E
  rowLow : List E
  chiIn : List E
  chiInPrime : List E
  alpha : E
  rLc : E
  slices : Option (List E)
  point : List E
  deriving Inhabited

end UniStatement.Flock

end
