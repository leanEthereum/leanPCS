module

public import Spec.Pi1.Prover.Claims

/-!
# π1-rec4's prover: a combined claim's weight on its stack

`crates/leanvm/univariate/src/prover/weight.rs` (`Weight::new`, `Weight::dense`), and `verifier.rs`'s `expand_ring`
with `crates/leanvm/statement/src/ring_tower.rs` (`coefficients`): the weight table `W` of a combined claim on its
stack's `2^vars` words, written out, whose multilinear extension is the verifier's `weightAt` (`Spec.Pi1.weightAt`):

* a term `c · column(p)` twisted `k` times: on each limb's block (`offset`, `2^v` words), word `offset + i` weighs
  `c · y^limb · eq(p^(2^k), i)`, `p` cut (or padded with zeros) to `v` coordinates;
* the ring switch's term (`ringTwist`): `c · Φ(eq(p, i))` on `q_flock`'s block, `Φ(x) = Σ_k c_k x^(2^k)` the map's
  `GF(2)`-linear map (`ringCoefficients`: `ring_tower::coefficients`, the coefficients `expand_ring` gives the 64
  twisted terms; on the cube `eq(p^(2^k), i) = eq(p, i)^(2^k)`);
* a slot term `c · q_flock_slot_j(p)`: word `offset + j + 2^slotBits · m` of `q_flock`'s block weighs `c · eq(p, m)`,
  `slotBits` the block's variables past the point's.
-/

@[expose] public section

namespace Spec.Pi1.Prover

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization

/-- **The eq table** of a point (`primitives::multilinear::eq_table`): entry `i` is `Π_k (bit k of i ? p_k : 1 + p_k)`,
coordinate `0` the low bit. -/
def eqTable (point : List E) : Array E :=
  point.foldl (fun t p ↦ t.map (· * (1 + p)) ++ t.map (· * p)) #[1]

/-- **`ring_tower::coefficients(map)`**: the coefficients `c_k` of `Φ(x) = Σ_k c_k x^(2^k)`, the stages of
`Tower.ringWeightE` run on the 64 twisted products as unknowns (each a unit vector). -/
def ringCoefficients (map : List E) : Array E :=
  let unit := fun (k : Nat) ↦ (Array.replicate Tower.kBits (0 : E)).set! k 1
  let g : Array (Array E) := (Array.range Tower.kBits).map unit
  let g := (List.range Tower.stages).foldl (fun g j ↦
    let step := 2 ^ j
    let (_, g) := (List.range (Tower.kBits / (2 * step))).foldl (fun (power, g) kk ↦
      let k := kk * (2 * step)
      let power := if k > 0 then Tower.frob power (2 * step) else power
      let low := g.getD k #[]
      let high := g.getD (k + step) #[]
      (power, g.set! k (Array.ofFn (n := Tower.kBits) fun i ↦ low.getD i.val 0 + power * high.getD i.val 0)))
      (map.getD j 0, g)
    g) g
  g.getD 0 #[]

/-- The basis word of bit `b` of `E` (limb `b / 64`, bit `b % 64`). -/
def bitBasis (b : Nat) : E :=
  let lane := K.ofLane ((1 : UInt64) <<< (b % 64).toUInt64)
  if b / 64 = 0 then ⟨lane, 0, 0⟩ else if b / 64 = 1 then ⟨0, lane, 0⟩ else ⟨0, 0, lane⟩

/-- **The images of the 192 basis words** under `x ↦ Σ_k c_k x^(2^k)`: the map as a `GF(2)`-linear one
(`gf2_linear::Linear`). -/
def linearImages (coefficients : Array E) : Array E :=
  Array.ofFn (n := 192) fun b ↦
    let (_, image) := coefficients.foldl (fun (x, acc) c ↦ (x * x, acc + c * x)) (bitBasis b.val, (0 : E))
    image

/-- A `GF(2)`-linear map of `E` applied, from its basis images. -/
def applyLinear (images : Array E) (x : E) : E :=
  let limb := fun (base : Nat) (lane : UInt64) (acc : E) ↦
    Nat.fold 64 (fun i _ acc ↦
      if (lane >>> i.toUInt64) &&& 1 = 1 then acc + images.getD (base + i) 0 else acc) acc
  limb 128 x.c2.lane (limb 64 x.c1.lane (limb 0 x.c0.lane 0))

/-- `(1, y, y²)`. -/
def limbBasisE : List E := [eNew 1 0 0, eNew 0 1 0, eNew 0 0 1]

/-- Add `scale · values[i]` at `offset + i`. -/
def addScaledAt (table : Array E) (offset : Nat) (scale : E) (values : Array E) : Array E :=
  Nat.fold values.size (fun i _ t ↦ t.modify (offset + i) (· + scale * values.getD i 0)) table

/-- **The weight table** of a combined claim on a stack of `layout` (`Weight::new`, written out over `2^vars` words),
the ring switch's term by `ringMap`. -/
def weightTable (claim : Combined E) (layout : StackLayout) (ringMap : List E) : Array E :=
  let images := linearImages (ringCoefficients ringMap)
  let (qflockVars, qflockOffset) := ((layout.limbs .qflock).head?.map fun (_, v, o) ↦ (v, o)).getD (0, 0)
  -- The eq tables, by (point, length, twist).
  let rowTable := fun (cache : List ((Nat × Nat × Nat) × Array E)) (p len twist : Nat) ↦
    match cache.lookup (p, len, twist) with
    | some t => (t, cache)
    | none =>
      let point := claim.points.getD p []
      let coordinates := (List.range len).map fun k ↦ point.getD k 0
      let t := if twist = ringTwist then (eqTable coordinates).map (applyLinear images)
        else eqTable (coordinates.map fun x ↦ Tower.frob x twist)
      (t, cache ++ [((p, len, twist), t)])
  let (table, _) := claim.terms.foldl (fun (table, cache) (column, p, twist, coefficient) ↦
    match column with
    | .qflockSlot j =>
      let point := claim.points.getD p []
      let slotBits := qflockVars - point.length
      let e := eqTable point
      (Nat.fold e.size (fun m _ t ↦
        t.modify (qflockOffset + j + 2 ^ slotBits * m) (· + coefficient * e.getD m 0)) table, cache)
    | _ =>
      let limbs := layout.limbs column
      let len := (limbs.head?.map (·.2.1)).getD 0
      let (t, cache) := rowTable cache p len twist
      (limbs.foldl (fun table (limb, _, offset) ↦
        addScaledAt table offset (coefficient * limbBasisE.getD limb 0) t) table, cache))
    (Array.replicate (2 ^ layout.vars) (0 : E), ([] : List ((Nat × Nat × Nat) × Array E)))
  table

end Spec.Pi1.Prover

end
