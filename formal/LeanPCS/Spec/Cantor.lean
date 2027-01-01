module

public import LeanPCS.Spec.Scalar

/-!
# π1: the domain

`crates/leanvm/univariate/src/domain.rs`: the Cantor basis of `K` and the encodings of `docs/pi1.md` §2.

* `β_0 = 1`, `s(β_(k+1)) = β_k` with `s(x) = x² + x`, each the solution with its low bit clear (`beta`: `s` is
  `GF(2)`-linear, its matrix reduced once); `ω_i = Σ_k i_k β_k` (`point`), `V_r = {ω_i : i < 2^r}`.
* The digits `w_0(t) = t`, `w_(k+1) = s(w_k)` (`digits`): `w_r` vanishes on `V_r`, `w_l(ω_i) = ω_(i >> l)`.
* The coordinate functionals `y_l(x) = Σ_(m<r) a_(l,m) x^(2^m)`, `y_l(ω_i) = i_l` on `V_r`
  (`coordinateFunctionals`, by Gauss–Jordan as the Rust), read at `t` by `coordinatesAt`.
* The active rows' vanishing polynomial from a count's bits (`activeVanishingFromBits`), and `w_m / w_r`
  (`vanishingRatio`).

The Rust draws the digits and the squares by `std::iter::successors(…).take(count)`, which computes one successor
past the last it yields; the recorded graph holds those operations, so `digits` and `coordinatesAt` make them too.

The repository's Rust files and `docs/pi1.md` that this text names are those of commit `9c933c59a`.
-/

@[expose] public section

namespace LeanPCS.Spec.Cantor

open Spec.Field Spec.Scalar

/-- `BASIS`: basis vectors computed. -/
def basisSize : Nat := 32

/-- `s(x) = x² + x` on `K`. -/
def sK (x : K) : K := x * x + x

/-- The index of the top set bit of a nonzero word (`63 − leading_zeros`). -/
def topBit (w : UInt64) : Nat := Nat.log2 w.toNat

/-- Reduce `(image, source)` against the pivots, inserting it where its top bit has none (`beta`'s first loop). -/
def insertPivot (pivots : Array (UInt64 × UInt64)) (image source : UInt64) : Array (UInt64 × UInt64) :=
  let rec go : Nat → Array (UInt64 × UInt64) → UInt64 → UInt64 → Array (UInt64 × UInt64)
    | 0, pivots, _, _ => pivots
    | fuel + 1, pivots, image, source =>
      if image = 0 then pivots
      else
        let top := topBit image
        let (pi, ps) := pivots.getD top (0, 0)
        if pi = 0 then pivots.set! top (image, source) else go fuel pivots (image ^^^ pi) (source ^^^ ps)
  go 65 pivots image source

/-- The reduced matrix of `s` over `GF(2)`: each pivot's image and what it was made of. -/
def sPivots : Array (UInt64 × UInt64) :=
  (List.range 64).foldl (fun piv j ↦
    let x : UInt64 := (1 : UInt64) <<< j.toUInt64
    insertPivot piv (sK (K.ofLane x)).lane x) (Array.replicate 64 (0, 0))

/-- `solve(target)`: the preimage of `target` under `s` with its low bit clear. -/
def solveS (target : K) : K :=
  let rec go : Nat → UInt64 → UInt64 → UInt64
    | 0, _, source => source
    | fuel + 1, image, source =>
      if image = 0 then source
      else
        let (pi, ps) := sPivots.getD (topBit image) (0, 0)
        go fuel (image ^^^ pi) (source ^^^ ps)
  K.ofLane (go 65 target.lane 0 &&& ~~~1)

/-- **The Cantor basis**' first `count` vectors: `β_0 = 1`, `β_(k+1) = solveS β_k` (`beta`; π2's `beta_ext` takes
36). -/
def cantorBasis (count : Nat) : Array K :=
  (List.range (count - 1)).foldl (fun b _ ↦ b.push (solveS (b.back?.getD 1))) #[K.ofLane 1]

/-- **The Cantor basis** `β_0 … β_31` (`beta`). -/
def beta : Array K := cantorBasis basisSize

/-- `ω_i` (`point`). -/
def point (index : Nat) : K :=
  (List.range basisSize).foldl (fun acc k ↦ if index.testBit k then acc + beta.getD k 0 else acc) 0

/-- `ω_i` in `E` (`point_e`). -/
def pointE (index : Nat) : E := ofK (point index)

/-- `x` squared `m` times, in `K`. -/
def frobK (x : K) : Nat → K
  | 0 => x
  | m + 1 => frobK (x * x) m

/-- One elimination step of `coordinate_functionals` at column `col`: the pivot row (the first nonzero entry at or
below the diagonal) swapped in, scaled to one, and eliminated from every other row. -/
def gaussStep (r : Nat) (rows : Array (Array K)) (col : Nat) : Array (Array K) :=
  let pivot := ((List.range' col (r - col)).find? fun i ↦ (rows.getD i #[]).getD col 0 ≠ 0).getD col
  let rowCol := rows.getD col #[]
  let rows := (rows.set! col (rows.getD pivot #[])).set! pivot rowCol
  let inverse := ((rows.getD col #[]).getD col 0)⁻¹
  let rows := rows.set! col ((rows.getD col #[]).map (· * inverse))
  (List.range r).foldl (fun rows i ↦
    let factor := (rows.getD i #[]).getD col 0
    if i ≠ col ∧ factor ≠ 0 then
      rows.set! i ((rows.getD i #[]).zipWith (fun x p ↦ x + factor * p) (rows.getD col #[]))
    else rows) rows

/-- **`coordinate_functionals(r)`**: `a[l][m]`, the inverse of the transposed Moore matrix `M[j][m] = β_j^(2^m)`, by
Gauss–Jordan on `[M | I]`. -/
def coordinateFunctionals (r : Nat) : Array (Array K) :=
  let rows : Array (Array K) := Array.ofFn (n := r) fun j ↦
    (Array.ofFn (n := r) fun mm ↦ frobK (beta.getD j.val 0) mm.val) ++
      Array.ofFn (n := r) fun c ↦ if c.val = j.val then (1 : K) else 0
  let rows := (List.range r).foldl (gaussStep r) rows
  Array.ofFn (n := r) fun l ↦ Array.ofFn (n := r) fun mm ↦ (rows.getD mm.val #[]).getD (r + l.val) 0

/-- **`coset_offset(r, b)`**: `ω_(2^(r−b) − 2)`, the offset of the rows bit `b` of a count owns. -/
def cosetOffset (r b : Nat) : E := pointE (2 ^ (r - b) - 2)

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

open Spec.Scalar.Channel

/-- `successors(Some(first), next).take(count)`: `count` terms, and the successor of the last computed too (as
`Successors::next` does when it yields an item). -/
def successorsTake (first : S) (next : S → M S) (count : Nat) : M (List S) := do
  if count = 0 then pure []
  else
    let (out, _) ← (List.range count).foldlM (fun (out, current) _ ↦ do
      pure (out.push current, ← next current)) ((#[] : Array S), first)
    pure out.toList

/-- **`digits(t, count)`**: `w_0(t), …, w_(count−1)(t)`, `w_(k+1) = w_k · w_k + w_k`. -/
def digits (t : S) (count : Nat) : M (List S) := successorsTake t (fun w ↦ do add (← mul w w) w) count

/-- **`coordinates_at(t, functionals)`**: `y_l(t) = Σ_(m : a_(l,m) ≠ 0) a_(l,m) t^(2^m)`. -/
def coordinatesAt (t : S) (functionals : Array (Array K)) : M (List S) := do
  let frobenius ← successorsTake t square functionals.size
  functionals.toList.mapM fun row ↦
    sumMap ((row.toList.zip frobenius).filter fun (a, _) ↦ a ≠ 0) fun (a, x) ↦ do mul (← const (ofK a)) x

/-- **`active_vanishing_from_bits(w, bits, r)`**: `(1 + c_r (w_r + 1)) · Π_(b<r) (1 + c_b (w_b + K_b + 1))`,
`c_b` the count's bits, `K_b = cosetOffset r b`. -/
def activeVanishingFromBits (w bits : List S) (r : Nat) : M S := do
  let o ← one
  let start ← add o (← mul bits[r]! (← add w[r]! o))
  (List.range r).foldlM (fun product b ↦ do
    mul product (← add o (← mul bits[b]! (← add w[b]! (← const (cosetOffset r b + 1)))))) start

/-- **`vanishing_ratio(w, r, m)`**: `w_m / w_r = Π_(j=r)^(m−1) (w_j + 1)`. -/
def vanishingRatio (w : List S) (r m : Nat) : M S := do
  (List.range' r (m - r)).foldlM (fun acc j ↦ do mul acc (← add w[j]! (← one))) (← one)

end Generic

end LeanPCS.Spec.Cantor

end
