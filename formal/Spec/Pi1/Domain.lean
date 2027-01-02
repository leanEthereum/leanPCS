-- Transcribed from `crates/leanvm/rec_1/src/domain.rs`.
module

public import Spec.Cantor

/-!
# π1's domain

`crates/leanvm/rec_1/src/domain.rs`, the Cantor basis of `K` and the two encodings of a column.

`ω_i = Σ_k i_k β_k` with the Cantor basis `β` (`tag`), `V_r = {ω_i : i < 2^r}`, and the subspace polynomials
`w_0 = X`, `w_(r+1) = w_r^2 + w_r` (`digits`). A column of `2^r` rows committed in basis `B` has the polynomial whose
value at `t` is the multilinear extension of its words at `(w_0(t), …, w_(r−1)(t))`. A column committed as values is
read at `t` at the coordinates `y_l(t)` (`coordinates`), the `GF(2)`-linear polynomials with `y_l(ω_i) = i_l` on `V_r`.

The Rust takes `std::iter::successors(…).take(count)`, which computes one successor past the last term it gives. The
recorded graph holds that operation, so `digits` and `coordinates` make it too (`Spec.Cantor.successorsTake`).
-/

@[expose] public section

namespace Spec.Pi1

open LeanVM.Parameters Spec.Scalar.Channel
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Scalar (Channel one square sumMap)
open Spec.Cantor (cantorBasis successorsTake)

/-- The Cantor basis `β_0 … β_35` that `tag` sums (`quotient::domain::beta_ext`). -/
def tagBasis : Array K := cantorBasis 36

/-- `ω_index`, the sum of `β_k` over the set bits `k` of `index` (`tag`, `quotient::domain::point`). -/
def tag (index : Nat) : K :=
  (List.range 36).foldl (fun acc k ↦ if index.testBit k then acc + tagBasis.getD k 0 else acc) 0

/-- `a[l][m]` with `y_l(x) = Σ_(m<r) a[l][m] x^(2^m)` (`functionals`). This is the inverse of the Moore matrix
`M[j][m] = β_j^(2^m)`, transposed, by Gauss and Jordan on `[M | I]`. -/
def functionals (r : Nat) : List (List K) :=
  let rows : Array (Array K) := ((List.range r).map fun j ↦
    ((List.range r).map fun m ↦ K.powTwoPow (tag (2 ^ j)) m).toArray ++
      ((List.range r).map fun c ↦ if c = j then (1 : K) else 0).toArray).toArray
  let rows := (List.range r).foldl (fun rows column ↦
    let pivot := ((List.range' column (r - column)).find? fun i ↦ rows[i]![column]! ≠ (0 : K)).getD column
    let rows := rows.swapIfInBounds column pivot
    let inverse := rows[column]![column]!⁻¹
    let pivotRow := rows[column]!.map (· * inverse)
    rows.mapIdx fun i row ↦
      if i = column then pivotRow
      else
        let factor := row[column]!
        row.zipWith (fun x p ↦ x + factor * p) pivotRow) rows
  (List.range r).map fun l ↦ (List.range r).map fun m ↦ rows[m]![r + l]!

section Generic

variable {S : Type} {M : Type → Type} [Monad M] [Channel S M] [Inhabited S]

/-- `w_0(t), …, w_(count−1)(t)` (`digits`). -/
def digits (t : S) (count : Nat) : M (List S) := successorsTake t (fun w ↦ do add (← square w) w) count

/-- `value · Π_x (1 + x)` over `tail`, a value extended by zero over the variables `tail` (`extend`). -/
def extend (value : S) (tail : List S) : M S := tail.foldlM (fun a x ↦ do mul a (← add (← one) x)) value

/-- `w_m(t) / w_r(t) = Π_(r ≤ j < m) (1 + w_j(t))`, from the digits `w` of `t` (`ratio`). -/
def ratio (w : List S) (r m : Nat) : M S := do extend (← one) ((w.drop r).take (m - r))

/-- `y_0(t), …, y_(r−1)(t)` (`coordinates`). -/
def coordinates (t : S) (r : Nat) : M (List S) := do
  let conjugates ← successorsTake t square r
  (functionals r).mapM fun row ↦ sumMap (row.zip conjugates) fun (a, x) ↦ do mul (← const (ofK a)) x

end Generic

end Spec.Pi1

end
