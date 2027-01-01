module

public import LeanPCS.Spec.Plain.Verifier
public import LeanPCS.Spec.Membership.Index

/-!
# v5p: a circuit, its index and the relation it proves

A circuit of membership's gate (`crates/membership/quotient/src/circuit.rs`, any `Builder`'s, the ML-DSA-87
benchmark's among them) is, to the protocol, its **padded wiring** `σ` (`half::padded_sigma`, `HalfCircuit::of`'s
`sigma`, `paddedSigma`): a permutation of the `4 · 2^logRows` cells, cell `4r + j` role `j` (`X, Y, C, V`) of row
`r`. Its gate is fixed, `V + Y + C + X C = 0` on every row; its pins are fixed, the `V` cells of rows `0 … 7` holding
the statement's five words, then `0, 1, 3` (`anchorValues`). Nothing else of the circuit enters the verifier.

* **`plainIndexTable`**: the index's committed table, `σ_u`'s then `σ_v`'s coefficients (`Index::new`; for a circuit
  `c`, `(Index.of c).table` at `σ = paddedSigma c`), at `2^22` rows `2^24` words
  (`plainIndexWords`, `plainIndexShape`).
* **`PermOn σ`**: `σ` maps the cells into themselves, injectively.
* **`Satisfies σ words cells`** (the relation): numbered cells holding every row's gate, every copy of `σ` and the
  pins at `words`. It is what the circuit means: for the ML-DSA-87 benchmark, the statement's verification.
-/

@[expose] public section

namespace LeanPCS.Spec.Plain

open Spec.Field
open LeanPCS.Spec.Membership (sigmaValues toWords coefficients publicRows anchorValues gateK)

/-- **The index's committed table** of a padded wiring of `2^logRows` rows: `σ_u`'s then `σ_v`'s coefficients in the
novel basis (`Index::new`'s table, `Index.of`'s from the wiring alone). -/
def plainIndexTable (logRows : Nat) (sigma : Array Nat) : Array K :=
  coefficients (logRows + 1) 0 (sigmaValues logRows sigma).1 ++
    coefficients (logRows + 1) 0 (sigmaValues logRows sigma).2

/-- The index commitment's shape at `2^22` rows: `2^24` words at leanPCS's rate. -/
def plainIndexShape : Spec.LeanPcs.Shape := ⟨plainLogRows + 2, Frame.logInvRate⟩

/-- **The index's committed words** at `2^22` rows. -/
def plainIndexWords (sigma : Array Nat) : Vector K (2 ^ plainIndexShape.n) :=
  toWords plainIndexShape.n (plainIndexTable plainLogRows sigma)

/-- The cells at `2^22` rows: `2^24`. -/
def plainCells : Nat := 4 * 2 ^ plainLogRows

/-- **`σ` is a permutation of the cells**: it maps them into themselves, injectively (decidable). -/
def PermOn (sigma : Array Nat) : Prop :=
  (∀ c < plainCells, sigma.getD c 0 < plainCells) ∧
    ∀ c < plainCells, ∀ d < plainCells, sigma.getD c 0 = sigma.getD d 0 → c = d

/-- **The relation**: numbered cells (cell `4r + j` role `j` of row `r`) holding every row's gate
`V + (Y + C + X C) = 0` (`gateK`, membership's gate over `K`), every copy of the padded wiring `σ`, and the pins (row
`k`'s `V` cell, `k < 8`) at the statement's words, then `0, 1, 3`. -/
def Satisfies (sigma : Array Nat) (words : List K) (cells : Nat → K) : Prop :=
  (∀ r < 2 ^ plainLogRows,
      cells (4 * r + 3) + gateK (cells (4 * r)) (cells (4 * r + 1)) (cells (4 * r + 2)) = 0) ∧
    (∀ c < plainCells, cells (sigma.getD c 0) = cells c) ∧
    ∀ k < publicRows, cells (4 * k + 3) = anchorValues words k

end LeanPCS.Spec.Plain

end
