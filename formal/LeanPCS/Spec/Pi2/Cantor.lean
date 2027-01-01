module

public import LeanPCS.Spec.Pi2.Circuit
public import LeanPCS.Spec.Cantor

/-!
# π2: the Cantor basis and the blocks' vanishing polynomials

`crates/membership/quotient/src/domain.rs` (`beta_ext`, `point`, `BASIS`; the basis is `Spec.Cantor.cantorBasis`) and
`crates/leanvm/rec_2/src/pi2/circuit.rs` (`coset_constants`, `vanishing`, `pair_constants`): the Cantor basis `β_0 = 1`,
`S(β_(k+1)) = β_k` (`S(x) = x² + x`, each solution with its low bit clear), the point `ω_i = Σ_(bit k of i) β_k`, and
for a block of `2^s` rows the subspace polynomial `Z_(U_s)` of `U_s = span(β_r, …, β_(r+s−1))`.
-/

@[expose] public section

namespace LeanPCS.Spec.Pi2

open Spec.Field

/-- Tags are points `ω_j`, `j < 2^tagBits` (`TAG_BITS = quotient::domain::BASIS`). -/
def tagBits : Nat := 28

/-- The basis vectors `beta_ext` computes (`EXT_BASIS`). -/
def extBasis : Nat := 36

/-- **The Cantor basis** `β_0 … β_35` (`beta_ext`), `Cantor.cantorBasis` extended. -/
def betaExt : Array K := Cantor.cantorBasis extBasis

/-- `β_k`. -/
def beta (k : Nat) : K := betaExt.getD k 0

/-- **The point of index `i`**: `Σ β_k` over `i`'s bits (`point`). -/
def point (i : Nat) : K :=
  (List.range extBasis).foldl (fun acc k ↦ if i / 2 ^ k % 2 = 1 then acc + beta k else acc) 0

/-- `Z_(U_s)(x)` from the constants `e` (`vanishing`): `Z_0(x) = x`, `Z_(j+1)(x) = Z_j(x)² + e_j Z_j(x)`. -/
def vanishing (x : K) (e : List K) (s : Nat) : K :=
  (e.take s).foldl (fun z ej ↦ z * z + ej * z) x

/-- The blocks' constants `e_1 … e_count` (`coset_constants`): `e_s = Z_(U_(s−1))(β_(r+s−1))`. -/
def cosetConstants (logRow count : Nat) : List K :=
  (List.range count).foldl (fun e s ↦ e ++ [vanishing (beta (logRow + s)) e s]) []

/-- A pair's constants (`pair_constants`): `Z_(U_s)` at its coset's base `ω_(firstRow · 2^r + role)`, and the
normalisation `Π_(j < s) e_j`. -/
def pairConstants (p : Pair) (logRow : Nat) (e : List K) : K × K :=
  (vanishing (point (p.firstRow * 2 ^ logRow + p.role)) e p.logRows,
    (e.take p.logRows).foldl (· * ·) 1)

end LeanPCS.Spec.Pi2

end
