module

public import Membership.Claims.Accepts
public import Membership.F0.Deployed
public import Spec.Membership.Prover

/-!
# Completeness: the honest prover's arrays as F1's messages

The honest prover (`Spec.Membership.proveCellsWith` on `deployedIndex`) builds, from the circuit's cells and its coins:

* **the padded cells** (`padCells`, `columnsOf`): the circuit's cells on the used rows, padding row `r` the drawn
  `X, Y, C` and `V = Y + C + X C`;
* **the first message** (`msg₁`): `ũ, ṽ` the novel-basis polynomials of `coefficients 23 0` of the columns, `W`'s
  data;
* **`T`'s data** (`tableData` on `h`'s, `q`'s and `D_u D_v`'s coefficients) and **the second message** (`msg₂`):
  `A₀, A₁, B₀` the novel-basis polynomials of the data's three columns, each coefficient its three limbs, `B₁` the
  constant `b`.

**The degenerate `α`** (`alphaBad`): a label (`α = B(j)`, `j < 2^24`: then some `D_u D_v` vanishes on `T'`), or a root
of the `b` correction's denominator `d₀ + d₁ α + d₂ α²` (`Index.bDenominator`). The evaluated check `wiringCheck`
(`Index::new`'s second check, `lake exe eip-check-wiring`) says the denominator is not the zero polynomial, so
`alphaBad` has at most `2^24 + 2` elements.

The algebra's two halves, as propositions (proved in `Cells.lean` and `Quotient.lean`):

* **`SatHonest`**: the padded cells of a witness satisfy the deployed instance at the statement's pinned values;
* **`ConsistentHonest`**: given cells satisfying it, off `alphaBad` `T`'s data exists and the second message is
  consistent with the first (`Membership.F1.Consistent5`: the identity holds as polynomials).
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.Completeness

open LeanVM.Parameters Spec.Membership QuotientSecurity
open Membership.Claims (cubeIdx)

/-! ## The padded cells -/

/-- **The prover's padded cells** (`columnsOf`, by cell number `4 r + role`): the circuit's `cells` on the used rows
(`r < (membership logRows).usedRows`); padding row `r`'s `X, Y, C` the words `3 (r − usedRows) + 0, 1, 2` of
`padding`, its `V = Y + C + X C`. -/
def padCells (cells padding : Array K) (c : ℕ) : K :=
  let used := (membership logRows).usedRows
  let pad (k : ℕ) : K := padding.getD (3 * (c / 4 - used) + k) 0
  if c / 4 < used then cells.getD c 0
  else if c % 4 = 0 then pad 0 else if c % 4 = 1 then pad 1 else if c % 4 = 2 then pad 2
  else pad 1 + pad 2 + pad 0 * pad 2

/-- **The honest cells satisfy the deployed instance**: for a witness of a statement and any padding words, the padded
cells of the circuit's cells (`Spec.Membership.cells`) hold every gate, the padded wiring's copies and the pins at the
statement's pinned values. -/
def SatHonest : Prop :=
  ∀ (st : Statement) (w : Witness), Relation st w → ∀ padding : Array K,
    Membership.F0.deployedParams.Sat (Membership.F0.stmtOf st)
      (fun i ↦ padCells (cells (membership logRows) w) padding (Membership.F0.idx i))

/-! ## The messages -/

/-- An array's first `2^m` entries on the cube (`0` past its end). -/
def tab {M : Type} [Zero M] {m : ℕ} (a : Array M) (b : Fin m → Bool) : M := a.getD (cubeIdx b) 0

/-- **The first message**: `ũ, ṽ` the novel-basis polynomials of the columns' coefficients (`W`'s data). -/
noncomputable def msg₁ (u v : Array K) : Membership.F1.WMsg K :=
  ⟨tablePoly (tab (m := 23) (coefficients 23 0 u)), tablePoly (tab (m := 23) (coefficients 23 0 v))⟩

/-- Column `k` of `T`'s data at coefficient `j`: its three limbs as an element of `E`. -/
def tCoeff (data : TData) (k j : ℕ) : E :=
  E.ofLimbs (((data.columns.getD k #[]).getD 0 #[]).getD j 0) (((data.columns.getD k #[]).getD 1 #[]).getD j 0)
    (((data.columns.getD k #[]).getD 2 #[]).getD j 0)

/-- `B₁` of `T`'s data, as an element of `E`. -/
def tB (data : TData) : E := E.ofLimbs (data.b1.getD 0 0) (data.b1.getD 1 0) (data.b1.getD 2 0)

/-- **The second message** of `T`'s data: `A₀, A₁, B₀` the novel-basis polynomials of its columns `0, 1, 2`
(`2^23` coefficients each), `B₁` the constant `b`. -/
noncomputable def msg₂ (data : TData) : Membership.F1.TMsg E :=
  ⟨tablePoly fun b : Fin 23 → Bool ↦ tCoeff data 0 (cubeIdx b), tablePoly fun b : Fin 23 → Bool ↦ tCoeff data 1 (cubeIdx b),
    tablePoly fun b : Fin 23 → Bool ↦ tCoeff data 2 (cubeIdx b), C (tB data)⟩

/-! ## The prover's `T` data -/

/-- `c_u c_v`: the half wirings' top coefficients' product. -/
def sigmaTop : K := deployedIndex.sigmaU.getD (2 ^ 23 - 1) 0 * deployedIndex.sigmaV.getD (2 ^ 23 - 1) 0

/-- **`T`'s data** at `α` from the columns `u, v` (`proveCellsWith` steps 2–3): `h`'s coefficients, `q`'s and
`D_u D_v`'s, then `tableData`; `none` where the prover fails. -/
def tData (st : Statement) (u v : Array K) (α : E) : Option TData :=
  let hC := hCoefficients deployedIndex u v α
  let qd := quotientCoefficients deployedIndex st.words (coefficients 23 0 u) (coefficients 23 0 v) hC α
  tableData (2 ^ 23) qd.1 qd.2 hC sigmaTop

/-! ## The degenerate `α` -/

/-- **The evaluated check** (`Index::new`'s second check): the `b` correction's denominator `d₀ + d₁ α + d₂ α²` is not
the zero polynomial. Evaluated by `lake exe eip-check-wiring`. -/
def wiringCheck : Bool :=
  let d := deployedIndex.bDenominator
  d.1 != 0 || d.2.1 != 0 || d.2.2 != 0

/-- The `b` correction's denominator as a polynomial in `α`. -/
noncomputable def bPoly : E[X] :=
  C (ofK deployedIndex.bDenominator.2.2) * X ^ 2 + C (ofK deployedIndex.bDenominator.2.1) * X +
    C (ofK deployedIndex.bDenominator.1)

/-- **The degenerate `α`**: the labels `B(j)`, `j < 2^24`, and the roots of the `b` correction's denominator. -/
noncomputable def alphaBad : Finset E :=
  (range (2 ^ 24)).image (fun j ↦ ofK (point j)) ∪ bPoly.roots.toFinset

/-- **The honest second message is consistent**: for columns whose padded cells satisfy the deployed instance at a
statement's pinned values, off `alphaBad` (given `wiringCheck`) `T`'s data exists and its message satisfies F1's
identity (`Membership.F1.Consistent5` with `Y³`, the deployed index). -/
def ConsistentHonest : Prop :=
  wiringCheck = true → ∀ (st : Statement) (u v : Array K), u.size = 2 ^ 23 → v.size = 2 ^ 23 →
    Membership.F0.deployedParams.Sat (Membership.F0.stmtOf st)
      (Membership.F1.cells Membership.F0.deployedParams (msg₁ u v)) →
    ∀ α ∉ alphaBad, ∃ data, tData st u v α = some data ∧
      Membership.F1.Consistent5 y3 (Membership.Claims.index Membership.F0.wiring Membership.F0.idx_sigma)
        (Membership.F0.stmtOf st) (msg₁ u v) (msg₂ data) α

end Membership.Completeness

end
