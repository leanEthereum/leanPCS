-- Ported from b928045d:formal/legacy/Kc5/Kc5/Protocol.lean: leanVM module style, namespaces `V5zCore.Kc5`, `Kc5` as `Membership.F1`, declarations unchanged.
-- Its origin, as the legacy header gave it:
-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-J3; `docs/membership/V5Z.md` §2–§3): v5z's reduction as polynomials on the
-- half domain, in the style of `formal/Kc3/Protocol.lean`.
module

public import Membership.F1.Half
public import Mathlib.LinearAlgebra.Lagrange

@[expose] public section

/-!
# the membership proof's reduction, as polynomials (F1 on the half domain)

On `Membership.F1.Params` (rows `R'`, `T' = R' ∪ (R' + 1)`, `n' = |T'|`, `γ`, the wiring), over `K ⊂ E`, the protocol
of `V5Z.md` §2 with its tables read as the polynomials they hold:

* **The index** (`Index`): `σ_u, σ_v ∈ K[X]` of degree `< n'`, at position `y_r + j` the labels of the successors
  of the `ũ`- and `ṽ`-cells there (`Index.lagrange`: the interpolants).
* **The first message** (`WMsg`, `Msg₁`): `ũ, ṽ ∈ K[X]` of degree `< n'` (`W`'s data, `K`-words); the cells
  (`cells`): `X, Y, C, V` of row `r` are `ũ(y_r), ṽ(y_r), ṽ(y_r + 1), ũ(y_r + 1)` (v5c: the copy slot at `y` pairs
  `ũ(y)` with `ṽ(y + 1)`).
* **The second message** (`TMsg`, `Msg₂`): `T`'s four polynomials over `E` (the limbs read through the claim's fixed
  weights), `q = A₀ + ζ A₁`, `P = B₀ + ζ B₁`, `ζ = Z' y`, each of degree `< n'`.
* **The identity** (`identity5`), cleared of `y` (characteristic 2):

    `I = y Z' q + (D_u D_v) P + y · rest`,
    `rest = ũ S_u D_v + ṽ⁺ S_v D_u + Y³ [(Z'/Z_{P'}) (ũ + v) D_v + Z_{R'+1} G]`,

  `ṽ⁺(y) = ṽ(y + 1)`, `D_v = (α + y + 1 + γ)(α + σ_v)`, `S_v = y + 1 + γ + σ_v`,
  `G = ṽ + ũ(y + 1) + ṽ(y + 1) + ũ ṽ(y + 1)`, `Z'` vanishing on `T'` (`vT'`), `Z'/Z_{P'}` on `T'` but the pins'
  positions `y_k + 1` (`cofPins`), `Z_{R'+1}` on `R' + 1` (`vRows1`), `v` the pinned values' interpolant
  (`pinPoly`); `Y³` any fixed `θ ∈ E` (the theorems take `θ ∉ K`). The second message is consistent
  (`Consistent5`) when `I = 0`.
* **The verifier's decision** (`Accepts5`) at `s` on the revealed `X, C, S = V + Y`, `next_u`, `next_v` and the
  challenges `t, r`: the witness claim at the conic point `c₂₃ = t`, `c₀ = (t + s)/(1 + t + s)` (`conicC0`; `wRead`:
  the rank-one point `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)` against the partial values of `ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)`,
  the revealed triple read as `(X, S, 0, C)`, `expand`), the wiring claim `(1 + r) next_u + r next_v`, and the copy
  claim as `I(s) = 0` with the revealed values in place of the polynomials' (`copyCheck`).
* **The states** `State₁ … State₆` and the rounds' error `roundError = E1 / |E|`, `E1 = 2n + d + 4`.
-/

set_option linter.unusedSectionVars false

open Finset Polynomial

namespace Membership.F1

open Membership.F1 (Wiring Cell Term Params label gate pinCount)

variable {K E : Type*} [Field K] [DecidableEq K] [Field E] [Algebra K E]

/-! ### The index and the messages -/

/-- **The index** (public): `σ_u, σ_v` of degree `< n'`, at the position `y_r + j` the labels of the successors of
the `ũ`- and `ṽ`-cells there. -/
structure Index (P : Params K) where
  sigmaU : K[X]
  sigmaV : K[X]
  hu : ∀ r j, sigmaU.eval (pos P r j) = P.ℓ (P.wiring.σ (uCell P r j))
  hv : ∀ r j, sigmaV.eval (pos P r j) = P.ℓ (P.wiring.σ (vCell P r j))
  hdu : sigmaU.natDegree < P.T'.card
  hdv : sigmaV.natDegree < P.T'.card

/-- **The first message**: `ũ` and `ṽ` (`W`'s data). -/
structure WMsg (K : Type*) [Field K] where
  u : K[X]
  v : K[X]

/-- The first message with its degree bound `< n'` (`W`'s data: `n'` words each). -/
def Msg₁ (P : Params K) : Type _ := { g : WMsg K // g.u.natDegree < P.T'.card ∧ g.v.natDegree < P.T'.card }

/-- **The cells** a first message holds: `X, Y, C, V` of row `r` are `ũ(y_r), ṽ(y_r), ṽ(y_r + 1), ũ(y_r + 1)`. -/
def cells (P : Params K) (g : WMsg K) (c : Cell P.R') : K :=
  ![g.u.eval c.1.1, g.v.eval c.1.1, g.v.eval (c.1.1 + 1), g.u.eval (c.1.1 + 1)] c.2

/-- **The second message**: `T`'s four polynomials over `E`, `q = A₀ + ζ A₁` and `P = B₀ + ζ B₁`. -/
structure TMsg (E : Type*) [Field E] where
  A₀ : E[X]
  A₁ : E[X]
  B₀ : E[X]
  B₁ : E[X]

/-- The second message with its degree bounds `< n'` (`T`'s coefficient bits `0 … 22`). -/
def Msg₂ (P : Params K) (E : Type*) [Field E] : Type _ :=
  { R : TMsg E // R.A₀.natDegree < P.T'.card ∧ R.A₁.natDegree < P.T'.card ∧ R.B₀.natDegree < P.T'.card ∧
      R.B₁.natDegree < P.T'.card }

/-! ### The fixed polynomials -/

/-- `Z'`: vanishing on `T'`. -/
noncomputable def vT' (P : Params K) : K[X] := ∏ y ∈ P.T', (X - C y)

/-- `Z_{R'+1}`: vanishing on `R' + 1` (`Z_{R'}(y + 1)` in characteristic 2). -/
noncomputable def vRows1 (P : Params K) : K[X] := ∏ r ∈ P.R', (X - C (r + 1))

/-- Pin `k`'s position `y_k + 1` (the anchor's `C` cell, a `ũ`-position). -/
def pinPos (P : Params K) (k : Fin pinCount) : K := (P.wiring.pins k).1 + 1

/-- `P'`: the pins' positions. -/
def pinSet (P : Params K) : Finset K := univ.image (pinPos P)

/-- `Z'/Z_{P'}`: vanishing on `T'` but the pins' positions. -/
noncomputable def cofPins (P : Params K) : K[X] := ∏ y ∈ P.T' \ pinSet P, (X - C y)

/-- `v`: the pinned values' interpolant on the pins' positions. -/
noncomputable def pinPoly (P : Params K) (stmt : Params.Stmt K) : K[X] :=
  Lagrange.interpolate univ (pinPos P) stmt

/-- `G = ṽ + ũ(y + 1) + ṽ(y + 1) + ũ ṽ(y + 1)`: at `y_r` row `r`'s gate `Y + V + C + X C`. -/
noncomputable def gPoly (g : WMsg K) : K[X] :=
  g.v + g.u.comp (X + 1) + g.v.comp (X + 1) + g.u * g.v.comp (X + 1)

/-- `κ = (Z'/Z_{P'}) (ũ + v)`. -/
noncomputable def kapPoly (P : Params K) (stmt : Params.Stmt K) (g : WMsg K) : K[X] :=
  cofPins P * (g.u + pinPoly P stmt)

/-- `z = Z_{R'+1} G`. -/
noncomputable def zPoly (P : Params K) (g : WMsg K) : K[X] := vRows1 P * gPoly g

/-- A polynomial over `K` read over `E`. -/
noncomputable abbrev mapE (p : K[X]) : E[X] := p.map (algebraMap K E)

/-- `D_u = (α + y)(α + σ_u)`. -/
noncomputable def DuPoly {P : Params K} (I : Index P) (α : E) : E[X] := (C α + X) * (C α + mapE I.sigmaU)

/-- `D_v = (α + y + 1 + γ)(α + σ_v)` (v5c: the `ṽ`-cell at `y + 1`, labelled `y + 1 + γ`). -/
noncomputable def DvPoly {P : Params K} (I : Index P) (α : E) : E[X] :=
  (C α + X + C (algebraMap K E (P.γ + 1))) * (C α + mapE I.sigmaV)

/-- `S_u = y + σ_u`. -/
noncomputable def SuPoly {P : Params K} (I : Index P) : K[X] := X + I.sigmaU

/-- `S_v = y + 1 + γ + σ_v`. -/
noncomputable def SvPoly {P : Params K} (I : Index P) : K[X] := X + C (P.γ + 1) + I.sigmaV

variable (Y3 : E)

/-- **`rest`** `= ũ S_u D_v + ṽ(y + 1) S_v D_u + Y³ [κ D_v + z]`. -/
noncomputable def restPoly {P : Params K} (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (α : E) : E[X] :=
  mapE (g.u * SuPoly I) * DvPoly I α + mapE (g.v.comp (X + 1) * SvPoly I) * DuPoly I α +
    C Y3 * (mapE (kapPoly P stmt g) * DvPoly I α + mapE (zPoly P g))

/-- `ζ = Z' y`. -/
noncomputable def zeta (P : Params K) : E[X] := mapE (vT' P) * X

/-- The quotient `q = A₀ + ζ A₁`. -/
noncomputable def qPoly (P : Params K) (R : TMsg E) : E[X] := R.A₀ + zeta P * R.A₁

/-- `P = y h = B₀ + ζ B₁`. -/
noncomputable def xhPoly (P : Params K) (R : TMsg E) : E[X] := R.B₀ + zeta P * R.B₁

/-- **The identity** `I = y Z' q + (D_u D_v) P + y · rest` (characteristic 2). -/
noncomputable def identity5 {P : Params K} (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E)
    (α : E) : E[X] :=
  X * mapE (vT' P) * qPoly P R + DuPoly I α * DvPoly I α * xhPoly P R + X * restPoly Y3 I stmt g α

/-- The second message is consistent: the identity holds as polynomials. -/
def Consistent5 {P : Params K} (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α : E) : Prop :=
  identity5 Y3 I stmt g R α = 0

/-- The same at one point. -/
def ConsistentAt5 {P : Params K} (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α s : E) :
    Prop :=
  (identity5 Y3 I stmt g R α).eval s = 0

/-! ### The verifier's decision -/

/-- The partial values `(u₀, u₁, v₀, v₁)` of `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))`: `u₁ = x₀ + x₁`,
`u₀ = x₀ + s u₁`, likewise `v₀, v₁` (the witness claim, up to its public scales). -/
def partials (s : E) (x : Fin 4 → E) : Fin 4 → E :=
  ![x 0 + s * (x 0 + x 1), x 0 + x 1, x 2 + s * (x 2 + x 3), x 2 + x 3]

/-- The witness claim's rank-one point `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)`. -/
def rankOne (c0 c23 : E) : Fin 4 → E :=
  ![(1 + c23) * (1 + c0), (1 + c23) * c0, c23 * (1 + c0), c23 * c0]

/-- **The witness claim's reading** of `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))`:
`(1 + c₂₃)[(1 + c₀) u₀ + c₀ u₁] + c₂₃[(1 + c₀) v₀ + c₀ v₁]`. -/
def wRead (c0 c23 s : E) (x : Fin 4 → E) : E := ∑ j, rankOne c0 c23 j * partials s x j

/-- **The conic's coordinate 0** (v5c): `c₀ = (t + s)/(1 + t + s)`, with `c₂₃ = t`. -/
noncomputable def conicC0 (t s : E) : E := (t + s) * (1 + t + s)⁻¹

/-- The true values `(ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))`. -/
noncomputable def trueVals (g : WMsg K) (s : E) : Fin 4 → E :=
  ![(mapE g.u).eval s, (mapE g.u).eval (s + 1), (mapE g.v).eval s, (mapE g.v).eval (s + 1)]

/-- **The true triple** `(X, C, S) = (ũ(s), ṽ(s + 1), ũ(s + 1) + ṽ(s))`. -/
noncomputable def trueTriple (g : WMsg K) (s : E) : Fin 3 → E :=
  ![(mapE g.u).eval s, (mapE g.v).eval (s + 1), (mapE g.u).eval (s + 1) + (mapE g.v).eval s]

/-- **The revealed triple `(X, C, S)` as the witness claim reads it**: `(ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)) =
(X, S, 0, C)` (the conic point reads `V` and `Y` with one coefficient: only `S = V + Y` matters). -/
def expand (v : Fin 3 → E) : Fin 4 → E := ![v 0, v 2, 0, v 1]

/-- **The copy claim** at `s`, cleared: `s Z'(s) q(s) + D_u D_v(s) P(s) + s rest(s) = 0` with the revealed
`X, C, S`, `next_u`, `next_v` in place of `ũ(s), ṽ(s + 1), σ_u, σ_v` at `s`, `G(s) = S + C + X C`. -/
noncomputable def copyCheck (P : Params K) (stmt : Params.Stmt K) (R : TMsg E) (α s : E) (vals : Fin 3 → E)
    (nU nV : E) : Prop :=
  let du := (α + s) * (α + nU)
  let dv := (α + s + algebraMap K E (P.γ + 1)) * (α + nV)
  let kap := (mapE (cofPins P)).eval s * (vals 0 + (mapE (pinPoly P stmt)).eval s)
  let G := vals 2 + vals 1 + vals 0 * vals 1
  let rest := vals 0 * (s + nU) * dv + vals 1 * (s + algebraMap K E (P.γ + 1) + nV) * du +
    Y3 * (kap * dv + (mapE (vRows1 P)).eval s * G)
  s * (mapE (vT' P)).eval s * (qPoly P R).eval s + du * dv * (xhPoly P R).eval s + s * rest = 0

/-- **The verifier's decision**: the witness claim at the conic point (`1 + t + s ≠ 0`), the wiring claim, the copy
claim. -/
def Accepts5 {P : Params K} (I : Index P) (stmt : Params.Stmt K) (g : WMsg K) (R : TMsg E) (α s : E)
    (vals : Fin 3 → E) (nU nV t r : E) : Prop :=
  (1 + t + s ≠ 0 ∧ wRead (conicC0 t s) t s (trueVals g s) = wRead (conicC0 t s) t s (expand vals)) ∧
    (1 + r) * (mapE I.sigmaU).eval s + r * (mapE I.sigmaV).eval s = (1 + r) * nU + r * nV ∧
    copyCheck Y3 P stmt R α s vals nU nV

/-! ### The states, and the rounds' error -/

variable {P : Params K} (I : Index P)

/-- The states after `W`, `α`, `T`, `s`, and `t, r` (a state is true when the prover can still win). -/
def State₁ (stmt : Params.Stmt K) (g : Msg₁ P) : Prop := P.Sat stmt (cells P g.1)

def State₂ (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) : Prop :=
  State₁ stmt g ∨ ∃ R : Msg₂ P E, Consistent5 Y3 I stmt g.1 R.1 α

def State₃ (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E) : Prop :=
  State₁ stmt g ∨ Consistent5 Y3 I stmt g.1 R.1 α

def State₄ (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E) (s : E) : Prop :=
  State₃ Y3 I stmt g α R ∨ ConsistentAt5 Y3 I stmt g.1 R.1 α s

def State₆ (stmt : Params.Stmt K) (g : Msg₁ P) (α : E) (R : Msg₂ P E) (s : E) (v : (Fin 3 → E) × E × E)
    (c : E × E) : Prop :=
  State₄ Y3 I stmt g α R s ∨ Accepts5 Y3 I stmt g.1 R.1 α s v.1 v.2.1 v.2.2 c.1 c.2

variable (P)

/-- The first challenge's count: `2n + d + 4` (`n` cells, `d` of them with a double pole, `4` for `D_u D_v(0)`). -/
noncomputable def E1 : ℕ := 2 * Fintype.card (Cell P.R') + dCount P.wiring.σ (own P.wiring) + 4

/-- The second challenge's: the identity's degree, at most `4 n'`. -/
def D2 : ℕ := 4 * P.T'.card

/-- **The rounds' error** `E1 / |F|`, `F` the challenges' field (`E`). -/
noncomputable def roundError (F : Type*) [Fintype F] : ENNReal := (E1 P : ENNReal) / (Fintype.card F : ENNReal)

end Membership.F1

end
