-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the honest algebra's pieces, as statements (`Prop`s) proved in
-- `Completeness5/Honest*`, `Completeness5/Read*`, assembled in `Completeness5/Claims.lean`.
import Completeness5.Defs
import E2ECompleteness.PcsNovel
import Kc5.Protocol
import Kc5Circuit.Deployed

/-!
# The honest algebra, in pieces

The prover's arrays read as polynomials in the novel basis over `T' = span(β₀ … β₂₂)` (`novK`, `novE`: `n' = 2^23`
coefficients), and `T`'s data of `q`'s `2n'` coefficients `a`, `B₀ = b0`, `B₁ = b` (`tdOf`). On the deployed
instance `P5 = Kc5Deployed.deployedParams5` (WP-K1):

* `IndexIface`: an index of `P5` whose `σ_u, σ_v` are the deployed index's coefficient arrays read in the novel basis;
* `CellsIface`: the honest first message (`gOf`: `ũ, ṽ` of the padded cells) satisfies `P5` at the statement's pins;
* `HonestIface`: off `badAlpha` (the labels, and the roots of the `b` correction's denominator `bden5`) the prover's
  `T` data is `tdOf a b0 b`, and its second message (`msgOf`) is consistent (`Kc5.Consistent5`, `θ = Y³`);
* `ScalarIface`: the verifier's scalars at `s` (`pinnedAt5`, `rowsNextAt5`, `w₂₃(s)`, `γ`) are `P5`'s polynomials;
* `ValsIface`: the revealed values are the first message's and the index's at `s`;
* `ReadWIface`, `ReadIndexIface`, `ReadTIface`: the three tables at the claims' points.
-/

open Polynomial
open LeanVM.Parameters LeanVM.Protocol
open PcsQuotient PcsQuotient.Domain

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

/-! ## WP-K1's rows and `T'` -/

namespace Kc5Deployed

open Finset

/-- The deployed rows `R' = span(β₁ … β₂₂)` are `{B(2r) : r < 2^22}`. -/
theorem R5_eq_halfR : R5 = Kc5Circuit.halfR :=
  (eq_of_subset_of_card_le (fun y hy ↦ by
      obtain ⟨r, hr, rfl⟩ := mem_image.mp hy
      exact row_mem ⟨r, mem_range.mp hr⟩)
    (by rw [Kc5Circuit.card_halfR, Kc5.card_cantorR' Kc5Circuit.cB (by norm_num)])).symm

/-- The deployed `T'` is `{B(j) : j < 2^23}`. -/
theorem deployedParams5_T' : deployedParams5.T' = Kc5Circuit.halfT := by
  show R5 ∪ R5.image (· + 1) = Kc5Circuit.halfT
  rw [R5_eq_halfR, Kc5Circuit.halfT_eq]

end Kc5Deployed

namespace PcsQuotient5.C5

/-- `2^23` coefficients of `K` in the novel basis over `T'`. -/
noncomputable def novK (a : Array K) : K[X] := E2ECompleteness.Pcs.Novel.nov 0 23 fun j ↦ a.getD j 0

/-- `2^23` coefficients of `E` in the novel basis over `T'`. -/
noncomputable def novE (a : Array E) : E[X] := E2ECompleteness.Pcs.Novel.nov 0 23 fun j ↦ a.getD j 0

/-- **`T`'s data** of `q`'s coefficients `a` (`A₀` then `A₁`, `2n'`), `B₀`'s `b0` (`n'`) and `B₁ = b`, as
`tableData` builds it. -/
def tdOf (a b0 : Array E) (b : E) : MaskKer.TData :=
  ⟨fun l ↦ #[limbs a 0, limbs a 1, limbs a 2].getD l #[], fun l ↦ #[limbs b0 0, limbs b0 1, limbs b0 2].getD l #[],
    fun l ↦ limbOf b l⟩

/-- The deployed instance (WP-K1). -/
noncomputable abbrev P5 : V5zCore.Kc5.Params K := Kc5Deployed.deployedParams5

/-- **The honest first message**: `ũ, ṽ`. -/
noncomputable def gOf (w : Secret) (coins : V5zCore.Coins5) : Kc5.WMsg K :=
  ⟨novK (honestUV w coins).1, novK (honestUV w coins).2⟩

/-- **The second message of `T`'s data**: `A₀, A₁` (`a`'s halves), `B₀`, `B₁ = b`. -/
noncomputable def msgOf (a b0 : Array E) (b : E) : Kc5.TMsg E :=
  ⟨novE (a.extract 0 (2 ^ 23)), novE (a.extract (2 ^ 23) (2 ^ 24)), novE b0, C b⟩

/-- `σ_u`, `σ_v` of the deployed index. -/
noncomputable def sigmaU5 : K[X] := novK hc5.sigmaCoeffs.1
noncomputable def sigmaV5 : K[X] := novK hc5.sigmaCoeffs.2

/-- **`D_u D_v`'s coefficients on the coset** at `α` (`quotientRaw`'s second array; the statement and the cells do
not enter it). -/
def ddArr (stmt : Statement) (α : E) : Array E := (quotientRaw hc5 stmt #[] #[] #[] #[] α).2

/-- **The `b` correction's denominator** at `α`. -/
def bden5 (stmt : Statement) (α : E) : E := (ddArr stmt α).getD (2 ^ 23) 0 + ofK sigmaTop

/-- The labels, `span(β₀ … β₂₃)`, in `E`. -/
noncomputable def labelsE : Finset E := (Finset.range (2 ^ 24)).image fun j ↦ ofK (point j)

/-- **The degenerate `α`**: a label, or a root of the `b` correction's denominator. -/
noncomputable def badAlpha (stmt : Statement) : Finset E :=
  labelsE ∪ Finset.univ.filter fun α ↦ bden5 stmt α = 0

/-! ## The algebra's statements -/

/-- **An index of `P5` with the deployed index's `σ_u, σ_v`.** -/
def IndexIface : Prop := ∃ I : Kc5.Index P5, I.sigmaU = sigmaU5 ∧ I.sigmaV = sigmaV5

/-- **The honest first message satisfies `P5`** at the statement's pins. -/
def CellsIface : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ coins : V5zCore.Coins5,
    P5.Sat (Kc5Deployed.stmtOf stmt) (Kc5.cells P5 (gOf w coins))

/-- **`h`** (`hCoeffs`) off the labels: `n'` coefficients, its top one zero (so `mul_x` is exact: `Σ_{T'} h = 0`, the
copies), and on `T'` it is `(ũ S_u D_v + ṽ S_v D_u) / (D_u D_v)`. -/
def HIface : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ (coins : V5zCore.Coins5) (α : E), α ∉ labelsE →
    (honestH w coins α).size = 2 ^ 23 ∧ (honestH w coins α).getD (2 ^ 23 - 1) 0 = 0 ∧
    ∀ I : Kc5.Index P5, I.sigmaU = sigmaU5 → I.sigmaV = sigmaV5 → ∀ y ∈ P5.T',
      (novE (honestH w coins α)).eval (algebraMap K E y) *
          ((Kc5.DuPoly I α).eval (algebraMap K E y) * (Kc5.DvPoly I α).eval (algebraMap K E y)) =
        (Kc5.mapE ((gOf w coins).u * Kc5.SuPoly I) * Kc5.DvPoly I α +
          Kc5.mapE ((gOf w coins).v.comp (X + 1) * Kc5.SvPoly I) * Kc5.DuPoly I α).eval (algebraMap K E y)

/-- **The honest second message is consistent** off `badAlpha`: the prover's `T` data is `tdOf a b0 b` and the
identity holds (`θ = Y³ = y3`). -/
def HonestIface : Prop :=
  ∀ (stmt : Statement) (w : Secret), Relation stmt w → ∀ (coins : V5zCore.Coins5) (α : E), α ∉ badAlpha stmt →
    ∃ (a b0 : Array E) (b : E), honestTData stmt w coins α = some (tdOf a b0 b) ∧ a.size = 2 ^ 24 ∧
      b0.size = 2 ^ 23 ∧ ∀ I : Kc5.Index P5, I.sigmaU = sigmaU5 → I.sigmaV = sigmaV5 →
        Kc5.Consistent5 y3 I (Kc5Deployed.stmtOf stmt) (gOf w coins) (msgOf a b0 b) α

/-- **The verifier's scalars are `P5`'s polynomials at `s`** (`s` off the pins' points): `Z'(s) · pinnedAt5` is
`(Z'/Z_{P'})(s) (x + v(s))`, `rowsNextAt5 = Z_{R'+1}(s)`, `w₂₃(s) = Z'(s)`, the verifier's `γ` is `P5`'s. -/
def ScalarIface : Prop :=
  (∀ (stmt : Statement) (s x : E), (∀ p ∈ pinPoints5, s + ofK p ≠ 0) →
    wAt5 s 23 23 * pinnedAt5 stmt s x =
      (Kc5.mapE (Kc5.cofPins P5)).eval s * (x + (Kc5.mapE (Kc5.pinPoly P5 (Kc5Deployed.stmtOf stmt))).eval s)) ∧
  (∀ s : E, rowsNextAt5 s 23 = (Kc5.mapE (Kc5.vRows1 P5)).eval s) ∧
  (∀ s : E, wAt5 s 23 23 = (Kc5.mapE (Kc5.vT' P5)).eval s) ∧
  gamma5 23 = algebraMap K E (P5.γ + 1)

/-- **The revealed values** are `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` and `σ_u(s), σ_v(s)`; the four
partial values are `ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1)`. -/
def ValsIface : Prop :=
  ∀ (w : Secret) (coins : V5zCore.Coins5) (s : E),
    honestVals w coins s = (Kc5.trueTriple (gOf w coins) s, (Kc5.mapE sigmaU5).eval s, (Kc5.mapE sigmaV5).eval s) ∧
      honestVals4 w coins s = Kc5.trueVals (gOf w coins) s

/-- `1 + w_k(s) ≠ 0` for `k < 23`: the coordinates `p_k` are defined. -/
def CoordsOK (s : E) : Prop := ∀ k < 23, 1 + wAt5 s 23 k ≠ 0

/-- **`W` at the witness claim's point** is its value. -/
def ReadWIface : Prop :=
  ∀ (w : Secret) (coins : V5zCore.Coins5) (s c0 c23 : E), CoordsOK s →
    tableEval (honestW w coins) (MaskHA.embedPoint ([c0] ++ ((coords5 s 23).drop 1).take 22 ++ [c23])) =
      normRest5 s 23 * wRead5 c0 c23 s (honestVals4 w coins s)

/-- **The index at the wiring claim's point** is its value. -/
def ReadIndexIface : Prop :=
  ∀ (w : Secret) (coins : V5zCore.Coins5) (s r : E), CoordsOK s →
    tableEval hc5.wiringTable5 (coords5 s 23 ++ [r]) =
      normAll5 s 23 * ((1 + r) * (honestVals w coins s).2.1 + r * (honestVals w coins s).2.2)

/-- **`T` at the copy claim's point** (digit coordinate `ζ/(1 + ζ)`, kind coordinate `D/(ζ + D)`): the scale
`ε N / ((1 + ζ)(ζ + D))` times `ζ q(s) + D P(s)`, `q = A₀ + ζ A₁`, `P = B₀ + ζ B₁`, whatever the masks. -/
def ReadTIface : Prop :=
  ∀ (coins : V5zCore.Coins5) (a b0 : Array E) (b : E), a.size = 2 ^ 24 → b0.size = 2 ^ 23 →
    ∀ s ζ D : E, CoordsOK s → 1 + ζ ≠ 0 → ζ + D ≠ 0 →
      tableEval (honestT coins (tdOf a b0 b))
          (MaskKer.point 24 (coords5 s 23) limbCoordinates.1.1 limbCoordinates.1.2 (ζ * (1 + ζ)⁻¹) (D * (ζ + D)⁻¹)) =
        limbCoordinates.2 * normAll5 s 23 * (1 + ζ)⁻¹ * (ζ + D)⁻¹ *
          (ζ * ((msgOf a b0 b).A₀.eval s + ζ * (msgOf a b0 b).A₁.eval s) +
            D * ((msgOf a b0 b).B₀.eval s + ζ * (msgOf a b0 b).B₁.eval s))

end PcsQuotient5.C5
