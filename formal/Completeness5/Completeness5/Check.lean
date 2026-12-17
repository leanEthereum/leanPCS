-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md` WP-Q): the evaluated checks of v5z's completeness, on `formal/Statement5`'s
-- code and WP-K1's padded wiring (`formal/Kc5Circuit`).
import PcsQuotient5
import Kc5Circuit.Padded

/-!
# The evaluated checks

* **`wiringCheck5B`**: the `b` correction's denominator, a polynomial in `α` (`Bad.lean`), has `c₄ = c₃ = 0` and
  `(c₂, c₁, c₀ + c_u c_v) ≠ 0`, `c_k` the coefficient `n'` on the coset of the `k`-th elementary symmetric function of
  `D_u D_v`'s roots `x, σ_u(x), x + γ, σ_v(x)` (`ddCoef`).
* **`paddedSigmaB`**: `Statement5`'s padded wiring (`half::padded_sigma`, the prover's) is WP-K1's
  (`Kc5Circuit.paddedSigma`, the one the deployed instance `Kc5Deployed.deployedParams5` is made of).

Both are computed by `lake exe membership-v5z-wiring-check` (`Completeness5Test/WiringCheck.lean`); the kernel
cannot evaluate them at `2^24` cells.
-/

namespace PcsQuotient5.C5

open LeanVM.Parameters PcsQuotient PcsQuotient.Domain

/-- The coset's point `i`: `β₂₄ + B(i)`. -/
def cosetPt (i : ℕ) : K := cosetOffset 24 + point i

/-- `σ_u`'s value at the coset's point `i` (`quotientRaw`'s `suX`). -/
def suX5 (c : HalfCircuit) (i : ℕ) : K := (values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.1 (2 * 2 ^ 23))).getD i 0

/-- `σ_v`'s value at the coset's point `i`. -/
def svX5 (c : HalfCircuit) (i : ℕ) : K := (values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.2 (2 * 2 ^ 23))).getD i 0

/-- The elementary symmetric function `e_{4−k}` of `a, b, c, d` (`(α + a)(α + b)(α + c)(α + d) = Σ_k α^k e_{4−k}`). -/
def esym (a b c d : K) : ℕ → K
  | 0 => a * b * c * d
  | 1 => a * b * c + a * b * d + a * c * d + b * c * d
  | 2 => a * b + a * c + a * d + b * c + b * d + c * d
  | 3 => a + b + c + d
  | _ => 1

/-- `D_u D_v`'s `k`-th coefficient in `α` at the coset's point `i`. -/
def ddE (c : HalfCircuit) (k i : ℕ) : K :=
  esym (cosetPt i) (suX5 c i) (cosetPt i + point (2 ^ 23)) (svX5 c i) k

/-- `ddE c k` on the coset, the transforms done once. -/
def ddArrK (c : HalfCircuit) (k : ℕ) : Array K :=
  let su := values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.1 (2 * 2 ^ 23))
  let sv := values 24 (cosetOffset 24) (padTo c.sigmaCoeffs.2 (2 * 2 ^ 23))
  Array.ofFn (n := 2 ^ 24) fun i ↦
    esym (cosetPt i.val) (su.getD i.val 0) (cosetPt i.val + point (2 ^ 23)) (sv.getD i.val 0) k

theorem ddArrK_getD (c : HalfCircuit) (k : ℕ) {i : ℕ} (hi : i < 2 ^ 24) : (ddArrK c k).getD i 0 = ddE c k i := by
  unfold ddArrK ddE suX5 svX5
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn, hi, dite_true, Option.getD_some]

/-- **`c_k`**: the coefficient `n'` of `ddE k` on the coset. -/
def ddCoef (c : HalfCircuit) (k : ℕ) : K := (coefficients 24 (cosetOffset 24) (ddArrK c k)).getD (2 ^ 23) 0

/-- **The `b` correction's check** on a half circuit. -/
def wiringCheck5B (c : HalfCircuit) : Bool :=
  decide (ddCoef c 4 = 0) && decide (ddCoef c 3 = 0) &&
    !(decide (ddCoef c 2 = 0) && decide (ddCoef c 1 = 0) &&
      decide (ddCoef c 0 + c.sigmaCoeffs.1.getD (2 ^ 23 - 1) 0 * c.sigmaCoeffs.2.getD (2 ^ 23 - 1) 0 = 0))

/-- **The two padded wirings agree** on the membership circuit. -/
def paddedSigmaB : Bool :=
  (HalfCircuit.of (membership 22)).sigma == Kc5Circuit.paddedSigma (membership 22)

end PcsQuotient5.C5
