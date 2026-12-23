-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP0, R9; `docs/membership/V5Z.md` §1–2). The v5z Rust (`protocol.rs`) is not
-- written yet: these fix what `Statement5` (WP-L) transcribes and the Rust must follow.
import V5zCore.Layout
import PcsQuotient.Reduction

/-!
# v5z's protocol skeleton: sizes, the transcript order, the prover's randomness, the reduction's proof

* **Sizes** (`V5Z.md`): `2^22` rows, `usedRows = 3,878,615` of them the circuit's, `padRows = 315,689` padding rows
  (`X, C, Y` uniform, `V = Y + C + X C`, every cell a fixed point of `σ`, `half::padded_sigma`); `W` at `2^26`
  (`wLayout`), the index at `2^24`, `T` at `2^28` (`tLayout`).
* **The transcript** (`transcript5`; Keccak-256 chain as today, label `membership-v5c`; v5c, `docs/night/mgas.md`):
  absorb `W`'s commitment (root halves, out-of-domain answer), squeeze `α`; absorb `T`'s, squeeze `s`; absorb
  `X, C, S = V + Y, next_u, next_v` in that order; squeeze `t`, `r` in that order (the witness claim's conic point
  `c₂₃ = t`, `c₀ = (t + s)/(1 + t + s)`).
* **The prover's randomness** (`Coins5`): the padding rows' `X, C, Y` words, `W`'s and `T`'s mask coordinates
  (`wLayout.maskDim = 3 · 2^24`, `tLayout.maskDim`). Uniform in the theorems; the deployed prover's from a KDF.
* **The reduction's proof** (`ReductionProof5`): the two commitments' scalars, the three revealed values
  `X, C, S` (`ũ(s), ṽ(s+1), ũ(s+1) + ṽ(s)`), `next_u = σ_u(s)`, `next_v = σ_v(s)`.
-/

namespace V5zCore

open LeanVM.Parameters

/-- Rows, `2^22`. -/
def logRows5 : ℕ := 22

/-- The membership circuit's rows (`membership()`'s `used_rows`). -/
def usedRows : ℕ := 3878615

/-- **The padding rows**: every row from `usedRows` on. -/
def padRows : ℕ := 2 ^ 22 - usedRows

theorem padRows_eq : padRows = 315689 := by decide

/-- The index's variables: `(σ_u, σ_v)`'s `2^24` coefficients. -/
def indexVars : ℕ := 24

theorem wLayout_n : wLayout.n = 26 := rfl
theorem tLayout_n : tLayout.n = 28 := rfl
theorem wLayout_maskDim : wLayout.maskDim = 3 * 2 ^ 24 := rfl

/-- **The transcript's events**, in order (`V5Z.md` §2, "Transcript"). -/
inductive Event5
  /-- Absorb `W`'s commitment: its root's two halves, its out-of-domain answer. -/
  | commitW
  /-- Squeeze the copy challenge `α`. -/
  | alpha
  /-- Absorb `T`'s commitment. -/
  | commitT
  /-- Squeeze the evaluation point `s`. -/
  | s
  /-- Absorb `X, C, S` (`i = 0 … 2`). -/
  | val (i : Fin 3)
  /-- Absorb `next_u = σ_u(s)`, then `next_v = σ_v(s)`. -/
  | nextU
  | nextV
  /-- Squeeze the witness claim's conic parameter `t`, then the wiring claim's `r`. -/
  | t
  | r
  deriving DecidableEq, Repr

/-- **The transcript order** (`W`, `α`, `T`, `s`, `X C S next_u next_v`, `t r`), which the Rust v5c and
`Statement5` follow. -/
def transcript5 : List Event5 :=
  [.commitW, .alpha, .commitT, .s, .val 0, .val 1, .val 2, .nextU, .nextV, .t, .r]

/-- **The prover's randomness**: each padding row's `X, C, Y` (its `V = Y + C + X C`), `W`'s and `T`'s mask
coordinates. -/
structure Coins5 where
  pad : Fin padRows → K × K × K
  maskW : Fin wLayout.maskDim → K
  maskT : Fin tLayout.maskDim → K

/-- **The reduction's proof** (`ReductionProof`, v5c): `W`'s and `T`'s scalars, `X, C, S` at `s`, `next_u`,
`next_v`. -/
structure ReductionProof5 where
  witness : PcsQuotient.CommitmentScalars
  table : PcsQuotient.CommitmentScalars
  vals : Fin 3 → E
  nextU : E
  nextV : E

end V5zCore
