-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/index.rs` (`Index::new`, `coset`, `half_offset`,
-- `b_denominator`). The commitment is `formal/Statement`'s (`PcsQuotient.commitmentWith`, leanerVM's WHIR
-- commitment, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Half

/-!
# v5z's index

What depends on the circuit alone (`v5z/index.rs`): the wiring's two half polynomials `σ_u`, `σ_v` (degree `< n'`),
`σ_u(y)` the label of the successor of the `ũ`-cell at `y ∈ T'`, `σ_v(y)` that of the `ṽ`-cell at `y + 1` (the copy
slot at `y`, v5c). **The committed table**
(`wiringTable5`) is their coefficients in the novel basis, `σ_u`'s then `σ_v`'s (`2^m` words, `m` variables, the top
one choosing `σ_v`); its root and out-of-domain answer are the verifier's index commitment (`indexCommitmentWith5`).
The prover's other precomputations (the values on the quotient's coset, `D_u D_v`'s coefficients, `Z'/Z_{P'}`) are
computed where the prover needs them (`Prover.lean`), from these.

`Index::new` asserts the pole condition (`HalfCircuit.poleConditionHolds`) and that the `b` correction's
denominator is not the zero polynomial in `α`; neither changes the commitment.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol PcsQuotient PcsQuotient.Domain

/-- The cells' variables, `m = logRows + 2`. -/
def HalfCircuit.cellVars (c : HalfCircuit) : ℕ := c.logRows + 2

/-- **`σ_u`, `σ_v` on `T'`** (`su_vals`, `sv_vals`): at position `j < n'`, the label of the successor of the `ũ`-cell
at `j` (`cellAt j 0`), of the `ṽ`-cell at `j + 1` (`cellAt (j ^^^ 1) 1`: the copy slot's second cell). -/
def HalfCircuit.sigmaVals (c : HalfCircuit) : Array K × Array K :=
  let n := 2 ^ c.cellVars
  let np := n / 2
  (Array.ofFn (n := np) fun j ↦ halfLabel (c.sigma.getD (cellAt j.val 0) 0) n,
   Array.ofFn (n := np) fun j ↦ halfLabel (c.sigma.getD (cellAt (j.val ^^^ 1) 1) 0) n)

/-- **`σ_u`, `σ_v`'s coefficients** in the novel basis over `T'` (`su_c`, `sv_c`; `n'` each). -/
def HalfCircuit.sigmaCoeffs (c : HalfCircuit) : Array K × Array K :=
  let (su, sv) := c.sigmaVals
  (coefficients (c.cellVars - 1) 0 su, coefficients (c.cellVars - 1) 0 sv)

/-- **The committed wiring table** (`Index::new`): `σ_u`'s coefficients then `σ_v`'s, `2^m` words. -/
def HalfCircuit.wiringTable5 (c : HalfCircuit) : Array K :=
  let (su, sv) := c.sigmaCoeffs
  su ++ sv

/-- **`coset`** (`index.rs`): the offset `β_m` of the quotient's coset `β_m + span(β₀ … β_{m−1})`. -/
def cosetOffset (m : ℕ) : K := betaAt m

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The index commitment** over `F` (`Index::commit`): the PCS commitment of the wiring table, `m` variables. -/
def HalfCircuit.indexCommitmentWith5 (c : HalfCircuit) : m Commitment := do
  return (← commitmentWith F c.cellVars c.wiringTable5).2

end With

end PcsQuotient5
