-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
import PcsBridge5.Cells
import PcsBridge5.Basic
import PcsBridge5.Read
import PcsBridge5.Claims
import PcsBridge5.Tau5
import PcsBridge5.Constants
import PcsBridge5.Pins
import PcsBridge5.Accepts
import PcsBridge5.Index
import PcsBridge5.CellsRead
import PcsBridge5.Deployed

/-!
# `PcsBridge5` (WP-M of `docs/LEAN_V5Z_PLAN.md`): v5z's claims as `formal/Kc5`'s decision

On `Kc5Deployed.deployedParams5` over mumbai's `K ⊂ E`:

| File | What |
|---|---|
| `Cells.lean` | `W`'s data and cells read off its table (`dataOfW5`, `cellsOfW5`, computable), the deployed half circuit (`halfCircuit22`, on `Kc5Circuit.paddedSigma`) |
| `Basic.lean` | a coordinate inserted anywhere (`mle_insertNth`), lists with an element inserted (`getD_insert`), columns as `K`-tables (`colK`, `colEval_eq`) |
| `Read.lean` | **`readW5`** (`W`'s data at `h = 1, a = 0`: `ũ, ṽ`), **`readT5`** (`T`'s slots at `a = 0` on `1, Y², Y, Y³`: `A₀, A₁, B₀, B₁`), `wiringCol5`, `suTab`, `svTab`; `idx_insertNth`, `wData_eq` (the extractor's `MaskHA.dataIndex`) |
| `Claims.lean` | the claims on the tables as polynomial values: `colEval_witness`, `colEval_wiring`, `colEval_copy`; `NonDeg` (`degenerate5 = false`), the scales |
| `Tau5.lean` | `rowsVanishing5 23` by kernel evaluation, one elimination step at a time |
| `Constants.lean` | the instance's fixed polynomials at `s`: `vT'_eval` (`w₂₃`), `vRows1_eval` (`rowsNextAt5`), `cofPins_mul_nodE` |
| `Pins.lean` | `kap_eq`: `(Z'/Z_{P'})(s)(x + v(s)) = Z'(s) · pinnedAt5` |
| `Accepts.lean` | **`accepts_of_claims5`**, `claimsAt5_spec`, `claimsAt5_lengths`, **`y3_not_mem_range`** |
| `Index.lean` | **`index5`**: the committed wiring table as `Kc5`'s index (`hu`, `hv`) |
| `CellsRead.lean` | **`cells_readW5`**: the extractor's cells (`cellsOfW5`) are `Kc5.cells` of `readW5` |
| `Deployed.lean` | **`accepts_of_claims5_deployed`**: at `index5` |
-/

/-- info: 'PcsBridge5.accepts_of_claims5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.accepts_of_claims5

/-- info: 'PcsBridge5.claimsAt5_lengths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.claimsAt5_lengths

/-- info: 'PcsBridge5.y3_not_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.y3_not_mem_range

/-- info: 'PcsBridge5.readW5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.readW5

/-- info: 'PcsBridge5.readT5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.readT5

/-- info: 'PcsBridge5.wData_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.wData_eq

/-- info: 'PcsBridge5.accepts_of_claims5_deployed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.accepts_of_claims5_deployed

/-- info: 'PcsBridge5.cells_readW5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsBridge5.cells_readW5
