-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): the computable reading of `W` that v5z's extractor and the bridge share.
import PcsQuotient5.Index
import PcsQuotient5.Layout
import Kc5Circuit.Padded

/-!
# `W`'s cells, read off its table (computable)

`W` (`2^26` words, the `h, a` layout of `MaskHA`) holds `ũ`'s then `ṽ`'s novel-basis coefficients over
`T' = span(β₀ … β₂₂)` at its data positions (`MaskHA.dataIndex 26 j`, `j < 2^24`; `Prover.lean`'s `witnessTable5`).
The cells (index `c = 4 r + j`, `X, Y, C, V` of row `r`; `half::label`) sit at position `c / 2` of the column
`column c` (`ũ` for the roles `X, V`, `ṽ` for `Y, C`, v5c): row `r`'s `X, Y, C, V` are `ũ(y), ṽ(y), ṽ(y + 1), ũ(y + 1)`
(`Prover.lean`'s `columnCoeffs` inverted):

* `dataOfW5`: the `2^24` data words of a `2^26`-word table;
* `cellsOfW5`: the `2^24` cell values, `ũ` and `ṽ` evaluated on `T'` (`Domain.values 23 0`);
* `halfCircuit22`: the deployed half circuit (`membership 22`, its padded wiring as `Kc5Circuit` transcribes it),
  whose `wiringTable5` the setup commits (the index, `24` variables).
-/

namespace PcsBridge5

open LeanVM.Parameters PcsQuotient PcsQuotient.Domain PcsQuotient5

/-- **`W`'s data**: word `j < 2^24` at `MaskHA.dataIndex 26 j`. -/
def dataOfW5 (entries : Array K) : Array K :=
  Array.ofFn (n := 2 ^ 24) fun j ↦ entries.getD (MaskHA.dataIndex 26 j.val) 0

/-- **The cells `W` holds**: cell `c < 2^24` is `ũ` (`column c = 0`) or `ṽ` at the position `c / 2` of `T'`,
`ũ`'s coefficients the data's first `2^23` words, `ṽ`'s the next. -/
def cellsOfW5 (entries : Array K) : Array K :=
  let d := dataOfW5 entries
  let uv := values 23 0 (d.extract 0 (2 ^ 23))
  let vv := values 23 0 (d.extract (2 ^ 23) (2 ^ 24))
  Array.ofFn (n := 2 ^ 24) fun c ↦ if PcsQuotient5.column c.val = 0 then uv.getD (c.val / 2) 0 else vv.getD (c.val / 2) 0

/-- **The deployed half circuit**: `membership5 22` (v5c's circuit) with its padded wiring as `formal/Kc5Circuit` transcribes it
(`Kc5Circuit.paddedSigma`, the wiring of the padded rows: the σ of `Kc5Deployed.deployedParams5`, on which the pole
condition is proved). Statement5's `HalfCircuit.of (membership5 22)` uses its own transcription
(`PcsQuotient5.paddedSigma`, `half::padded_sigma`'s loop); both are differential-tested against the Rust, and their
agreement is proved (`PcsQuotient5.paddedSigma_agree`, `Soundness5/SigmaEq.lean`), so this is `HalfCircuit.of
(membership5 22)` (`V5z.halfCircuit22_eq`). The setup commits this circuit's `wiringTable5`, so the index the theorems use is
the one `deployedParams5` carries. -/
def halfCircuit22 : HalfCircuit := ⟨membership5 22, Kc5Circuit.paddedSigma (membership5 22)⟩

end PcsBridge5
