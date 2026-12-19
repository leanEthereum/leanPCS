-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-M): v5c's knowledge soundness at the deployed instance, closed.
import Soundness5.Deployed
import PcsBridge5.Index
import PcsBridge5.CellsRead

/-!
# v5c's knowledge soundness, end to end

**`V5z.knowledgeSoundness : PcsQuotient5.KnowledgeSoundness5 Soundness5.ksBound5`**, with no hypothesis: the
experiment of `Security.lean` (the setup committing the deployed index `halfCircuit22.wiringTable5` over one random
permutation, the adversary of at most `Q` calls of `π`, `π⁻¹`, the verifier `verifyWith5 … 22` over `π`), the
extractor `PcsQuotient5.extractor5` (computable). `Soundness5.knowledgeSoundness5_of_index` at PcsBridge5's index
(`σ_u, σ_v` the novel-basis polynomials of the committed table) and W's reading (`cells_readW5`); the pole condition
is `Kc5Deployed.p5z_deployed` (proved from the circuit's structure), `Y³ ∉ K` is `y3_not_mem_range`, the rounds' error
is `roundError_ofCantor5` (≤ 2^-166).

**The bound** (`ksBound5_le`): for `Q ≤ 2^64`, `ksBound5 Q ≤ (Q + 2^22) · 2^-126 + 2^-378`, from
`deployedBound5 (setup + Q)` (three WHIR openings at `26`, `24`, `28` variables, `2^-128` a query each, the binding of
`W`'s and `T`'s lists, the chain at `2^-164` a query) and the random-permutation transfer.
-/

namespace V5z

/-- **v5c's knowledge soundness**, at the deployed instance, with no hypothesis. -/
theorem knowledgeSoundness : PcsQuotient5.KnowledgeSoundness5 Soundness5.ksBound5 :=
  Soundness5.knowledgeSoundness5_of_index PcsBridge5.index5 PcsBridge5.index5_sigmaU PcsBridge5.index5_sigmaV
    PcsBridge5.cells_readW5

end V5z

/-- info: 'V5z.knowledgeSoundness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms V5z.knowledgeSoundness

/-- info: 'Soundness5.ksBound5_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Soundness5.ksBound5_le
