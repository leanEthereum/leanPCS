<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `ZK5End`: v5z is zero knowledge over plain WHIR (WP-P)

WP-P of [`docs/LEAN_V5Z_PLAN.md`](../../docs/LEAN_V5Z_PLAN.md) §2(e). Build:
`cd formal/EndToEnd && lake build ZK5End` (on a build host, never the Mac; `#guard_msgs` checks the axioms).

- **`ZK5End.Defs`**: the experiment of v5z over a PCS (`pcsExperiment5`; the deployed one `realExperiment5`, plain
  WHIR on the masked layouts, uniform `Coins5`), `ZeroKnowledgeWith5` (`Security.lean`'s `ZeroKnowledgeWith` for
  `Proof5`), the simulator's model `progOracle` (the lazily sampled permutation with programmed edges behind its own,
  `MerkleHide.permWith`), the plain PCS simulator (`simCommit`: fresh level-0 chain answers, the tree over their
  digests, the out-of-domain point from the root; `simOpen`: a table of the layout with the claim's value and the
  committed answer, its mask uniform on the answer's fibre, every leaf's chain programmed, then mumbai's honest
  prover with the committed levels), the hybrids `hyb5 simW simT`, and **`simulator5`** in v5z's transcript order.
- **`ZK5End.Solve`**, **`ZK5End.Explicit`**: the simulator makes no choice. `fakeData` and `maskShift` are explicit
  linear solves (`Solve.solveLin`: a greedy scan keeps at most three coordinates whose weights are independent, then
  the unique solution on them, `fakeData_unique`, `maskShift_unique`), meeting their specifications (`fakeData_spec`,
  `maskShift_spec`, `fixMask_spec`); `simulator5_eq_with`: `simulator5` is the template `simulator5With` at those two
  functions, a function of the statement only.
- **`ZK5End.End`**: **`V5z.zeroKnowledge_plain`**, `ZeroKnowledgeWith5 (realPcs …) simS₀ simulator5 progOracle ζ`
  with no `PcsZeroKnowledge` hypothesis, `ζ Q = [εMerkle QpW Q + εBad + εSinK] + [εMerkle QpT Q + εBad + εSinK] +
  [εRevealBad + εSinK + εfs Q]` (`εMerkle Qp Q = 2^-1040 + (Q + Qp) 2^-1062`, `εBad = 9/2^128`, `εSinK = 2^-128`,
  `εRevealBad = |K|^11/|K|^padRows`), by the chain `realExperiment5 ≈ hyb5 true false ≈ hyb5 true true ≈ simulator5`
  (`zeroKnowledge_plain_of_steps`).

**What remains**: the three steps are hypotheses, `StepW`, `StepT`, `StepReveal` (each a closeness of two concrete
experiments above). `StepW`/`StepT` are Theorems 1 and 5 (`PlainZkTable.theorem1`, `theorem5`, numbers
`two_merkleTerm_le`, WP-E's `BadBound … (9/2^128)`) **with the claim point chosen after the commitment**, lifted to
v5z by a reduction running the rest of the proof with the witness; today's `OpeningZK` fixes the point first
(`formal/V5zCore/README.md`, "Composition"). `StepReveal` is `Zk5Reveal.revealedUniform5` on v5z's tables, the
answers' uniformity from the masks, and WP-O's Fiat–Shamir phase (as `formal/EndToEnd/ZK/PcsTrace.lean` does for the
current protocol).
