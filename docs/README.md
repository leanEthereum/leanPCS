# Design documents

The current figures are in [`../AGENTS.md`](../AGENTS.md), "Numbers"; superseded protocols and figures in
[`HISTORY.md`](HISTORY.md); the EIP draft is [`../eip-draft_leanPCS.md`](../eip-draft_leanPCS.md). Documents marked
history describe code that is no longer deployed.

## Shared

- [`night/eipfaithful.md`](night/eipfaithful.md): **the deployed model**, the EIP draft's leanPCS proof frame: the
  statement, `LEANPCS_VERIFIER`, the gas, membership v5d (§1–§6) and the recursion π2v10 (§7).
- [`PCS_CLAIM.md`](PCS_CLAIM.md): the EIP draft's PCS claim as `crates/pcs_claim` implements it (leanPCS's), and why
  the out-of-domain answer binds.
- [`leanpcs/zk_for_free.tex`](leanpcs/zk_for_free.tex): leanPCS's zero knowledge, the explanation of `formal/LeanPcs`
  (from leanVM, unchanged).
- [`ZK_PLAIN_WHIR.md`](ZK_PLAIN_WHIR.md): zero knowledge over plain WHIR openings by a masked layout of the committed
  table: the construction, its proof, its cost for the membership tables.
- [`PERF_PROVER.md`](PERF_PROVER.md): how the provers are measured, where their time goes, their speedups and what was
  rejected.
- [`MINIMAL.md`](MINIMAL.md): the audit for a minimal codebase (§0: what was done, `crates/whir` removed).
- [`LEAN_PORT.md`](LEAN_PORT.md): the Lean port (both lines, on the previous PCS) and what it leaves;
  [`LEAN_V5Z_PLAN.md`](LEAN_V5Z_PLAN.md): history, the plan of v5z's Lean port (the Lean files' headers cite its work
  packages).
- [`night/`](night/README.md): the design records of the night of 2026-12-19 and after, one a run, with their status.
- [`HISTORY.md`](HISTORY.md): superseded protocols and figures, by line and commit.

## Membership (`crates/membership`)

- [`membership/V5Z.md`](membership/V5Z.md): **the protocol**: §0 v5c (three revealed row values, the witness claim on
  a conic, the pruned masks), §1–§8 v5z, which v5c changes only where §0 says (the half domain, three claims, zero
  knowledge over plain WHIR by masked layouts and padding rows; soundness, zero knowledge, implementation).
- [`membership/V5Z160.md`](membership/V5Z160.md): **on leanPCS, deployed as v5d**: the proof frame's figures, the
  decisions (160 bits for what is enshrined, 128 for the protocol's own transcript), leanPCS as used, `T`'s masks,
  costs, tests and what the Lean must adapt.
- [`membership/V5Z_HIDING.md`](membership/V5Z_HIDING.md): the revealed values are uniform by the padding rows (v5c in
  one stage, §0; v5z in two).
- [`membership/V5Z_POLES.md`](membership/V5Z_POLES.md): the pole condition (P5z), its peeling and proof.
- [`membership/v5z-overview.tex`](membership/v5z-overview.tex), [`membership/v5z-key-ideas.tex`](membership/v5z-key-ideas.tex):
  v5z and its key ideas in two informal pages (LaTeX; build into the gitignored `.build/`).
- History: [`membership/PROTOCOL.md`](membership/PROTOCOL.md), the protocol before v5z (`pcs-quotient-kc3`, zero
  knowledge only over a zero-knowledge PCS);
  [`membership/V3.md`](membership/V3.md), [`membership/V5.md`](membership/V5.md), the designs v5z builds on (the
  linear copy argument; the half domain), which `V5Z.md` cites.

## leanVM by recursion

π1 (`crates/leanvm/univariate`):
- [`leanvm/univariate/SPEC.md`](leanvm/univariate/SPEC.md): the univariate PIOP, π1-rec4's transcript, the claims'
  points, soundness and gas.
- [`leanvm/univariate/FLOCK.md`](leanvm/univariate/FLOCK.md): Flock's verifier as π1 runs it, and the Keccak-f[1600]
  block.
- [`leanvm/univariate/KECCAK.md`](leanvm/univariate/KECCAK.md): the Keccak VM's statement, workloads, capacity and
  vectors.
- [`leanvm/univariate/PROVER.md`](leanvm/univariate/PROVER.md): the prover.

π2 (`crates/leanvm/rec`):
- [`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md): the recursion: π1-rec4's verifier as π2's circuit (D8t's rows of
  8, §2.4), the public inputs, soundness and gas.
- [`leanvm/rec/PI2.md`](leanvm/rec/PI2.md): π2's PIOP, **π2v10** first (π2v8's PIOP in a proof frame), then the
  earlier versions as history.
- [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md): the recursion's move to leanPCS (2026-12-18): what changed for
  π1-rec4 and π2, the costs before and after, soundness.
- [`night/s32gas.md`](night/s32gas.md): **S32**, π2's circuit in rows of 32 (`2^23`), the prover-optimized option
  (benchmark 2.b: 78,344 gas, the recursion's prover −41%).
- [`night/s16.md`](night/s16.md): **S16**, π2's circuit in rows of 16, an option (`PI2_ROWS=16`): 762 B and 53,768
  gas, but `2^24` at 8 signatures (D8t's prover); `2^23` only below 80 Keccak-f. Why no width or layout between D8t
  and S32 keeps `2^23` for less calldata.
