# Design documents

Each document describes the deployed code but those marked history or superseded; superseded protocols and figures
are in [`HISTORY.md`](HISTORY.md).
The current figures are in [`../AGENTS.md`](../AGENTS.md), "Numbers"; the EIP draft is
[`../eip-draft_leanPCS.md`](../eip-draft_leanPCS.md).

- [`PCS_CLAIM.md`](PCS_CLAIM.md): the EIP draft's PCS claim as `crates/pcs_claim` implements it (leanPCS's).
- [`ZK_PLAIN_WHIR.md`](ZK_PLAIN_WHIR.md): zero knowledge over plain (not zero-knowledge) WHIR openings by a masked
  layout of the committed table: the construction, its proof, its cost for the membership tables.
- [`PERF_PROVER.md`](PERF_PROVER.md): how the provers are measured, where their time goes, their speedups (the same
  proofs) and what was rejected.
- [`LEAN_PORT.md`](LEAN_PORT.md): the Lean port (both lines, on the previous PCS; not yet adapted to leanPCS) and what
  it leaves.
- [`LEAN_V5Z_PLAN.md`](LEAN_V5Z_PLAN.md): history, the plan of v5z's Lean port, carried out (the Lean files' headers
  cite its work packages).
- [`HISTORY.md`](HISTORY.md): superseded protocols and figures, by line and commit.
- Membership (`crates/membership`):
  - [`membership/V5Z.md`](membership/V5Z.md): **the protocol (v5z)**: the half domain, three claims, zero knowledge
    over plain WHIR by masked layouts and padding rows; its soundness, zero knowledge, implementation (its costs and
    gas there are on the previous PCS).
  - [`membership/V5Z160.md`](membership/V5Z160.md): **v5z on leanPCS, deployed**: the decisions (160 bits for what is
    enshrined, 128 for v5z's own transcript), leanPCS as used, the contract, `T`'s masks, costs and what the Lean must
    adapt.
  - [`membership/v5z-overview.tex`](membership/v5z-overview.tex), [`membership/v5z-key-ideas.tex`](membership/v5z-key-ideas.tex):
    an informal overview of v5z and its key ideas in two pages (LaTeX; build with
    `pdflatex -output-directory=.build`, the PDF stays in the gitignored `.build/`).
  - [`membership/V5Z_POLES.md`](membership/V5Z_POLES.md): v5z's pole condition (P5z), its peeling and proof.
  - [`membership/V5Z_HIDING.md`](membership/V5Z_HIDING.md): v5z's revealed values are uniform by the padding rows.
  - [`membership/PROTOCOL.md`](membership/PROTOCOL.md): **superseded** by v5z (its Rust removed): the previous
    protocol (circuit, tables, three claims), its soundness, its zero knowledge assuming a zero-knowledge PCS, its gas
    and how to integrate the contract (which applies to v5z's).
  - [`membership/V3.md`](membership/V3.md), [`membership/V5.md`](membership/V5.md): history, the designs v5z builds
    on (the linear copy argument; the half domain), kept because `V5Z.md` cites them.
- leanVM line, π1 (`crates/leanvm/univariate`):
  - [`leanvm/univariate/SPEC.md`](leanvm/univariate/SPEC.md): the univariate PIOP, π1-rec4's transcript, the claims'
    points, soundness and gas;
  - [`leanvm/univariate/FLOCK.md`](leanvm/univariate/FLOCK.md): Flock's verifier as π1 runs it, and the Keccak-f[1600]
    block;
  - [`leanvm/univariate/KECCAK.md`](leanvm/univariate/KECCAK.md): the Keccak VM's statement, workloads, capacity and
    vectors;
  - [`leanvm/univariate/PROVER.md`](leanvm/univariate/PROVER.md): the prover.
- leanVM line, π2 (`crates/leanvm/rec`):
  - [`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md): the recursion: π1-rec4's verifier as π2's circuit, the public
    inputs, soundness and gas;
  - [`leanvm/rec/PI2.md`](leanvm/rec/PI2.md): π2's PIOP, prover, verifier and contract;
  - [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md): the recursion on leanPCS (built): what changed for π1-rec4 and
    π2, `K320` in π2's circuit, the costs before and after, soundness.
