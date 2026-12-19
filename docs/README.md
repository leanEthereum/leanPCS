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
- [`night/`](night/): **the night's design notes** (2026-12-19, branch `night-opt`), one a run, each with its
  measurements, its soundness (and for membership zero-knowledge) argument as `Q/ε`, and its dead ends. They are the
  design of what changed that night; the documents below point to them:
  - membership: [`night/mgas.md`](night/mgas.md) (**v5c**: three revealed row values, the witness claim on a conic;
    why the family has little more to give), [`night/mmask.md`](night/mmask.md) (**the pruned masks**, Lemmas 3' and
    6' by triangular separation), [`night/mprov.md`](night/mprov.md) (the prover on AVX2),
    [`night/mtsplit.md`](night/mtsplit.md) (why `T` is `2^28`; the `b` correction on `q`'s values),
    [`night/mmem2.md`](night/mmem2.md) (`crates/prover_alloc`, trimmed trees), [`night/mxor.md`](night/mxor.md) (XOR
    nets in the copy argument: a negative result);
  - recursion: [`night/rd8t.md`](night/rd8t.md) (**D8t**, Keccak-f in rows of 8), [`night/rlcvp.md`](night/rlcvp.md)
    (**π2v7**, the linear copy argument with virtual pushes), [`night/rgas2.md`](night/rgas2.md) (**π2v8**, no setup
    constant; the inventory and dead ends), [`night/rprov.md`](night/rprov.md), [`night/rtime.md`](night/rtime.md),
    [`night/rmem2.md`](night/rmem2.md) (the pipeline's time on AVX2 and its memory);
  - both: [`night/fscan.md`](night/fscan.md) (the frame scan, reverted, and the frame's length check),
    [`night/ideas.md`](night/ideas.md) and [`night/fable-ideas.md`](night/fable-ideas.md) (first-principles redesigns
    and a gas model, `night/ideas/gas_model.py`; estimates). π2v6 (`rgas`, not taken) is on branch `night-pi2v6`.
- Membership (`crates/membership`):
  - [`membership/V5Z.md`](membership/V5Z.md): **the protocol, v5c** (§0: three revealed row values, the witness
    claim on a conic, the pruned masks) and v5z, which it changes (§1–§8: the half domain, three claims, zero
    knowledge over plain WHIR by masked layouts and padding rows; its soundness, zero knowledge, implementation, its
    costs and gas there on the previous PCS).
  - [`membership/V5Z160.md`](membership/V5Z160.md): **on leanPCS, deployed**: v5c's figures, then v5z's switch: the
    decisions (160 bits for what is enshrined, 128 for the protocol's own transcript), leanPCS as used, the contract,
    `T`'s masks, costs and what the Lean must adapt.
  - [`membership/v5z-overview.tex`](membership/v5z-overview.tex), [`membership/v5z-key-ideas.tex`](membership/v5z-key-ideas.tex):
    an informal overview of v5z and its key ideas in two pages (LaTeX; build with
    `pdflatex -output-directory=.build`, the PDF stays in the gitignored `.build/`).
  - [`membership/V5Z_POLES.md`](membership/V5Z_POLES.md): v5z's pole condition (P5z), its peeling and proof.
  - [`membership/V5Z_HIDING.md`](membership/V5Z_HIDING.md): the revealed values are uniform by the padding rows (v5c in
    one stage, §0; v5z in two).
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
  - [`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md): the recursion: π1-rec4's verifier as π2's circuit (D8t's rows
    of 8, §2.4; D16v's as history), the public inputs, soundness and gas;
  - [`leanvm/rec/PI2.md`](leanvm/rec/PI2.md): π2's PIOP, **π2v8** (its section first: the linear copy argument with
    virtual pushes, one claim on `Q`, the setup `σ` alone), then π2v5's prover, verifier and contract as history;
  - [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md): the recursion on leanPCS (built): what changed for π1-rec4 and
    π2v5, `K320` in π2's circuit, the costs before and after, soundness.
