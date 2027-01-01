<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_rec_2 (π2 and the recursion's contract)

A leanVM guest's proof verified on the EVM by recursion. U is the stock leanVM prover's proof of a prepared guest
(`guest`), and π1 is `crates/leanvm/rec_1`'s proof that the stock verifier accepts U; π2 is a univariate SNARK of π1's
verifier minus its openings. Its circuit (`circuit`) is compiled
from π1's recorded verifier graph (`inner`) and also hashes each of π1's three PCS claims, `h40("leanPCS-claim", c)`, in
one of two layouts: **Slow-Prover/Low-Gas**, D8t's rows of 8 at `2^23` positions (transcript `leanvm-rec-pi2v12`), and
**Fast-Prover/High-Gas**, S32's rows of 32 at `2^22` with the block fold (`PI2_ROWS=32`, `pi2::verifier::Fold`;
transcript `leanvm-rec-pi2v12-block`). π2 is **π2v12** (IV tag `leanvm-rec-iv-v7`; the IV binds the width and the
layout; π1's and π2's transcripts are one chain, `evm_link::chain`): the linear copy argument with virtual pushes (one
claim on `Q`, the setup `σ` alone) as the PIOP contract of a leanPCS proof frame (`pi2::contract`): it runs π2's
verifier on `claim ‖ transcript` and returns `pcs_statement` of π1's three claims (their hashes read from the
transcript) and π2's three.

One deployment of π1 proves each run of a guest program with a stack log of at most its capacity
(`pipeline::CAPACITY`, 30), at each stock rate. On the prepared guests (`mobile/e2e/stock-guest`) at 8, 128 and 400
signatures and at the rates 1/2 and 1/4, a proof frame has 522 B and 38,408 gas in D8t, 786 B and 58,892 gas in S32
([`AGENTS.md`](../../../AGENTS.md), "Numbers"). Design: [`docs/recursion.md`](../../../docs/recursion.md) (π2, its
circuit and PIOP), [`docs/pi1.md`](../../../docs/pi1.md) (π1) and [`docs/frame.md`](../../../docs/frame.md) (the
proof frame).

```sh
cargo test --release -p leanvm_rec_2                                                          # circuit, PIOP, contract
export LEANVM_GUEST=<prepared guest>   # the pi1 test also takes a list of guests, separated as in PATH
cargo test --release -p leanvm_rec_2 --test pi1 -- --ignored --nocapture --test-threads 1   # U → π1 → π2, both folds
cargo test --release -p leanvm_rec_2 --test pi2_real -- --ignored --nocapture real_gas        # π2's circuit and gas
cargo test --release -p leanvm_rec_2 --test pi2_real -- --ignored --nocapture real_end_to_end
cargo test --release -p leanvm_rec_2 --test pi2_real -- --ignored --nocapture dropped_claim_end_to_end   # F's claim encoded
cargo test --release -p leanvm_rec_2 --test circuit_audit -- --ignored --nocapture   # the circuit audited, targeted cheats
cargo test --release -p leanvm_rec_2 --test pipeline -- --ignored --nocapture   # guest → U → π1 → π2, timed
```

`real_end_to_end` proves π2 on π1's real proof, verifies its openings, and runs `LEANPCS_VERIFIER` on the
proof frame: the statement is `pcs_statement` of the six claims the openings prove, and changed bytes are rejected.
`pipeline` runs the recursion from a prepared guest: the deployment's setup once, then warm passes of U, π1's proof and
openings (π2's witness replayed on π1's stream while π1's openings run), π2's proof and openings, each phase's median;
every pass's proofs equal the first's. It runs in a low-memory mode by default (`PIPELINE_FAST=1` for the fast one,
`PIPELINE_FILES=1` for file mappings). Build with `RUSTFLAGS="-C target-cpu=native"` for timings.

The guest file includes the stock rate and the execution sizes, which give the height class of the run. The `guest`
preparer takes the rate. `bench.sh` uses 1/4 at eight signatures and 1/2 at 128 and 400 signatures. A run above the
capacity fails before any proof work.
