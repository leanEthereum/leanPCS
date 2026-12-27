<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_rec (π2 and the recursion's contract)

A Keccak VM proof verified on the EVM by recursion. π1 is `crates/leanvm/univariate`'s π1-rec4 (`KECCAK_REC4`,
`leanvm_rec::PI1`); π2 is a univariate SNARK of π1's verifier minus its openings. Its circuit (`circuit`) is compiled
from π1's recorded verifier graph and also hashes each of π1's three PCS claims, `h40("leanPCS-claim", c)`, in one of
two layouts: **Slow-Prover/Low-Gas**, D8t's rows of 8 at `2^24` positions (transcript `leanvm-rec-pi2v12`), and
**Fast-Prover/High-Gas**, S32's rows of 32 at `2^23` with the block fold (`PI2_ROWS=32`, `pi2::verifier::Fold`;
transcript `leanvm-rec-pi2v12-block`). π2 is **π2v12** (IV tag `leanvm-rec-iv-v7`; the IV binds the width and the
layout; π1's and π2's transcripts are one chain, `evm_link::chain`): the linear copy argument with virtual pushes (one
claim on `Q`, the setup `σ` alone) as the PIOP contract of a leanPCS proof frame (`pi2::contract`): it runs π2's
verifier on `claim ‖ transcript` and returns `pcs_statement` of π1's three claims (their hashes read from the
transcript) and π2's three.

On the real π1-rec4 proofs (`crates/leanvm/univariate/tests/vectors/keccak{8,128}_rec4.txt`): a proof frame of 570 B
and 41,480 gas in D8t, at 8 and 128 signatures; 834 B and 59,865 gas at 8 signatures in S32
([`AGENTS.md`](../../../AGENTS.md), "Numbers"). Design: [`docs/recursion.md`](../../../docs/recursion.md) (π2, its
circuit and PIOP) and [`docs/frame.md`](../../../docs/frame.md) (the proof frame).

```sh
cargo test --release -p leanvm_rec                                                          # circuit, PIOP, contract
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas        # π2's circuit and gas, 8, 128 and 400
PI2_VECTOR=keccak128_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture dropped_claim_end_to_end   # F's claim encoded
cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture   # the circuit audited, targeted cheats
LEANVM_TRACE=<trace dir> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture   # trace → π1 → π2, timed
PI2_ROWS=32 PI2_CUT=22 cargo test --release -p leanvm_rec --test hybrid -- --ignored --nocapture hybrid_end_to_end   # p2 (21: p5), docs/hybrid.md
```

`real_end_to_end` proves π2 on the real π1-rec4 proof, verifies its openings, and runs `LEANPCS_VERIFIER` on the
proof frame: the statement is `pcs_statement` of the six claims the openings prove, and changed bytes are rejected.
`pipeline` runs the recursion from a Keccak VM trace (`crates/leanvm/univariate/src/prover/dump_keccak`): the
per-circuit setup once, then warm passes of π1-rec4's proof and openings (π2's witness compiled on π1's stream while
π1's openings run, `prover::prove::prove_streaming`), π2's proof and openings, each phase's median; every pass's proofs
equal the first's, and at the reference trace π1's stream equals the committed vector's and the four fingerprints are
pinned. It runs in a low-memory mode by default (`PIPELINE_FAST=1` for the fast one). Build with
`RUSTFLAGS="-C target-cpu=native"` for timings.
