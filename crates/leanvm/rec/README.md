<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_rec (π2 and the recursion's contract)

A Keccak VM proof verified on the EVM by recursion. π1 is `crates/leanvm/univariate`'s π1-rec4 (`KECCAK_REC4`,
`leanvm_rec::PI1`); π2 is a univariate SNARK of π1's verifier minus its openings. Its circuit (`circuit`) is compiled
from π1's recorded verifier graph in D8t's rows of 8 and also hashes each of π1's three PCS claims,
`h40("leanPCS-claim", c)`. π2 is **π2v10** (transcript `leanvm-rec-pi2v10`, IV tag `leanvm-rec-iv-v4`): π2v8's PIOP
(the linear copy argument with virtual pushes, one claim on `Q`, the setup `σ` alone) as the PIOP contract of a
leanPCS proof frame (`pi2::contract`): it runs π2's verifier on `claim ‖ transcript` and returns `pcs_statement` of
π1's three claims (their hashes read from the transcript) and π2's three.

On the real 128-signature proof (`crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`): a proof frame of
570 B and 41,480 gas ([`AGENTS.md`](../../../AGENTS.md), "Numbers"). Design: [`SPEC-REC.md`](../../../docs/leanvm/rec/SPEC-REC.md)
(the recursion), [`PI2.md`](../../../docs/leanvm/rec/PI2.md) (π2's PIOP),
[`docs/night/eipfaithful.md`](../../../docs/night/eipfaithful.md) §7 (the proof frame).

```sh
cargo test --release -p leanvm_rec                                                          # circuit, PIOP, contract
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas        # π2's circuit and gas, 128 and 400
PI2_VECTOR=keccak128_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture dropped_claim_end_to_end   # F's claim encoded
cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture   # the circuit audited, targeted cheats
LEANVM_TRACE=<trace dir> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture   # trace → π1 → π2, timed
```

`real_end_to_end` proves π2 on the real π1-rec4 proof, verifies its openings, and runs `LEANPCS_VERIFIER` on the
proof frame: the statement is `pcs_statement` of the six claims the openings prove, and changed bytes are rejected.
`pipeline` runs the recursion from a Keccak VM trace (`crates/leanvm/univariate/src/prover/dump_keccak`): the
per-circuit setup once, then warm passes of π1-rec4's proof and openings (π2's witness compiled on π1's stream while
π1's openings run, `prover::prove::prove_streaming`), π2's proof and openings, each phase's median; every pass's proofs
equal the first's, and at the reference trace π1's stream equals the committed vector's and the four fingerprints are
pinned. It runs in a low-memory mode by default (`PIPELINE_FAST=1` for the fast one). Build with
`RUSTFLAGS="-C target-cpu=native"` for timings.
