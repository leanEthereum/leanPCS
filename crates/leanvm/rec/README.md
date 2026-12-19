<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# leanvm_rec (π2 and the recursion's contract)

A Keccak VM proof verified on the EVM by recursion. π1 is `crates/leanvm/univariate`'s π1-rec4 (`KECCAK_REC4`,
`leanvm_rec::PI1`); π2 is a univariate SNARK of π1's verifier minus its
openings, its circuit compiled from π1's recorded verifier graph (`circuit`, D8t: rows of 8, `docs/night/rd8t.md`), which also hashes π1's three
claims; the contract (`pi2::contract`) runs π2's verifier only and checks π1's three (by their `K320` payloads, the
frame's payloads 0 … 2, which the circuit computes) and π2's three claims declared in its transaction's frame of PCS
claims, each the EIP draft's PCS claim, leanPCS's (`crates/pcs_claim`'s `lean_pcs`: a commitment's 40-byte root and
out-of-domain answer, one point, its value; one opening a claim).

On the real 128-signature proof (the reference, `crates/leanvm/univariate/tests/vectors/keccak128_rec4.txt`):
377 B of calldata (the last byte the frame's index) and 50,552 gas with its frame of PCS claims (six) and their PCS
gas (`docs/night/rgas2.md`, `docs/night/fscan.md`;
[`AGENTS.md`](../../../AGENTS.md), "Numbers", has the figures as they are adopted). π2 is **π2v8** (transcript
`leanvm-rec-pi2v8`, IV tag `leanvm-rec-iv-v4`): π2v7's PIOP (`docs/night/rlcvp.md`: the linear copy argument with
virtual pushes, one claim on `Q`, sixteen slots of `N` words) with the setup committing `σ` alone, the circuit's
constants made without `κ` (`docs/night/rgas2.md`), in D8t's rows of 8 (`docs/night/rd8t.md`). `PI2.md` states π2v8
first (its section "π2v8"), then π2v5 (π2v4's PIOP on leanPCS, transcript `leanvm-rec-pi2v5`,
[`LEANPCS.md`](../../../docs/leanvm/rec/LEANPCS.md)) as history.

Design: [`SPEC-REC.md`](../../../docs/leanvm/rec/SPEC-REC.md) (the recursion), [`PI2.md`](../../../docs/leanvm/rec/PI2.md)
(π2's PIOP).

```sh
cargo test --release -p leanvm_rec                                                          # circuit, PIOP, contract
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_gas        # π2's circuit and gas, 128 and 400
PI2_VECTOR=keccak128_rec4 cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture real_end_to_end
cargo test --release -p leanvm_rec --test pi2_real -- --ignored --nocapture dropped_claim_end_to_end   # F's claim encoded
cargo test --release -p leanvm_rec --test circuit_audit -- --ignored --nocapture   # the circuit audited, targeted cheats
LEANVM_TRACE=<trace dir> cargo test --release -p leanvm_rec --test pipeline -- --ignored --nocapture   # trace → π1 → π2, timed
```

`real_end_to_end` proves π2 on the real π1-rec4 proof, verifies its openings, and runs the contract on the real
calldata with its frame declaring exactly the openings' claims (and rejects flipped bytes). `pipeline` runs the
recursion from a Keccak VM trace (`crates/leanvm/univariate/src/prover/dump_keccak`): the per-circuit setup once, then
warm passes of π1-rec4's proof and openings (π2's witness compiled on π1's stream while π1's openings run,
`prover::prove::prove_streaming`), π2's proof and openings, each phase's median; every pass's proofs equal the first's,
and at the reference trace π1's stream equals the committed vector's and the four fingerprints (π1's stream and
openings, π2's stream and openings) are pinned. Build with `RUSTFLAGS="-C target-cpu=native"` for timings.
