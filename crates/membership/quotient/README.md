<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# quotient

Zero-knowledge Keccak-256 Merkle membership, the protocol **v5d** (v5c's protocol in a leanPCS proof frame; module
`quotient::v5z`, transcript `membership-v5d`): the circuit (one χ gate on bits, relabelled on the half domain), the
prover, the Rust verifier (`v5z::verifier::reduce`) and the openings (`opening`: two commitments, `W` masked and `T`
in its kernel layout, both pruned to the lanes the constructions use, and three one-point PCS claims, opened by
leanPCS). Design: [`docs/membership/V5Z.md`](../../../docs/membership/V5Z.md) (§0 v5c),
[`docs/membership/V5Z160.md`](../../../docs/membership/V5Z160.md) (on leanPCS, v5d).

```sh
cargo test --release -p quotient                                     # v5z, its layouts, openings, hiding tests
cargo test --release -p quotient --lib v5z -- --ignored             # the real 2^22-row circuit
cargo bench -p quotient --bench membership                           # prover / verifier timings and sizes
cargo run --release -p quotient --example v5z_bench                  # the same, REPEAT=5 for medians
```
