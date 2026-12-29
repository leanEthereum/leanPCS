<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# leanvm_compat

The benchmarks' leanPCS statements checked by leanVM itself: its Rust binding `lean-pq` at leanVM `80f9566a` (a git
dependency, not the copy vendored in `crates/upstream`). For each statement file (`mobile/aggregate`'s `.pcs`: the
statement, then each claim with its opening), leanVM decodes every claim, verifies every opening and recomputes the
statement; then leanVM's aggregation proves the statement in one node, and the aggregate, read back from its bytes,
verifies as a proof of exactly that statement.

A workspace of its own, which the repository's excludes: `lean-pq`'s build fetches leanVM's compiled aggregation guest
and installs jemalloc as the global allocator, which the repository's provers (`prover_alloc`) must not link.

```sh
cargo run --release -p evm --example membership_statement -- membership.pcs
cargo run --release -p mldsa_circuit --example mldsa_statement -- mldsa.pcs
cargo run --release --manifest-path crates/leanvm_compat/Cargo.toml -- --threads 32 membership.pcs mldsa.pcs
```

The recursion's files (6 openings: π1's three, then π2's) come from `leanvm_rec`'s example `recursion_statement` on an
8-signature trace (`bench.sh` writes it; `PI2_ROWS=32` for Fast-Prover/High-Gas).

On the EPYC (2026-12-30, 32 threads), each statement aggregated by leanVM and its aggregate verified: membership's 3
openings in 0.26 s and ML-DSA-87's in 0.18 s (247 KB proofs, 2.4 GB peak), the recursion's 6 in 0.47 s
(Slow-Prover/Low-Gas) and 0.32 s (Fast-Prover/High-Gas), 255 KB proofs. The byte-level checks (the same claims, openings and statements as leanVM's `lean_pcs`) are
`pcs_claim`'s test `leanvm_compat`.
