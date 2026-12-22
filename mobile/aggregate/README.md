# The benchmarks' openings, aggregated by leanVM

What the block's recursive proof does for the benchmarks' proof frames: one leanVM proof that every opening of their
leanPCS statements is valid. The transaction carries a frame; its PIOP contract returns a statement, the
`pcs_statement` of its claims; leanVM's guest verifies each claim's opening and attests the statement.

- **Export** (this workspace): a benchmark's statement with the openings of its claims, as one file
  (`pcs_claim::lean_pcs::statement_file`): the 40-byte statement, then the number of claims, then each claim's bytes
  and its opening's, each after its length (`u32`, little-endian). The statement is what the contract returns,
  computed by running it on the proof's input in EIP-8141's pure context.
  - membership (3 claims): `crates/membership/evm/examples/membership_statement.rs`;
  - leanVM 2.a and 2.b (6 claims: π1's three, then π2's three): `crates/leanvm/rec/examples/recursion_statement.rs`,
    on an 8-signature trace, `PI2_ROWS=32` for 2.b.
- **Aggregate** (this directory, its own workspace): leanVM's public API (`lean_vm`, branch `lean-pcs-zk-for-free`,
  pinned in `Cargo.toml`) by git. It checks each opening with leanVM's `lean_pcs::verify` and each file's statement
  with leanVM's `lean_pcs::statement` (byte-equal: the contracts' statement is the one leanVM attests), proves every
  file's statement in one node of `lean_vm::aggregate` (no signatures, no children), verifies the proof, and prints
  its size, the time (the setup apart, the median of the warm proofs after a cold one) and the peak resident memory.
  A node takes at most 16 openings (`RAW_PCS_WEIGHT`).

```sh
RUSTFLAGS="-C target-cpu=native" cargo run --release -p evm --example membership_statement -- membership.pcs
LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- a.pcs
PI2_ROWS=32 LEANVM_TRACE=<trace> RUSTFLAGS="-C target-cpu=native" cargo run --release -p leanvm_rec --example recursion_statement -- b.pcs
cd mobile/aggregate && RUSTFLAGS="-C target-cpu=native" cargo build --release --locked
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 5 membership.pcs b.pcs   # one node, two statements
```

Options: `--threads N` (0, the default: leanVM's count), `--repeat N` (warm proofs, 5), `--low-memory` (leanVM's
`set_low_memory`), `--log-inv-rate R` (1, the default, to 4: a smaller proof, slower).
