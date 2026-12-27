<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->
# mldsa_circuit

ML-DSA-87 verification (FIPS 204) as a leanPCS proof frame: a circuit of membership's gate over `GF(2^64)`, built for
one public key, proven by **v5p** (`quotient::v5z::Variant::Plain`: membership's v5z protocol without zero knowledge,
the signature need not be hidden), checked on the EVM by `evm::v5z::contract_with(Variant::Plain, …)`. The frame is
membership's shape (362 bytes, three PCS claims). Design and figures: [`docs/mldsa.md`](../../../docs/mldsa.md).

- `src/mldsa.rs`: ML-DSA-87 from FIPS 204, the reference the witness comes from.
- `src/gadgets.rs`: the circuit builder `Gb` (rows with their values, on `quotient::circuit::Gates`), exponent
  integers and the gadgets on them.
- `src/circuit.rs`: the circuit for one key (`build`, `setup`), its statement and witness (`statement`,
  `witness_cells`).
- `src/vectors.rs`: OpenSSL 3.6.2's key and signatures (`tests/vectors/`).

```sh
cargo test --release -p mldsa_circuit                                # the circuit, a plain proof, OpenSSL, Lean data
cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture        # the frame's gas on the test EVM
cargo bench -p mldsa_circuit --bench mldsa                           # the prover (REPEAT passes, default 3)
cargo run --release -p mldsa_circuit --example mldsa_statement -- mldsa.pcs     # the claims, for mobile/aggregate
```

The tests `lean_circuit_dump`, `lean_fips204_vectors` and `lean_plain_sigma` write or check the inputs of `formal/`'s
ML-DSA runners ([`formal/README.md`](../../../formal/README.md)).
