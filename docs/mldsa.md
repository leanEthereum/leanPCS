<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# ML-DSA-87 verification as a v5p circuit

A leanPCS proof frame that a signature passes FIPS 204's ML-DSA-87 verification: a circuit of membership's gate
over `K = GF(2^64)`, proven by **v5p**, membership's v5z protocol without zero knowledge: this repository's third
benchmark. Code: `crates/mldsa/circuit` (ML-DSA-87, the circuit, its witness;
[its README](../crates/mldsa/circuit/README.md)), `quotient::v5z` with `Variant::Plain` (`prover::prove_plain`,
`verifier::verify_with`, `reduce_with`), its contract `evm::v5z::contract_with(Variant::Plain, …)`; Lean:
`formal/Proofs/plain` (`Plain`), `formal/Proofs/mldsa` (`Mldsa`), `formal/LeanPCS/Spec/{Plain,Mldsa}`.

## 1. Statement

- **Public**: the circuit is built for one public key, its expanded form `Â` (`8 × 7 × 256`) and
  `t̂ = NTT(t1·2^d)` (`8 × 256`) being constants of its wiring: one index commitment (one PIOP contract) a key, as
  membership's is one a circuit. It is built with any valid signature under the key (its rows do not depend on it).
  The frame's message is `msg = h40("mldsa87-msg", μ)`, five pinned `K`-words, so the frame has membership's shape
  (314 bytes) and its contract membership's code under v5p's transcript. `μ = H(tr ‖ M′, 64)` is computed by the
  consumer (FIPS 204's external μ).
- **Witness**: the signature `(c̃, z, h)`, which need not be hidden: hence v5p (§3).
- **Relation**: some signature passes Verify_internal on `μ` (FIPS 204, Algorithm 8): `‖z‖∞ < γ1 − β`, at most `ω`
  hints, and `c̃ = H(μ ‖ w1Encode(UseHint(h, NTT⁻¹(Â∘NTT(z) − NTT(c)∘t̂))), 64)` with `c = SampleInBall(c̃)`.
- **Reference**: `crates/mldsa/circuit/src/mldsa.rs`, written from FIPS 204, tested against OpenSSL 3.6.2 on one key
  (`tests/openssl.rs`: the same public key from the seed, the same deterministic signature, both signatures
  accepted).

## 2. Circuit (`crates/mldsa/circuit/src/{gadgets,circuit}.rs`)

Membership's rows `V = Y + C + X·C` and its wiring, with three additions to `quotient::circuit::Builder`: an assertion
`assert_eq(a, b)` puts two sources on one cycle (a union-find over the sources at `finish`), a free cell
(`Builder::cell`), and a wire (`Builder::wire`), a value that no row outputs. The builder `Gb` records
each row's value as it goes; its Keccak-f and SHAKE256 are membership's (`quotient::circuit::Gates`, the rows they
emit the same). A bit is an input row (`v² = v`), a free cell a row `(0, self, 0)` (`Gb::free`).

- **Exponent integers.** An integer `v` is the cell `g^v`, `g = x`, of order `N = 2^64 − 1`: addition is a product,
  a constant multiple `ζ·v` the product of the squares of `g^v` at the bits of `ζ`, `v` from bits
  `Π (1 + b_i (g^{w_i} + 1))` (two rows a bit). Every value carries bounds `[lo, hi]` that hold for every satisfying
  assignment; every assertion `g^u = g^v` has `|u|, |v| < 2^62`, so it is `u = v` over the integers.
- **The NTTs, lazily reduced.** Each product `ζ·b` is reduced to `t ≡ ζ·b (mod q)`, `t ∈ [0, 2^23)`, by a fraction
  `ζ ≡ u/d (mod q)` with `|u|, d < 2^12`: `u·b + qM = d·t + qk`, `M` a constant (`|u|·b + d·t = qk` if `u < 0`),
  `t` and `k` from wires, two rows a bit (`Gb::scale_reduce`); `a ← a + t`, `b ← a + 2q − t` (a free cell) are left
  to grow (below `2^28` after 8 layers). Three groups: `NTT(z_j)` (7), `NTT(c)`, `NTT(w_i)` (8).
- **The pointwise check**, a slot at a time: `Σ_j Â_ij ẑ_j + (q − t̂_i) ĉ + qM = ŵ_i + qk` (`ŵ_i = NTT(w_i)`), `k`'s
  bits free.
- **`w`** is the witness's decomposition `(r1, e = r0 + γ2)`: `r1 < 16`, `e ≤ 2γ2`, `e = 0 ⇒ r1 = 0` make it unique
  (the integers `r1·2γ2 + r0` run over `q` consecutive values), and UseHint is a 4-bit increment or decrement.
- **Keccak**: `c̃ = H(μ ‖ w1Encode)` (9 Keccak-f), `SHAKE256(c̃)`'s first block for SampleInBall, `h40` of `μ`.
  `c̃` is not an input: it is `H`'s output.
- **SampleInBall** on the block's 128 bytes: a 9-bit counter `i`, a one-hot count of the accepted bytes, the `t`-th
  accepted byte selected by the count and packed into a `K` word, 60 steps of a 256-wide one-hot swap. A signature
  whose SampleInBall reads past the block (about `2^-88`) is not provable; the signer re-signs.

Rows (`cargo test --release -p mldsa_circuit --test circuit -- --nocapture`): **4,041,744 of `2^22`** — the NTTs
1.76M (z 0.77M, c 0.11M, w 0.88M), Keccak 1.27M (11 Keccak-f), the pointwise check 0.42M, `w`'s decomposition and
UseHint 0.32M, `z`'s range 0.14M, SampleInBall 0.12M. The rows depend on the key only, never on the witness
(`tests/circuit.rs` satisfies the circuit with another signature's cells; the bench proves both).

## 3. v5p: v5z without zero knowledge

The same identity, stream and quotient as v5z (`docs/membership.md`); `W` the columns' coefficients alone (`2^m` words,
not the masked layout's `2^(m+2)`), `T` the kernel layout's `a = 0` half (`2^(m+3)`, not `2^(m+4)`), no masks, the
padding rows zero, transcript `quotient-v5p-plain` on membership v5g's chain (the label
`quotient-v5p-plain ‖ IV ‖ resolved claim`, the IV v5g's of the key's index commitment; `t` and `r` from one wide step).
The witness claim's point is v5z's without `embed_point`, the copy claim's without its `a = 0` coordinate: each claim
reads the same data as v5z's, and v5z's soundness never reads a mask. v5z keeps `MAX_LOG_ROWS = 22` (as deployed); v5p
allows `2^23` (`Variant::Plain.max_log_rows()`).

## 4. Figures

The frame, its gas, the contract's code and the soundness: AGENTS.md, "Numbers" (the ML-DSA-87
column). End to end on an Apple M4 Max, 8 threads (`bench.sh`, the medians of 3 interleaved runs, 2026-12-28, the
`2^23`-row circuit): **2.60 s**, the proof 2.13 s (peak 6.02 GiB) and the aggregation of its three openings
(`mobile/aggregate`) 0.46 s (2.61 GB). The setup a key at `2^23` rows: the circuit 0.10 s, the index 0.68 s. The three
claims are on `W` (`2^24` words), the key's index (`2^24`) and `T` (`2^27`).

`cargo bench -p mldsa_circuit --bench mldsa` (the prover),
`cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture` (the gas, on the test EVM),
`cargo run --release -p mldsa_circuit --example mldsa_statement -- mldsa.pcs` (the statement file for
`mobile/aggregate`).

## 5. What the Lean proves

Each statement, its bound and its hypotheses: [`formal/README.md`](../formal/README.md), "ML-DSA-87 and v5p".

- **v5p** (`Plain.Soundness.knowledgeSoundness_of_checks`): for any circuit whose padded wiring passes `permCheck`
  and `poleCheck`, an accepted frame yields, except with probability `ksBound` (157.32 bits at `2^22` rows), cells
  satisfying every gate, copy and pin.
- **The circuit** (`Mldsa.*`): the Lean builder `LeanPCS.Spec.Mldsa.Circuit` is the Rust's (`mldsa-circuit-check`: rows,
  inputs, wiring and padded wiring by digest), and each part means what FIPS 204 says: the exponent gadgets and their
  bounds (`Mldsa.Exp`), the lazy NTT is Algorithm 41 mod `q` and the pointwise check gives `w = w'_approx`
  (`Mldsa.Ntt`), the decomposition, UseHint, `z`'s range and the hints' weight (`Mldsa.Bits`), SampleInBall
  (`Mldsa.Ball`), SHAKE256 (`Mldsa.Shake`), against FIPS 204 in Lean (`LeanPCS.Spec.Mldsa.Fips204`;
  `mldsa-fips204-diff`, 388 cases: 361 against the Rust and OpenSSL, 27 sigEncode round trips).
- **The end theorems** (`Mldsa.Soundness`, stated in `LeanPCS.Security.Mldsa`): cells satisfying the circuit for
  OpenSSL's key spell a 64-byte `μ` and a signature that FIPS 204's `verifyMu` accepts on it, the public words
  `h40("mldsa87-msg", μ)`'s (`relation_of_sat`). So an accepted frame yields, except with probability `ksBound Q`, a
  signature whose sigEncode bytes (4,627) ML-DSA.Verify_internal accepts under OpenSSL's public key for every `M′` with
  `H(H(pk, 64) ‖ M′, 64) = μ`, ML-DSA.Verify's `M′ = 0 ‖ |ctx| ‖ ctx ‖ M` among them (`knowledgeSoundness_bytes`). The
  deployed index commitment (`LeanPCS.Spec.Mldsa.Circuit.Data.indexCommitment`, from `circuit::setup`) is the game's
  honest one (`indexIsDeployed`, `LeanPCS.Security.Mldsa.IndexIsDeployed`), and the contract's function
  `LeanPCS.Spec.Mldsa.verifyFrame` is by definition v5p's verifier on it. Every hypothesis is an evaluated check, all
  true (`mldsa-soundness-check`, about 60 s, 5 GB).
- **Not covered**: that `μ` is the consumer's (the frame carries only `h40("mldsa87-msg", μ)`: SHAKE256-320's
  collision resistance at the fixed Keccak-f[1600], which no theorem bounds); that the plain contract computes
  `verifyFrame` (tested against `verify_with`: a real proof's every input bit at `2^17` rows, random and degenerate
  inputs at every size to `2^23`, the honest frame at `2^22`; not proved as membership's is); keys other than
  OpenSSL's (the builder's assertions are evaluated at that one); quantum security.

## 6. Security and use

- On Ethereum the bound is leanVM's aggregation's (128 bits) and the EIP draft's 32-byte dependency digest's, as for
  every benchmark here; the proof itself is at 157.32 bits, `h40` at 160.
- The consumer, a smart account holding the key's PIOP contract, recomputes `μ = H(tr ‖ M′, 64)` and tests the frame's
  claim with `HASCLAIM(LEANPCS_VERIFIER, …)`. The frame binds only `h40("mldsa87-msg", μ)`, so `μ` only up to
  SHAKE256-320's collisions (§5). The contract's index commitment is evaluated to be the honest one for OpenSSL's key
  (`LeanPCS.Security.Mldsa.IndexIsDeployed`, `mldsa-soundness-check`); another key needs that check run again.
- Remainders in the NTTs are not canonical (`t` and `t + q` may both satisfy the rows): sound, every later step being a
  congruence mod `q`.
