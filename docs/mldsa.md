<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# ML-DSA-87 verification as a v5p circuit

A leanPCS proof frame that a signature passes FIPS 204's ML-DSA-87 verification: a circuit of membership's gate
over `K = GF(2^64)`, proven by **v5p**, membership's v5z protocol without zero knowledge: this repository's third
benchmark. Code: `crates/mldsa/circuit` (ML-DSA-87, the circuit, its witness;
[its README](../crates/mldsa/circuit/README.md)), `quotient::v5z` with `Variant::Plain` (`prover::prove_plain`,
`verifier::verify_with`, `reduce_with`), its contract `evm::v5z::contract_with(Variant::Plain, …)`; Lean:
`formal/Proofs/plain` (`Plain`), `formal/Proofs/mldsa` (`Mldsa`), `formal/Spec/{Plain,Mldsa}`.

## 1. Statement

- **Public**: the circuit is built for one public key, its expanded form `Â` (`8 × 7 × 256`) and
  `t̂ = NTT(t1·2^d)` (`8 × 256`) being constants of its wiring: one index commitment (one PIOP contract) a key, as
  membership's is one a circuit. It is built with any valid signature under the key (its rows do not depend on it).
  The frame's message is `msg = h40("mldsa87-msg", μ)`, five pinned `K`-words, so the frame has membership's shape
  (362 bytes) and its contract membership's code under v5p's transcript. `μ = H(tr ‖ M′, 64)` is computed by the
  consumer (FIPS 204's external μ).
- **Witness**: the signature `(c̃, z, h)`, which need not be hidden: hence v5p (§3).
- **Relation**: some signature passes Verify_internal on `μ` (FIPS 204, Algorithm 8): `‖z‖∞ < γ1 − β`, at most `ω`
  hints, and `c̃ = H(μ ‖ w1Encode(UseHint(h, NTT⁻¹(Â∘NTT(z) − NTT(c)∘t̂))), 64)` with `c = SampleInBall(c̃)`.
- **Reference**: `crates/mldsa/circuit/src/mldsa.rs`, written from FIPS 204, byte-identical to OpenSSL 3.6.2
  (`tests/openssl.rs`: the public key from the seed, the deterministic signature, both signatures accepted).

## 2. Circuit (`crates/mldsa/circuit/src/{gadgets,circuit}.rs`)

Membership's rows `V = Y + C + X·C` and its wiring, with one addition to `quotient::circuit::Builder`: an assertion
`assert_eq(a, b)` puts two sources on one cycle (a union-find over the sources at `finish`). The builder `Gb` records
each row's value as it goes; its Keccak-f and SHAKE256 are membership's (`quotient::circuit::Gates`, the rows they
emit the same). A bit is an input row (`v² = v`), a free cell a row `(0, self, 0)` (`Gb::free`).

- **Exponent integers.** An integer `v` is the cell `g^v`, `g = x`, of order `N = 2^64 − 1`: addition is a product,
  a constant multiple `ζ·v` the product of the squares of `g^v` at the bits of `ζ`, `v` from bits
  `Π (1 + b_i (g^{w_i} + 1))` (two rows a bit). Every value carries bounds `[lo, hi]` that hold for every satisfying
  assignment; every assertion `g^u = g^v` has `|u|, |v| < 2^62`, so it is `u = v` over the integers.
- **The NTTs, lazily reduced.** Each product `ζ·b` is reduced to `t ∈ [0, 2^23)` with its quotient's bits;
  `a ← a + t`, `b ← a + 2q − t` (a free cell) are left to grow (below `2^28` after 8 layers). Three groups:
  `NTT(z_j)` (7), `NTT(c)`, `NTT(w_i)` (8).
- **The pointwise check**, a slot at a time: `Σ_j Â_ij ẑ_j + (q − t̂_i) ĉ + qM = x_i + qk`, `k`'s bits free.
- **`w`** is the witness's decomposition `(r1, e = r0 + γ2)`: `r1 < 16`, `e ≤ 2γ2`, `e = 0 ⇒ r1 = 0` make it unique
  (the integers `r1·2γ2 + r0` run over `q` consecutive values), and UseHint is a 4-bit increment or decrement.
- **Keccak**: `c̃ = H(μ ‖ w1Encode)` (9 Keccak-f), `SHAKE256(c̃)`'s first block for SampleInBall, `h40` of `μ`.
  `c̃` is not an input: it is `H`'s output.
- **SampleInBall** on the block's 128 bytes: a 9-bit counter `i`, a one-hot count of the accepted bytes, the `t`-th
  accepted byte selected by the count and packed into a `K` word, 60 steps of a 256-wide one-hot swap. A signature
  whose SampleInBall reads past the block (about `2^-50`) is not provable; the signer re-signs.

Rows (`cargo test --release -p mldsa_circuit --test circuit -- --nocapture`): **5,201,163 of `2^23`** — the NTTs
2.92M (z 1.28M, c 0.18M, w 1.46M), Keccak 1.27M (11 Keccak-f), the pointwise check 0.41M, `w`'s decomposition and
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

| | ML-DSA-87 (v5p, `2^23` rows) |
|---|---|
| Proof frame | 362 B: claim 74, statement 40, transcript 248 |
| PIOP execution (pure context) | 13,475 |
| Gas, standard / floor, **paid** | 26,723 / **28,168** (floor) |
| PCS claims | 3 (on `W` `2^25`, the key's index `2^25`, `T` `2^28`) |
| Contract code | 6,278 B |
| Prover, Apple M4 Max, 8 threads (the median of 3, 2026-12-27) | **2.12 s** (the reduction 1.45, the openings 0.62), 7.45 GiB; with the aggregation of its openings (`mobile/aggregate`, 0.43 s) 2.5 s |
| Prover, AMD EPYC 9355P, 8 cores (`taskset -c 0-7`, the median of 5, 2026-12-26) | 1.39 s, 5.3 GiB |
| Prover, AMD Ryzen 7 PRO 8700GE, 8 cores (2026-12-26) | 2.85 s (the reduction 2.05, the openings 0.64), 5.3 GiB |
| Setup a key | the circuit 0.26 s, the index 0.65 s (the EPYC) |
| Soundness (the Lean, v5p) | **157.29 bits** (`Plain.Soundness`, on v5g's chain; the four extractions' `4·2^-160` the limit), in the model, whose setup commits the index honestly: the deployed index commitment is that one (evaluated, `deployedIndexCheck`); the contract is tested, not proved, to be its verifier (§5) |

`cargo bench -p mldsa_circuit --bench mldsa` (the prover),
`cargo test --release -p mldsa_circuit --test gas -- --ignored --nocapture` (the gas, on the test EVM),
`cargo run --release -p mldsa_circuit --example mldsa_statement -- mldsa.pcs` (the statement file for
`mobile/aggregate`).

## 5. What the Lean proves

- **v5p** (`Plain.Soundness.knowledgeSoundness_of_checks`): for any circuit whose padded wiring passes `permCheck`
  and `poleCheck` (both proved sound; both true on the ML-DSA-87 wiring, `plain-pole-check`, 8.5 s), an accepted frame
  yields, except with probability `ksBound` (157.29 bits at `2^23` rows), cells satisfying every gate, copy and pin.
- **The circuit** (`Mldsa.*`): the Lean builder `Spec.Mldsa.Circuit` is the Rust's (`mldsa-circuit-check`: rows,
  inputs, wiring and padded wiring by digest; 22 s, 1.8 GB); satisfying cells give a valuation of its sources
  (`Mldsa.Wire`, the evaluated `deployedWireCheck`); and each part means what FIPS 204 says: the exponent gadgets and
  their bounds (`Mldsa.Exp`), the lazy NTT is Algorithm 41 mod `q` and the pointwise check gives `w = w'_approx`
  (`Mldsa.Ntt`), the decomposition and UseHint, `z`'s range, the hints' weight (`Mldsa.Bits`), SampleInBall
  (`Mldsa.Ball`), SHAKE256 (`Mldsa.Shake`), against FIPS 204 in Lean (`Spec.Mldsa.Fips204`, `mldsa-fips204-diff`: 361
  cases against the Rust and OpenSSL).
- **The end theorems** (`Mldsa.Soundness`, stated in `Security.Mldsa`): `relation_of_sat` — cells satisfying the circuit
  for OpenSSL's key (`deployed ()`) spell a `64`-byte `μ` and a signature, read off their wires (`muOf`, `sigOf`: `c̃`
  from the hash's output wires, `z` from its exponent integers, `h` from the hint bits), that FIPS 204's `verifyMu`
  accepts on `μ`, the public words being `h40("mldsa87-msg", μ)`'s — and `knowledgeSoundness_pk`: for OpenSSL's public
  key (`expandKey (pkDecode pk)`), an accepted frame's extracted cells, except with probability `ksBound Q` (157.29
  bits), spell a `64`-byte `μ` whose `h40("mldsa87-msg", μ)`'s five words are the statement's words (the frame's
  message's) and a signature valid on it — and, on bytes, `knowledgeSoundness_bytes`: except with the same probability,
  the extracted signature encoded by FIPS 204's sigEncode (`Spec.Mldsa.Fips204.sigEncode`) is `4,627` bytes that
  ML-DSA.Verify_internal on bytes accepts for OpenSSL's public key `pk` on every `M′` with `H(H(pk, 64) ‖ M′, 64) = μ`
  (ML-DSA.Verify's `M′ = 0 ‖ |ctx| ‖ ctx ‖ M` among them; `Mldsa.Fips.verifyInternal_sigEncode`, sigDecode inverting
  sigEncode on canonical signatures). Their hypotheses are evaluated checks, all true (`mldsa-soundness-check`):
  `formal/README.md`, "ML-DSA-87 and v5p".
- **The model is the deployment** (`Mldsa.Soundness.modelIsDeployed`, `Security.Mldsa.ModelIsDeployed`): the deployed
  index commitment (`Spec.Mldsa.Circuit.Data.indexCommitment`, written by `lean_circuit_dump.rs` from `circuit::setup`)
  is leanPCS's commitment with Keccak-f[1600] of the circuit's index words, as the game's setup commits them
  (`Plain.Model.IndexIsDeployed`, decided by `deployedIndexCheck`, evaluated by `mldsa-soundness-check`: 49.3 s), and
  the PIOP contract's function `Spec.Mldsa.verifyFrame` is the model's verifier at Keccak-f[1600] and that commitment.
  The end theorems' hypotheses and this one: `mldsa-soundness-check`, 58.5 s, 5.1 GB.
- **Not covered**: that the `μ` is the consumer's: the frame carries only `h40("mldsa87-msg", μ)`, so this rests on
  SHAKE256-320's collision resistance at the fixed Keccak-f[1600], which no theorem bounds; the plain contract against
  its function `Spec.Mldsa.verifyFrame` (membership's contract is proved equal to its verifier; v5p's,
  `contract_with(Variant::Plain, …)`, is tested against `verify_with` on every input bit, not proved); keys other than
  the deployed one (the builder's `ok` is evaluated there); quantum security.

## 6. Security and use

- On Ethereum the bound is leanVM's aggregation's (128 bits) and the EIP draft's 32-byte dependency digest's, as for
  every benchmark here; the proof itself is at 157.29 bits, `h40` at 160.
- The consumer (a smart account holding the key's PIOP contract, whose index commitment is the honest one for its key:
  `Security.Mldsa.IndexIsDeployed`, evaluated by `mldsa-soundness-check` for OpenSSL's key, to be evaluated again for
  another) recomputes `μ = H(tr ‖ M′)` and tests the frame's claim with `HASCLAIM(LEANPCS_VERIFIER, …)`; the frame binds
  nothing but `h40("mldsa87-msg", μ)`, so `μ` itself only up to SHAKE256-320's collisions (§5, "Not covered").
- Remainders in the NTTs are not canonical (`t` and `t + q` may both satisfy the rows): sound, every later step being a
  congruence mod `q`.
