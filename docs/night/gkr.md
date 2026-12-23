<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `gkr`: a multilinear (sumcheck, GKR) proof system for π2? A negative result

Base: `zk-with-basic-WHIR` `e4725d84`. Question: can π2 (π1-rec4's verifier as a circuit, about 97% Keccak-f) be
proved by sumcheck-based arguments (a GKR for its Keccak-f, a HyperPlonk/Flock-like zerocheck over its rows, or a
hybrid with π2's univariate PIOP), for a faster prover at a paid gas of 50–60K (70K at most), at 8 signatures?

**No.** Sumcheck-based arguments make the prover much faster (π2's 117 Keccak-f by leanVM's GKR in about 25 ms on
the Core Ultra 7 265, against π2's 1.76 s in D8t and 0.95 s in S32), but their transcripts are kilobytes, and the
transcript is what the gas pays: at EIP-7976's floor every 24-byte element costs 1,536 gas. The cheapest measured
design pays about 259K gas. No sumcheck design fits 70K, even with every term not forced by the Keccak-f taken as
free: 94K at the least for a replacement of π2, 118K for a hybrid (§3). A third recursion layer does not help either:
it would have to hash the long transcript (§4). Nothing here changes a deployed proof. The branch adds the
measurements behind these figures, a sumcheck verifier checked against its contract, and this note.

## 0. The budget

Paid gas is `max(standard, floor)`, floor `64 · frame + 5,000`. So 60K means a frame of at most 859 B and 70K at most
1,015 B. The frame is the claim (66 B), the statement (40 B) and the transcript: π1's three claim hashes (120 B) and
π2's stream. That leaves π2 at most **633 B (60K) or 789 B (70K)**, about 26 or 32 field elements of 24 bytes. Today
D8t's stream is 344 B (41,480 gas) and S32's is 920 B (78,344 gas).

Two things are measured, with this repository's code generator (`evm_link`, through `leanvm_statement::evm`) on revm
with `FIELD_MUL` at 10 gas (`crates/leanvm/statement/tests/sumcheck_gas.rs`):

| sumcheck round (coefficients, `eq` factor) | calldata | at the floor | execution |
|---|---:|---:|---:|
| 3, with `eq` (a quadratic gate in a zerocheck) | 48 B | 3,072 | 214 |
| 3, without | 48 B | 3,072 | 183 |
| 4, with `eq` (a cubic gate) | 72 B | 4,608 | 272 |
| 4, without | 72 B | 4,608 | 241 |
| 5, with `eq` | 96 B | 6,144 | 321 |

A round's execution (one `KECCAK256` for the challenge, the polynomial's evaluation) costs 5–7% of its calldata,
so the floor binds and **a sumcheck round costs `1,536 · d` gas, `d` the number of coefficients sent**. The compiled
verifier returns the Rust verifier's point and final claim on honest proofs, and rejects every byte flipped (bits 0
and 7) and a truncated stream, as the Rust verifier does (`contract_is_the_rust_verifier`, at 3, 4 and 5
coefficients, with and without `eq`).

## 1. The prover's prize (measured)

leanVM's Keccak-f GKR (`crates/upstream/prover/keccak_gkr`, Hashcaster 2's: RMFE packing of 16 bits, one sumcheck
layer per round, a state committed every `depth` rounds), timed by its new ignored test `batch_timing`, on the
Intel Core Ultra 7 265, 8 threads (`taskset -c 0-7`), median of 7. π2's 116 or 117 permutations
(`s32gas.md` counts 117: 99 for π1's transcript, 18 for its claims' hashes) pad to the batch's floor of 512. The opening is leanVM's WHIR, not leanPCS's (same order of cost):

| instances (batch), depth | committed words | witness | commit | reduction | opening | **total** | reduction's transcript |
|---|---:|---:|---:|---:|---:|---:|---:|
| 116 (512), 1 | 311,296 | 1.4 ms | 2.7 ms | 12.7 ms | 6.8 ms | **23.6 ms** | 208 elements, **4,992 B** |
| 116 (512), 2 | 155,648 | 0.5 | 1.6 | 10.0 | 11.8 | 23.8 | 305, 7,320 B |
| 116 (512), 3 | 102,400 | 1.0 | 0.9 | 7.1 | 8.3 | 17.4 | 398, 9,552 B |
| 116 (512), 6 | 51,200 | 0.3 | 1.6 | 9.9 | 10.5 | 22.4 | 681, 16,344 B |
| 2048, 24 | 51,200 | 0.5 | 1.1 | 24.8 | 7.3 | 33.8 | 2,427, 58,248 B |
| 4096, 24 | 102,400 | 0.6 | 0.6 | 21.7 | 9.5 | 32.4 | 2,477, 59,448 B |

At 512 instances, depths 12 and 24 commit a block below WHIR's smallest configuration, so they are not run. The AMD
Ryzen 7 PRO 8700GE is 2–4 times slower: 4,096 at depth 24 in 123 ms.

For comparison, π2's proof and openings take 1.76 s in D8t and 0.95 s in S32 (`s32gas.md`). Proving the 117 Keccak-f
by GKR costs about 1.5% of that. The rest of π2's circuit (π1-rec4's verifier arithmetic, the copies, the ports; about
0.5M positions) would be a univariate π2 at `2^20`, about an eighth of S32's `2^23` (about 0.12 s, an estimate). **A
π2 built this way would take about 0.15–0.2 s, against 0.95 s.** That is the prize, and §2 shows the gas it costs.

## 2. The designs, quantified (8 signatures)

| design | π2's part of the frame | frame | **paid gas** | π2's prover (Core Ultra 7 265) | soundness (`Q/ε`) |
|---|---:|---:|---:|---:|---:|
| 2.a D8t (deployed) | 344 B | 570 B | **41,480** | 1.76 s (measured) | 148.20 |
| 2.b S32 | 920 B | 1,146 B | **78,344** | 0.95 s (measured) | 148.62 |
| (a) univariate glue + GKR for the Keccak-f, depth 1 | 344 + 88 + 4,992 | 5,650 B | **366,600** (floor; execution est. ~2M as written, §2.1) | ~0.2 s (GKR 24 ms measured, glue est.) | ≈ 175 |
| (a) the same, depth 24 (nothing committed between) | 344 + 88 + 58,248 | 58.9 KB | 3.8M | ~0.2 s | ≈ 175 |
| (b) zerocheck PIOP over π2's D8t rows, logup copies | ~2,620 (est.) | ~2,850 B | **~187,000** | ~0.5 s (est.: `W` and one helper at `2^24`, no `Q`) | ≈ 158 |
| (c) univariate glue + Flock for the Keccak-f block | 344 + 88 + 3,312 | 3,970 B | **259,080** (execution 73K + glue's, below the floor) | ~0.25 s (est.) | ≥ 170 |
| floor: any hybrid whose Keccak-f a sumcheck proves | ≥ 344 + 88 + 1,104 | ≥ 1,762 B | **≥ 117,768** | | |
| floor: any replacement of π2 by sumchecks | ≥ 64 + 1,104 | ≥ 1,394 B | **≥ 94,216** | | |

"88" is the extra commitment the sub-proof needs (a root of 40 B and its out-of-domain answer of 24 B, in the frame as
the PCS claim encoding requires) and the claim's value (24 B). Every design needs one more PCS claim (the Keccak
states'). The rows (a) and (c) are measured where marked, and (b) and the glue's prover are estimates.

### 2.1 (a) GKR for the Keccak-f

The reduction's transcript is `3 + depth · (47 + 2 y + 33 + 3) + 2 (n + s) + 64` elements (`keccak_gkr`'s
`keccak_checks`). Per layer: the RMFE product polynomial (47 coefficients), the pack and segment rounds (`y`, 2
each), the 11 bit-position rounds (3 each) and 3 values. Then the opening's `n + s` rounds and its 64 bit slices. The
measured minimum is 208 elements (depth 1: all 24 states committed, one layer). That is 4,992 B and 319,488 gas of
calldata alone, about 5.3 times the whole 60K budget. Execution adds to it: the verifier as written weighs 1,600 bit
positions per layer and per committed state (`slot_row`: about 77K products at depth 1, 24 segments × 25 lanes × 64
bits, twice). At about 22 gas a product as compiled (π1's Flock fragment: 2,219 `FIELD_MUL` and 42 hashes in 73,172
gas), that is about 1.7–2M gas. leanVM's recursion guest evaluates those weights from the two points by a carry chain,
which would cut it, but the calldata already rules (a) out.

### 2.2 (c) Flock for the Keccak-f block (measured)

Flock's verifier for the Keccak-f block (π1's own, `leanvm_statement::flock_min`, with the structured terminal and
the ring switch), at π2's 117 Keccak-f (`log_n = 24`, 128 permutations, its smallest block), recorded, compiled and run
(`flock_keccak_at_8_signatures`):

| skip | stream | at the floor | execution | `KECCAK256` | `FIELD_MUL` |
|---:|---:|---:|---:|---:|---:|
| 3 | 3,312 B (138 elements) | 211,968 | 73,172 | 42 | 2,219 |
| 6 | 4,512 B (188) | 288,768 | 128,501 | 39 | 4,426 |
| 3, at 256 Keccak-f | 3,360 B (140) | 215,040 | 73,412 | 43 | 2,223 |

It is shorter than the GKR (no product polynomial per round, packing by 64), but its 64 slices alone are 1,536 B, and
its zerocheck and lincheck rounds cost the rest.

### 2.3 (b) a zerocheck PIOP over π2's rows (estimate)

`W` is committed (64 B). Then one batched sumcheck runs over the `2^24` positions: the gates (χ of degree 2 and the
formulas, degree 3 with the selectors) by `eq`, plus a logup-style copy check `Σ_i W_i (1/(γ + σ_i) + 1/(γ + i))`,
whose helper column `U` (64 B) is committed after `γ` and constrained by a degree-3 identity. That is 24 rounds of 3–4
elements, 72–96 elements. Then the row's cell values at the point (8 in D8t, 32 in S32), the setup's values (σ,
selectors) and `U`'s, and a 3–5-round sumcheck that batches the cells into one claim. That is about 2.6 KB in D8t and
3.2 KB in S32. The prover commits `2 · 2^24` words instead of π2's `W` plus `Q` (`11 · 2^24`) and skips the coset
pass, so perhaps 0.5 s. It is still at least 2.6 times over 70K.

### 2.4 The floor

The Keccak-f of π2 are 117 · 24 · 1,600 ≈ `2^22.1` quadratic bit constraints (χ). A sumcheck that proves them, with
`p` bits packed in a field element (a ring switch or an RMFE), runs over at least `23 − p` variables. Each round sends
at least 2 elements (the gate is quadratic, so the round polynomial has degree 2 once `eq` is factored out and one
coefficient follows from the claim), and the packing leaves `2^p` values to open. That is at least
`2 (23 − p) · 24 + 2^p · 24 ≥ 1,104` B, at `p = 1` or `2`, before any glue, copy check or commitment. This holds for
sumcheck-based protocols as they are built (rounds of one variable or more, a univariate skip only adding
coefficients). It is not an information-theoretic bound. Even at this floor the frame does not fit (the two "floor"
rows above). Sending fewer bytes per element is not an option either: leanPCS's field and the claims are 192-bit,
fixed.

### 2.5 Soundness

Soundness is not what binds. Over `GF(2^192)` a sumcheck round of degree `d` errs with `d/2^192`. The GKR's worst step
is its product polynomial's (46/2^192: `doc/leanvm` Annex C), so about 186 bits per query. A PCS list of about 2^10
(leanPCS's `listHi` at these sizes) takes about 10 bits off, leaving about 175 as `Q/ε`. Flock is about the same. For
(b) the copy check's `γ` is the limit: `(2N + 1)/2^192` over `W`'s list, about 158 bits. Every design is over 128 bits.
None was implemented as a protocol, because §2 rules them out before soundness matters.

## 3. Why no hybrid fits

The hybrid (c), univariate π2 for the glue plus a sumcheck sub-proof for the Keccak-f block, keeps π2's 344 B (its
PIOP is constant-size) and adds the sub-proof's transcript and one commitment. Its floor (§2.4) is 1,762 B, or 117,768
gas. π2's quotient PIOP is so cheap on chain because a univariate identity at one point needs only the values at
`t` and the PCS claims, whatever the circuit's size. A multilinear argument pays a logarithmic number of rounds, at
1,536 gas or more each. At π2's size that is 23–24 rounds, which spends the whole budget before the first value.

## 4. A third layer (π2 by GKR, then a univariate π3)?

To keep the GKR's prover off chain, π2' (sumcheck-based, internal) could prove π1's verifier, and π3 (today's
univariate π2 design) could prove π2''s verifier on chain. But π3's circuit must replay π2''s Keccak-256 Fiat–Shamir,
which is again Keccak-f heavy: about one permutation a challenge plus one per 136 bytes. The depth-1 GKR alone is 208
elements and about 48 challenges, about 85 Keccak-f. With the glue's sumchecks, π2''s transcript is in the range of
π1's own (8,720 B, 99 Keccak-f), so π3 would be about as large as π2 is today. Recursion only shrinks the work when the
inner proof's transcript is much shorter than the outer one's. A sumcheck transcript is not: it is of π1's order, since
π1 is itself sumcheck-based (Flock). The three-layer route that does shrink puts a short-transcript proof in the middle,
for instance S32's univariate π2 (a 920 B stream, about 15 Keccak-f to replay). That is not a multilinear design and is
outside this note.

## 5. What would change the answer

Only things the brief fixes: cheaper calldata than the EIP-7976 floor (64 gas a byte), or a leanPCS claim that is a
weighted sum (WHIR proves `Σ_b w(b) f(b)` natively for a succinct `w`, which would absorb a degree-1 sumcheck into the
PCS). A degree-2 gate would still need its rounds. Within the fixed EIP and leanPCS, π2 stays univariate. The GKR's
prover speed is out of reach on chain, and the prover lever left is the circuit's size: S32, `2^23`, other agents'
directions.

## 6. On the branch

- `crates/leanvm/statement/tests/sumcheck_gas.rs`: the sumcheck verifier recorded, compiled and run. Its contract
  equals the Rust verifier, honest and with every byte flipped. Each round's calldata and execution are pinned by the
  model (24 B per coefficient sent, execution under the floor's 48 gas a byte). The ignored test is Flock's verifier
  for the Keccak-f block at 128 and 256 permutations.
- `crates/upstream/prover/keccak_gkr/src/tests.rs`: the ignored `batch_timing` (`GKR_INSTANCES`, `GKR_DEPTHS`,
  `GKR_REPEAT`), listed in `crates/upstream/README.md`.

```sh
cargo test --release -p leanvm_statement --test sumcheck_gas -- --include-ignored --nocapture
GKR_INSTANCES=116 GKR_DEPTHS=6,4,3,2,1 GKR_REPEAT=7 cargo test --release -p keccak_gkr --lib -- --ignored --nocapture batch_timing
```
