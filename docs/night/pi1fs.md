<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `pi1fs`: fewer Keccak-f in π1's transcript, keeping Keccak-256 (π1-rec5)

Base: `zk-with-basic-WHIR` `e4725d84`. Goal: fewer Keccak-f permutations in π1's verifier, with its Fiat–Shamir still
the Keccak-256 chain, so that π2's circuit fits a smaller `N` at 8 signatures: D8t at `2^23` or S32 at `2^22`.
**π1-rec5 is an option, not the default** (`KECCAK_REC5`; `PI1_FS=rec5` in `tests/pipeline.rs`, `Options::pi1`);
π1-rec4 and everything deployed are byte-identical (the pins hold).

## 0. Result

π1-rec5 takes **14 Keccak-f out of π1's transcript at 8 signatures (99 → 85), 15 at 128 and 16 at 400**, with the
same stream bytes, challenges, claims and soundness. It does **not** reach either target: D8t at `2^23` needs π1's
transcript at 47 Keccak-f or fewer, S32 at `2^22` at 55 or fewer, and no reshaping of the Keccak-256 chain gets
below about 77 on π1's stream (§4). So at 8 signatures `N`, the gas and the provers' times are unchanged. What it
does buy is room in `2^24`: D8t hashes π1's three claims at 1,000 signatures (π1-rec4 drops `F`'s there).

| (measured; π2's positions on the real 8-signature proofs, the rest on sample streams) | π1-rec4 | **π1-rec5** |
|---|---:|---:|
| π1's transcript, Keccak-f: 8 / 128 / 400 signatures | 99 / 107 / 109 | **85 / 92 / 93** |
| π2's Keccak-f (transcript and π1's three claim hashes), 8 / 128 / 400 / 1,000 | 117 / 127 / 129 / 129 | **103 / 112 / 113 / 120** |
| π2 in D8t at 8 signatures: positions of `2^24` | 14,771,440 (88.0%) | **13,049,200 (77.8%)** |
| π2 in S32 at 8 signatures: positions of `2^23` | 6,359,168 (75.8%) | **5,640,320 (67.2%)** |
| D8t at 128 / 400 signatures | 95.5% / 97.1% | **84.5% / 85.4%** |
| D8t at 1,000 signatures | 97.1%, `F`'s claim dropped | **90.6%, π1's three claims hashed** |
| proof frame, gas at 8 signatures (D8t / S32) | 570 B 41,480 / 1,146 B 78,344 | the same |
| π2's PIOP execution at 8 signatures, D8t / S32 | 19,206 / 49,139 | 18,692 / 49,139 |
| π1-rec4's and π1-rec5's soundness on leanPCS (`Q/ε`, `Q = 2^64`): 8 / 128 / 400 | 137.63 / 139.61 / 140.77 | the same |
| pipeline at 8 signatures, Core Ultra 7 265, 8 threads, D8t: fastest pass (π1, π1's openings, π2, its openings) | 1.956 s (0.142, 0.071, 1.316, 0.417) | 2.122 s (0.153, 0.079, 1.336, 0.437) |
| the same, S32 | 1.161 s (0.142, 0.071, 0.717, 0.231) | 1.160 s (0.139, 0.071, 0.720, 0.229) |
| peak RSS of the warm passes, D8t / S32 | 3.59–3.60 / 1.88–1.90 GB | 3.58–3.59 / 1.85–1.86 GB |

The pipeline (`tests/pipeline.rs`, low memory, `taskset -c 0-7`, π1-rec4 and π1-rec5 alternated, 4 runs of 5 warm
passes each) ran on a host shared with other jobs (load 7 to 8 of 20 cores): the medians moved by up to 40% between
runs, so the table gives each phase's fastest of the 20 passes. π1 and π2 do the same work under both shapes (the
same `N`, the same stream); the differences are within that noise.

At 1,000 signatures π1-rec4's circuit, with `C1`'s and `C2`'s claims hashed, leaves `F`'s claim to the contract, which
encodes it in calldata (at 128 signatures that frame was 794 B and 55,816 gas, `dropped_claim_end_to_end`); π1-rec5
keeps the 570-byte frame and 41,480 gas there (positions measured, gas inferred: the frame is π2v10's).

## 1. Where π1-rec4's transcript spends its permutations

A challenge is one Keccak-256 of the 32-byte state and the stream bytes read since the last one: `⌈(32 + bytes + 1) /
136⌉` permutations. π1-rec4 at 8 signatures (`SHAPE8`, leanVM's trace of 8 signatures: `SHA3` height 11, Flock at
`log_n = 28`, the stacks at `2^23`, the batch over 23 variables), measured on the recorded graph
(`tests/counts.rs`):

| call | absorbs (B) | calls | Keccak-f |
|---|---:|---:|---:|
| the seed | name, IV, public input | 1 | 1 |
| after `C1`'s commitment: `α`'s `c`, `β`, `γ`, the zerocheck's `c` (wide) | 88 | 1 | 1 |
| Flock: the skip's eight values | 192 | 1 | 2 |
| Flock: the zerocheck's rounds | 48 | 25 | 25 |
| Flock: `v_a`, `v_b`, the lincheck's `α` | 48 | 1 | 1 |
| Flock: the lincheck's rounds | 48 | 11 | 11 |
| the slices and `C2`'s commitment: `t`, `f_0 … f_3` (wide) | 1,600 | 1 | **13** (one byte past 12 blocks) |
| the 118 values at `t`: `ρ`, `λ`, `f_4`, `f_5` (wide) | 2,832 | 1 | **22** (nine bytes past 21) |
| the batch: 11 pairs, one plain round | 192, 48 | 12 | 23 |
| | 8,720 B of stream (72 never hashed) | 54 | **99** |

Two kinds of cost: **calls** (each challenge that must follow a message is a call of at least one permutation: 38 of
Flock's, 12 of the batch's), whose blocks are mostly empty (a round's 48 bytes and the state fill 81 of 136), and
**bytes** (the slices and the values at `t`: 35 permutations, 4,368 bytes).

## 2. The design: the values at `t` carried in Flock's empty room

`C2` (the heap and the quotients) depends on `α`, `β`, `γ` only, not on Flock. So π1-rec5 moves `C2`'s commitment and
`t` before Flock, computes the values at `t` before Flock, and lets each of Flock's calls carry as many of them as fit
in the room its last block leaves:

1. the seed; the row counts and `C1`'s commitment, then `α`'s `c`, `β`, `γ`, the zerocheck's `c` (wide), as π1-rec4;
2. **`C2`'s commitment, then `t`** (one challenge);
3. **Flock**, its messages as π1-rec4's; before each of its challenges the call takes
   `fill_count(bytes) = ⌊(136 ⌈(33 + bytes)/136⌉ − 33 − bytes) / 24⌋` of the values still to carry
   (`transcript::fill_count`): one with the skip's values, two with each round's two scalars, two with the slices;
4. after the slices (and the two values they carry), **the ring map's `f_0 … f_4`** (wide);
5. **the values left** (41 of 118 at 8 signatures), then `ρ`, the batch's `λ` and `f_5` (wide);
6. the batch, as π1-rec4's.

| call (8 signatures) | absorbs (B) | values carried | Keccak-f |
|---|---:|---:|---:|
| seed, `C1` | 80, 88 | | 1, 1 |
| `C2`'s commitment: `t` | 64 | | 1 |
| the skip | 192 + 24 | 1 | 2 |
| 25 zerocheck rounds, `v_a v_b`, 11 lincheck rounds | 48 + 48 each | 2 each, 74 | 37 |
| the slices: `f_0 … f_4` | 1,536 + 48 | 2 | **12** |
| the 41 values left: `ρ`, `λ`, `f_5` | 984 | | **8** |
| the batch | 192, 48 | | 23 |
| | the same 8,720 B, in another order | 77 carried | **85** |

The stream holds π1-rec4's bytes, reordered; every one of them is hashed as before but the batch's three end values;
the challenges, relations and claims are π1-rec4's (their values differ).

**Code.** `leanvm_statement::transcript`: `FsShape::Rec5` (its code 5 in π1's IV, which binds the variant),
`fill_count`, the verifier's `Filler` (a channel around any channel: it reads the carried scalars when a challenge is
drawn, then [`Filler::values`] serves them, in order, to the reads of the values at `t`; the recorder records the
same graph through it), the prover's `KeccakWriter::carry` and `carry_rest`, `Channel::unabsorbed`.
`leanvm_univariate`: `KECCAK_REC5`; `verifier::reduce_combined` wraps its walk in a `Filler` and draws as above
(`slices_challenges`, `late_challenges` by shape, `values_at_t`); the prover commits `C2` before Flock and hands the
values to the writer before Flock's proof. Flock's verifier and prover are unchanged. `leanvm_rec`: `PI1_FS`,
`pipeline::Options::pi1`; π2's compiler needs nothing new (the graph's hashes are byte ranges of the stream).

**Prover.** The same work in another order; Flock's witness is now held through `C2`'s commitment, π1's peak. The
pipeline (low memory, D8t): at 8 signatures the first pass's peak RSS 3.38 → 3.45 GB (S32 1.76 → 1.79 GB; the warm
passes' peaks, π2's, unchanged: the table); at 128 signatures (the Ryzen, two passes) π1's live peak 3.55 → 3.82 GB
and the peak RSS 3.90 → 4.04 GB. `C1` needs `q_flock` (the witness's `z`), but Flock's
`a`, `b` (and the lincheck's stripe) could be made again from the trace after `C2`'s commitment: not built.

## 3. Soundness

π1-rec5's queries are π1-rec4's, reordered; what changes (`params/leanvm_univariate_params.py`, `rounds(.., "rec5")`):

- **`t` before Flock.** `t`'s identities are polynomial identities on `C1` and `C2` (and the public input), all
  fixed by their roots and out-of-domain answers before `t`; none involves Flock's challenges. Its error,
  `Σ deg / |E|` over `C1`'s and `C2`'s lists, is π1-rec4's (less the ring map's `6/|E|`, now elsewhere).
- **Flock after `C2`.** Its rounds are on `q_flock` (`C1`) alone; drawn after `C2` they are charged over both lists
  (`L_1 L_2`), as `t` is. Each stays above 165 bits after the lists.
- **The carried values.** Each is absorbed by a call before `ρ`, the first challenge whose bad set depends on them
  (`ρ` combines the relations they enter; `λ` and the batch come after). A value absorbed with a Flock round is one
  more message of that round: it enlarges no challenge's bad set (Flock's polynomials do not read it), and in the
  query-bounded model the prover's freedom to choose it is one more way to query, which `Q` already counts. The
  verifier reads every value from the stream in a fixed position (`fill_count` is a function of the shape), and
  `Filler::finish` requires that every carried value is read.
- **The ring map after the slices.** `f_0 … f_4` from the slices' call and `f_5` from the last: each `f_j` is drawn
  after the slices and after `f_0 … f_(j-1)`, so the stage-by-stage bound of π1-rec4 holds as it is (at most one bad
  `f_j` given the earlier ones); the calculator charges the whole `6/|E|` to both queries, as for π1-rec4.

On leanPCS (lists `listHi`, openings at `2^-160` a query, `params/leanvm_rec_params.py`): **137.63 bits at 8
signatures, 139.61 at 128, 140.77 at 400** as `Q/ε` at `Q = 2^64`, π1-rec4's: the weakest round is still the batch's
narrow pairs (`8/2^160` over the lists), which π1-rec5 does not touch. There is no Lean statement of π1-rec5 (nor of
π1-rec4 on leanPCS).

**Tests.** `transcript::tests::filler_carries_values_in_the_calls_room` (the writer and a filled channel agree; the
carried values read back in order; a flipped carried value changes the challenge of the call that carried it; a cut
stream is refused); `tests/counts.rs`, `rec5_carries_the_values_at_t` (at 8 and 128 signatures: the same stream
bytes, hashed bytes, challenges and claims as π1-rec4's, the Keccak-f pinned); `tests/prove_real.rs`,
`proves_and_verifies_keccak_rec5` on the 8-signature trace (π1's checks on the stream, the combined claims against the
committed stacks, the three leanPCS openings verified, five flipped stream bytes rejected), which wrote
`tests/vectors/keccak8_rec5.txt`; `tests/evm_vectors.rs` replays it with the Rust verifier (eight flipped bytes, the
carried values' region among them); `leanvm_rec`'s `tests/circuit.rs`, `keccak_rec5_8_d8t` (π2's circuit on the real
proof holds, its calls are the vector's claims, mutations caught, positions pinned) and `rec5_budget` (ignored: the
table above); `pi2_real`'s `real_end_to_end` with `PI2_VECTOR=keccak8_rec5`, in D8t and S32 (π2's proof, its openings
verified by `lean_pcs_verifier`, the contract's statement, the frame's attacks rejected).

## 4. Why the Keccak-256 chain cannot reach the targets

The targets, from the measured positions (`rec5_budget`): π2's positions that are not Keccak-f are 0.39M in D8t and
0.58M in S32 at 8 signatures, so `2^23` in D8t holds 65 Keccak-f and `2^22` in S32 holds 73. π1's three claim hashes
take 18 (`h40` of a 642-byte claim at 23 variables: four shared blocks and two last ones, six a claim). So π1's
transcript must be **at most 47 (D8t `2^23`) or 55 (S32 `2^22`)**.

Two lower bounds hold for any transcript that hashes each message before the challenge that follows it, with a
Keccak-256 chain or a duplex sponge on Keccak-f:

- **Calls.** Every challenge that follows a message is a new permutation: the seed, `α`'s call, Flock's skip, 25
  zerocheck rounds, the lincheck's `α` and 11 rounds, the ring map (with `t` in π1-rec4's order), `ρ` and the 12 batch
  rounds: **54 calls** at 8 signatures, whatever they carry (π1-rec5 makes 55: `t` has its own). The sumcheck rounds cannot be merged: a round of `k` variables of a summand of
  degree 2 sends `≥ 2k` scalars (a univariate skip, or `V_k`'s curve, more: `docs/leanvm/univariate/SPEC.md` §14.3),
  and its challenge must follow it; two variables a round cost the same two permutations (the pairs).
- **Bytes.** The stream's 8,648 hashed bytes and the state of each call: about **77 permutations**.

So the calls alone take 54 of S32's 55 and exceed D8t's 47, and the bytes take 77: the targets need π1's PIOP to have
fewer rounds and fewer bytes, not another Fiat–Shamir shape. π1-rec5 is at 85 of the about 77 that the stream allows. Where the rest
is, and what changing it would mean:

| | Keccak-f at 8 signatures | what would remove them |
|---|---:|---|
| Flock's zerocheck (skip + 25 rounds) | 27 | a zerocheck over fewer variables: Flock's block is `2^17` slots a Keccak-f (38,400 bits of states); the packing bits could only go by a larger skip, which costs more bytes than rounds |
| Flock's lincheck (`α` + 11 rounds) | 12 | merging it into the batch is circular (the batch's weight needs the ring switch's point, which the lincheck makes) |
| the batch (12 calls) | 23 | the EIP's claims are point claims: the ring switch's weight `Φ(eq(p, ·))` needs a sumcheck over `q_flock` (SPEC.md §14.2) |
| the slices (64 scalars) | 11 of the 12 | 64-bit packing: 32-bit packing halves them but doubles `q_flock` (dropped lever, SPEC.md §13) |
| the values at `t` (118) | 8 left after the carry | the minimum that keeps every relation linear (SPEC.md §8): 45 counters, 47 fingerprints, 19 factors, 7 others; a degree-`d` identity needs `d − 1` values whatever the commitment |

Not hashing π1's claims in π2 (the contract encodes them: about +224 B of frame each, +14K gas) would leave 85 Keccak-f
for π1-rec5 at 8 signatures: 10.8M positions in D8t (still `2^24`) and 4.76M in S32 (still `2^23`).

**Levers looked at and left.**
- A duplex sponge without the chained state: saves the state's 32 bytes a call, about 2 permutations here, and leaves
  Keccak-256's chain (π1's contract and the Lean share it).
- `C2`'s out-of-domain answer moved to the next call (π1-rec4's slices' call is one byte past 12 blocks): one
  permutation, but it binds the root after `t`; π1-rec5's order already removes that call.
- The values at `t` committed (a third commitment) and not hashed: unsound. The verifier uses them in the clear, so
  they must be fixed before the challenge that checks them against the commitment, that is hashed.
- The batch run alongside Flock's zerocheck (its rounds have room for two scalars): the values must precede `ρ`, so
  the zerocheck's room goes to them or to the batch, not both; and the ring switch then needs its own sumcheck and a
  fourth claim (+6 Keccak-f): 98, worse.
- `λ` as a power of `ρ`, narrow ring-map challenges: they save a challenge, not a permutation.

## 5. What is left

- π1-rec5 is worth taking with any change that needs room in π2's `2^24` (capacity past 400 signatures, a costlier
  π2 gadget, more claims hashed); on its own at 8 signatures it changes nothing measurable.
- Reaching `2^23` (D8t) or `2^22` (S32) needs π1's PIOP to lose about 40 rounds or 3 KB of hashed stream: a Flock
  block with fewer variables, or point claims without the batch (not the EIP's), not a Fiat–Shamir shape.
- π1-rec5's prover holds Flock's witness through `C2`'s commitment: its peak at 128 signatures is not measured.
- No Lean statement; no adversarial review yet.
