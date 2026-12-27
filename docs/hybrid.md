<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The hybrid verifiers: π1's chain split between the contract and π2 (p2, p5)

Two prototypes of the recursion's prover-time / gas frontier ([`pareto.md`](pareto.md) §2): **p2** (π2 at `2^22`,
`PI2_CUT=22`, branch `pareto-p2`) and **p5** (π2 at `2^21`, `PI2_CUT=21`, branch `pareto-p5`). π1-rec4's proof is the
same (the committed `keccak8_rec4.txt`, the same transcript, the same three claims); what changes is how π1's verifier
is checked: the PIOP contract runs some runs ("segments") of π1's Fiat–Shamir chain itself, on EIP-8563's
`KECCAKF1600`, from the bytes they absorb, which the frame's transcript carries, and π2 (S32's rows of 32 with the
block fold) proves the rest of π1's verifier. Every π1 Keccak-f the contract computes leaves π2's circuit (49,152
positions each); a byte of calldata costs 64 gas. Code: `crates/leanvm/rec/src/side.rs`; the compiler's cut
(`circuit::compile::pi2_cut`), the side chains in the contract's code (`leanvm_statement::evm::codegen`:
`Node::SideSeed`, `Node::SideHash`, `Node::StateHead`); tests `crates/leanvm/rec/tests/hybrid.rs`.

## 1. The cuts

π1's chain at 8 signatures (`hybrid.rs`'s `survey`): the seed (0), `C1`'s call (1, 88 B), Flock's skip (2, 192 B, two
Keccak-f), Flock's 37 rounds (3 … 39, 48 B each), `C2`'s call (40, 1,600 B, 13), the values at `t` (41, 2,832 B, 22),
the batch's 11 pairs (42 … 52, 192 B each, two each) and its plain round (53, 48 B): 99 Keccak-f; π1's three claims'
hashes add 15 in the deployed circuits.

| | p2 (`Hybrid22`) | p5 (`Hybrid21`) |
|---|---|---|
| on chain | π1's claims encoded and hashed (none in π2's circuit); chain 3 … 26 (Flock's first 24 rounds) | the claims; chain 0 … 39 (seed, `C1`, skip, the 37 rounds) and 42 … 53 (the batch) |
| π2 keeps | 75 Keccak-f (chain 0, 1, 2, 27 … 53) | 35 Keccak-f (`C2`'s call, the values at `t`) |
| π2's positions | 4,166,784 of `2^22` (99.3%) | 2,079,776 of `2^21` (99.2%) |
| side region (in the transcript) | 1,192 B (an input state, 24 rounds) | 4,256 B (`C1`'s call, skip, rounds; an input state, the batch) |

**Why these.** π1's claims' hashes cost about 33 B of calldata a Keccak-f moved and Flock's rounds 48 B (a round is one
Keccak-f): the cheapest. Hashing no claim in π2 takes it from 6,217,504 to 5,405,504 positions; `2^22` then needs 24
of the 37 rounds (`hybrid.rs`'s `sweep`, `SWEEP=3-27,3-26`: 4,166,784 at 24, 4,217,760 at 23). For `2^21`, moving everything
but `C2`'s call and the values at `t` (35 Keccak-f) fits with 17K positions to spare; keeping `C1`'s call in π2 too
(36) misses by 37K positions (`SWEEP=0-1+2-40+42-54`: 2,134,144), the seed and `C1`'s call (37) by 85K
(`2-40+42-54`: 2,182,624). The glue that
stays (π1's `E` arithmetic, 2,051 + 1,437 rows of 32, its constants, packings, the later blocks' free bits) is about
0.45M positions whatever the cut, so `2^21` needs about 86 of the 99 Keccak-f out. The next cheapest after the batch
(95 B a Keccak-f) are `C2`'s call (123 B) and the values at `t` (129 B), each a single hash; `C2`'s call on chain instead
of `C1`'s (`0-1+2-41+42-54`) fits with room (1,427,584) but costs 1,552 B more (431,112 gas).

## 2. The mechanism and its soundness

**What crosses** (`side::CutPlan`, on π1's expanded graph; every crossing value is a public value of π2, bound by a
port, `docs/recursion.md` §2):

- **into the contract**: a segment's input state, the 40-byte state of π2's hash before it, sent in π2's stream right
  before the segment's bytes (a root's read: its bytes `0 .. 16`, then `16 .. 40`), and ported in π2 from its digest
  (five limbs, `Source::SideRoot`);
- **into π2**: every challenge of a segment's hash (`Low`, or a wide draw's `Wide`; computed by the contract), the
  segment's last state when π2's next hash absorbs it (computed: its head and low bytes; in π2 free bits, the message
  of that hash, packed into a five-limb port), and the segment's stream reads π2's algebra uses (24-byte scalars, and in
  p5 `C1`'s row counts, whose bits π2 needs for its bit fields: free bits packed into the read's limb); elements in
  **wide ports** of up to ten (`Source::SideWide`: `Σ_k γ^k (L_{3k} + Y L_{3k+1} + Y² L_{3k+2})`, one row of 32);
- **into the claims**: π1's claims are encoded and hashed by the contract (the fallback of
  [`recursion.md`](recursion.md) §5); a claim word the contract has (a challenge it computes, a pair's coordinate of
  one, a segment's scalar or root) is taken from it (`CallWord::Side`, `SidePair`, `SideRoot`), the others from π2's
  ported public values as before.

**The verifier** (`pi2::verifier::reduce_with`, transcript `leanvm-rec-pi2v12-hybrid`): it reads its public data, the
side region last; computes the side values (`SideSpec::evaluate`, the contract's `SideSpec::record`: a side chain's
first hash is the chain hash, `evm_link::chain`, of the 40 calldata bytes of its input state and the bytes after them,
or for π1's seed of π1's name and IV, constants, and the resolved claim's message; its next hashes keep their state;
each side chain in its own buffer); appends them to the public scalars; then runs π2's PIOP as S32's. The IV binds the
side computation through the circuit's digest (`SideSpec::digest_bytes`).

**Soundness.** (1) *π1's chain is computed bit for bit*: every hash is π2's or the contract's; a contract segment starts
from the 40 bytes the port binds to π2's digest of the hash before it (for all but one `γ`), each next hash keeps the
contract's state, and π2's hash after a segment absorbs bits bound by a five-limb port to the contract's state. The
segments' scalars π2's algebra reads are bound to the calldata bytes the contract hashed, and every challenge π2 reads
of a segment is the contract's. (2) *Fiat–Shamir of π2*: π2's chain absorbs its whole stream up to `W`'s commitment
before `α, γ`, the side region included, and the computed values are functions of it and of the resolved claim (in the
seed): every public value is fixed before π2's first challenge, as its other public inputs. (3) *Composition*: π2's
knowledge soundness gives a witness of its circuit with these public values; with the contract's values it is a
valuation of every node of π1's recorded graph, π1's verifier run on a π1 transcript (π2's witness bytes for π2's
hashes, the calldata's for the contract's) with its chain exact; its zero checks hold (all in π2's part), and its
claims are the ones the contract encodes. π1-rec4's soundness then applies unchanged.

**The error terms** (per query, as `docs/recursion.md` §7): π2's rounds at `N = 2^22` (`2^21`): the copy argument
`(2N + 2J + 1)/|E|` and `t`'s `(4N + 1)/|E|` one bit (two bits) better than S32's 168.0 and 167.0 bits; a wide port's
fingerprint is injective but for at most nine `γ` (its degree in `γ`), so the `γ` term is `9/|E|` (2^-188.8) instead of
`1/|E|`; the block fold and `ρ` rounds unchanged (190.4, 188.1 bits). The contract's chain is exact (no error). The
openings' extraction (`2^-160` each) stays the limit and π1-rec4's own soundness (155.63 bits by its recorded graph)
the composition's: **about 155.4 bits, as 2.b**, with the same unbounded terms (π1's Fiat–Shamir at Keccak-f[1600],
`h40` collisions there). Not in the Lean: the cut is new code (`formal/` states the deployed circuits).

**Tests** (`tests/hybrid.rs`, `PI2_CUT=22|21`): the circuit checked on the extended stream (π1's stream and a tail of
the crossing values, which the witness plan replays as the stream); π2's proof, its openings verified by
`lean_pcs_verifier`; the contract's statement that of exactly the six claims the openings prove (π1's three, the
vector's); the contract = the Rust verifier word for word (`contract::parity`); every calldata byte flipped at bits 0
and 7 rejected or another statement (the side region's included); the frame's attacks; `LEANPCS_VERIFIER` accepting
with exactly its `limits.execution`; crossing values changed: a computed value in π2's witness (a challenge, the last
state) or a side read in the transcript (an input state, a scalar, a row count, a root): a false claim each; pinned
(`PINS`). D8t's and S32's proofs, contracts and pins are unchanged (`pi2_real`'s pins at 8 signatures).

## 3. Measured (8 signatures)

EPYC 9355P (h3, shared with other agents' builds: indicative), 8 threads `taskset -c 0-7`, `tests/pipeline.rs`
(`PIPELINE_REPEAT=5`, low memory) and `aggregate --repeat 5`, medians of 3 runs interleaved with 2.b (S32).

| | 2.b (S32) | p2 (`2^22`) | p5 (`2^21`) |
|---|---:|---:|---:|
| π1 to its stream / its openings | 0.100 / 0.045 s | 0.097 / 0.043 s | 0.111 / 0.043 s |
| π2: `W`, `h`, `q`, `Q` | 0.020, 0.033, 0.217, 0.150 s | 0.011, 0.017, 0.202, 0.072 s | 0.006, 0.009, 0.120, 0.037 s |
| π2's proof, its openings | 0.422, 0.125 s | 0.303, 0.068 s | 0.173, 0.045 s |
| **the proofs** | **0.703 s** | **0.516 s** | **0.362 s** |
| the aggregation of the 6 openings | 0.437 s (4.14 GB) | 0.432 s (4.14 GB) | 0.362 s (3.50 GB) |
| **prover** | **1.14 s** | **0.95 s** | **0.72 s** |
| peak RSS (the proofs) | 1.87 GB | 1.07 GB | 0.70 GB |
| proof frame / transcript | 834 / 728 B | 2,394 / 2,288 B | 5,106 / 5,000 B |
| PIOP execution | 39,065 | 70,971 | 82,294 |
| gas: standard / floor, **paid** | **59,865** / 58,376 | 116,731 / **158,216** | 171,446 / **331,784** |
| claims | 6 | 6 | 6 |
| contract code | 18,940 B | **35,696 B** | **41,480 B** |

2.b's column is its run interleaved with p5's (with p2's: 0.697 s and 0.437 s, 1.13 s). p2 at 25 rounds (the first
measurement, 28 blocks): 0.486 s and 0.432 s, 0.92 s, for 161,288 gas: the tighter fit at 24 rounds (36 blocks) costs
`q`'s evaluation about 0.04 s (more selector pairs a position) for 3,072 gas less. p5's aggregation is faster than six openings' usually
are ([`pareto.md`](pareto.md) §1: a step at six, the guest's tables past `2^19` rows): π2's openings at `2^21` are
small enough that its tables stay below.

**EIP-170.** Both contracts exceed 24,576 B (straight-line code), by 11,120 B (p2) and 16,904 B (p5). p2's: the
indicators' denominators 12,758 B (π2 at 99.3% of `2^22` takes 36 blocks, against S32's 17: `layout::pad_counts` buys
rows with selector pairs), the push formulas 5,497, π1's claims written and hashed 4,712, the side chain 2,948 (24
hashes of about 123 B), the row's cells 2,367, the ports 1,583. The denominators shrink with slack (`sweep`: 10,049 B
at 25 rounds, 161,288 gas, 33,204 B in all; 4,409 B at 33 rounds, 185,864 gas, 29,121 B). The fix: (a) a loop for a
segment's hashes (its body once, the challenges stored to memory: about −2.8K in p2, −6.7K in p5); (b) a loop over the
denominators of one block size, or a `pad_counts` that minimises the selector pairs under the fit (they are what grows
at a tight fit); (c) with (a), p2 at 33 rounds is about 25.3K, so (b) is needed at any cut. p5's: denominators 11,573 B
(39 blocks), the side chains 7,000 B; (a) and (b) bring it near S32's 19K. The gas would hardly move (a loop's control
is a few gas an iteration).
