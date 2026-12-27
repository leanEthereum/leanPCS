<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The hybrid verifier: π1's chain split between the contract and π2 (p2)

A prototype of the recursion's prover-time / gas frontier ([`pareto.md`](pareto.md) §2): **p2** (π2 at `2^22`,
`PI2_CUT=22`). π1-rec4's proof is the
same (the committed `keccak8_rec4.txt`, the same transcript, the same three claims); what changes is how π1's verifier
is checked: the PIOP contract runs some runs ("segments") of π1's Fiat–Shamir chain itself, on EIP-8563's
`KECCAKF1600`, from the bytes they absorb, which the frame's transcript carries, and π2 (S32's rows of 32 with the
block fold) proves the rest of π1's verifier. Every π1 Keccak-f the contract computes leaves π2's circuit (49,152
positions each); a byte of calldata costs 64 gas. Code: `crates/leanvm/rec/src/side.rs`; the compiler's cut
(`circuit::compile::pi2_cut`), the side chains in the contract's code (`leanvm_statement::evm::codegen`:
`Node::SideSeed`, `Node::SideHash`, `Node::StateHead`); tests `crates/leanvm/rec/tests/hybrid.rs`.

## 1. The cut

π1's chain at 8 signatures (`hybrid.rs`'s `survey`): the seed (0), `C1`'s call (1, 88 B), Flock's skip (2, 192 B, two
Keccak-f), Flock's 37 rounds (3 … 39, 48 B each), `C2`'s call (40, 1,600 B, 13), the values at `t` (41, 2,832 B, 22),
the batch's 11 pairs (42 … 52, 192 B each, two each) and its plain round (53, 48 B): 99 Keccak-f; π1's three claims'
hashes add 15 in the deployed circuits.

| | p2 (`Hybrid22`) |
|---|---|
| on chain | π1's claims encoded and hashed (none in π2's circuit); chain 3 … 32 (Flock's first 30 rounds) |
| π2 keeps | 69 Keccak-f (chain 0, 1, 2, 33 … 53) |
| π2's positions | 3,860,800 of `2^22` (92.0%) |
| side region (in the transcript) | 1,480 B (an input state, 30 rounds) |

**Why this: the cheapest cut whose contract fits EIP-170.** π1's claims' hashes cost about 33 B of calldata a
Keccak-f moved and Flock's rounds 48 B (a round is one Keccak-f): the cheapest. Hashing no claim in π2 takes it from
6,217,504 to 5,405,504 positions; `2^22` then needs 24 of the 37 rounds (`hybrid.rs`'s `sweep`: 4,166,784 at 24,
4,217,760 at 23), but π2 then fills `2^22` to 99.3% and `layout`'s padding needs 36 blocks, whose selector pairs are
the verifier's indicators: 12.9K B of code, 30,897 B in all. The contract fits from 30 rounds on (`sweep`, the compact
contract: 27 rounds 25,003 B, 28 25,116 B, 30 23,793 B), 18,432 gas more than 24 rounds. Segments start after π1's
seed (chain 1 on), and every read inside one is a 24-byte scalar (`CutPlan` asserts both).

## 2. The mechanism and its soundness

**What crosses** (`side::CutPlan`, on π1's expanded graph; every crossing value is a public value of π2, bound by a
port, `docs/recursion.md` §2):

- **into the contract**: a segment's input state, the 40-byte state of π2's hash before it, sent in π2's stream right
  before the segment's bytes (a root's read: its bytes `0 .. 16`, then `16 .. 40`), and ported in π2 from its digest
  (five limbs, `Source::SideRoot`);
- **into π2**: every challenge of a segment's hash (`Low`, or a wide draw's `Wide`; computed by the contract), the
  segment's last state when π2's next hash absorbs it (computed: its head and low bytes; in π2 free bits, the message
  of that hash, packed into a five-limb port), and the segment's stream reads π2's algebra uses (24-byte scalars); elements in
  **wide ports** of up to ten (`Source::SideWide`: `Σ_k γ^k (L_{3k} + Y L_{3k+1} + Y² L_{3k+2})`, one row of 32);
- **into the claims**: π1's claims are encoded and hashed by the contract (the fallback of
  [`recursion.md`](recursion.md) §5); a claim word the contract has (a challenge it computes, a pair's coordinate of
  one, a segment's scalar) is taken from it (`CallWord::Side`, `SidePair`), the others from π2's
  ported public values as before.

**The verifier** (`pi2::verifier::reduce_with`, transcript `leanvm-rec-pi2v12-hybrid`): it reads its public data, the
side region last; computes the side values (`SideSpec::evaluate`, the contract's `SideSpec::record`: a side chain's
first hash is the chain hash, `evm_link::chain`, of the 40 calldata bytes of its input state and the bytes after them;
its next hashes keep their state;
each side chain in its own buffer); appends them to the public scalars; then runs π2's PIOP as S32's. The IV binds the
side computation through the circuit's digest (`SideSpec::digest_bytes`).

**Soundness.** (1) *π1's chain is computed bit for bit*: every hash is π2's or the contract's; a contract segment starts
from the 40 bytes the port binds to π2's digest of the hash before it (for all but one `γ`), each next hash keeps the
contract's state, and π2's hash after a segment absorbs bits bound by a five-limb port to the contract's state. The
segments' scalars π2's algebra reads are bound to the calldata bytes the contract hashed, and every challenge π2 reads
of a segment is the contract's. (2) *Fiat–Shamir of π2*: π2's chain absorbs its whole stream up to `W`'s commitment
before `α, γ`, the side region included, and the computed values are functions of it: every public
value is fixed before π2's first challenge, as its other public inputs. (3) *Composition*: π2's
knowledge soundness gives a witness of its circuit with these public values; with the contract's values it is a
valuation of every node of π1's recorded graph, π1's verifier run on a π1 transcript (π2's witness bytes for π2's
hashes, the calldata's for the contract's) with its chain exact; its zero checks hold (all in π2's part), and its
claims are the ones the contract encodes. π1-rec4's soundness then applies unchanged.

**The error terms** (per query, as `docs/recursion.md` §7): π2's rounds at `N = 2^22`: the copy argument
`(2N + 2J + 1)/|E|` and `t`'s `(4N + 1)/|E|` one bit better than S32's 168.0 and 167.0 bits; a wide port's
fingerprint is injective but for at most nine `γ` (its degree in `γ`), so the `γ` term is `9/|E|` (2^-188.8) instead of
`1/|E|`; the block fold and `ρ` rounds unchanged (190.4, 188.1 bits). The contract's chain is exact (no error). The
openings' extraction (`2^-160` each) stays the limit and π1-rec4's own soundness (155.63 bits by its recorded graph)
the composition's: **about 155.4 bits, as 2.b (argued, not in the Lean)**, with the same unbounded terms (π1's Fiat–Shamir at Keccak-f[1600],
`h40` collisions there). Not in the Lean: the cut is new code (`formal/` states the deployed circuits).

**Tests** (`tests/hybrid.rs`, `PI2_CUT=22`): the circuit checked on the extended stream (π1's stream and a tail of
the crossing values, which the witness plan replays as the stream); π2's proof, its openings verified by
`lean_pcs_verifier`; the contract's statement that of exactly the six claims the openings prove (π1's three, the
vector's); the contract = the Rust verifier word for word (`contract::parity`); every calldata byte flipped at bits 0
and 7 rejected or another statement (the side region's included); the frame's attacks; `LEANPCS_VERIFIER` accepting
with exactly its `limits.execution`; crossing values changed: a computed value in π2's witness (a challenge, the last
state) or a side read in the transcript (an input state, a scalar): a false claim each; pinned
(`PINS`). D8t's and S32's proofs, contracts and pins are unchanged (`pi2_real`'s pins at 8 signatures).

## 3. Measured (8 signatures)

EPYC 9355P (h3, shared with other agents' builds: indicative), 8 threads `taskset -c 0-7`, `tests/pipeline.rs`
(`PIPELINE_REPEAT=5`, low memory) and `aggregate --repeat 5`, medians of 3 runs interleaved with 2.b (S32).

| | 2.b (S32) | p2 (`2^22`) |
|---|---:|---:|
| π1 to its stream / its openings | 0.101 / 0.044 s | 0.096 / 0.044 s |
| π2: `W`, `h`, `q`, `Q` | 0.022, 0.033, 0.220, 0.151 s | 0.011, 0.019, 0.130, 0.072 s |
| π2's proof, its openings | 0.429, 0.124 s | 0.233, 0.070 s |
| **the proofs** | **0.708 s** | **0.449 s** |
| the aggregation of the 6 openings | 0.435 s (4.14 GB) | 0.430 s (4.14 GB) |
| **prover** | **1.14 s** | **0.88 s** |
| peak RSS (the proofs) | 1.87 GB | 1.05 GB |
| proof frame / transcript | 834 / 728 B | 2,682 / 2,576 B |
| PIOP execution | 39,065 | 66,437 |
| gas: standard / floor, **paid** | **59,865** / 58,376 | 116,805 / **176,648** |
| claims | 6 | 6 |
| contract code (EIP-170: 24,576 B) | 18,940 B | **23,793 B** |

The fewer blocks of p2's 30 rounds make `q` cheaper than at 24 rounds (0.130 against 0.202 s; 24 rounds: 0.516 s for the proofs, 158,216
gas, 35,696 B of straight-line code).

**The contract within EIP-170** (24,576 B). The cut contract is built for size (`codegen::Entry::compact`, on for a
circuit with a side computation, off for D8t's and S32's, whose contracts and pins are unchanged):

- each segment's run of equal hashes is one loop (`Node::SideRun`, `codegen::run_code`: the kept state, the bytes
  copied, the padding stored, `KECCAKF1600`, the challenge stored; position-independent by `PC`), its challenges read
  back (`Node::RunLow`);
- the transcript's and the statement's sponges are p1's compact ones (`evm_link::sponge::Sponge::compact`: masks by
  shifts, whole blocks of calldata or memory in a loop; `evm_link::Options::compact`);
- a wide port of the side region's consecutive scalars is one loop over calldata, Horner's rule (`Node::CalldataSum`,
  `verifier::Limbs::calldata_sum`);
- the cut's layout takes the fewest selector pairs that fit (`layout::pad_counts_fewest_pairs`, an exact Pareto front
  of rows against pairs, in place of the greedy).

The proofs are unchanged by them (the same stream and openings; the bytecode and its execution only): p2 at 24 rounds
went from 35,696 to 30,897 B (side chain 2,948 → 456 B, transcript 1,545 → 652, statement 4,712 → 3,501, ports and
reads −0.4K); what is left is the indicators of a tight layout, so the round count is the lever. Their code:

| p2 (30 rounds) | B |
|---|---:|
| indicators (denominators) | 5,599 |
| push formulas | 5,574 |
| claims written and hashed, the statement | 3,501 |
| the row's cells (fold) | 2,367 |
| identity and claims | 1,379 |
| ports, calldata reads | ~1.3K |
| transcript | 652 |
| side chain | 510 |
| **total** | **23,793** |
