<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night notes (`rd8t`): π2 in rows of 8, Keccak-f in two aligned arrays (D8t)

Base: `night-opt` (`6fbd6a5a`). The idea is `docs/night/fable-ideas.md` §2 ("D8t"). π1 (π1-rec4, its proof format, its
three claims) is unchanged; only π2's circuit (row width, Keccak-f gadget), and with it π2's verifier, prover and
contract, change.

**Status (2026-12-21).** D8t is current: π2's circuit in π2v8 and on (π2v10 today, `eipfaithful.md` §7). The gas
figures here are of the frame-of-claims model (`pcs_gas` 5,000 + 1,000 a claim, the frame-index byte), history; §5's
frame scan was reverted (`fscan.md`).

## 1. Step 1, the go/no-go: the count (measured)

`crates/leanvm/rec/src/circuit/keccak8.rs` (D8t's Keccak-f), the units in rows of 8 (`units.rs`: Horner windows of 7
bits, a top window of 3, the `E` units whose slot operand cannot end there copied first), compiled from π1-rec4's
recorded verifier on the real proofs (`tests/circuit.rs`, `d8t_counts`, ignored; h6, 2026-12-19), π1's three claims
hashed (their `K320` payloads), the witness checked by `spec::Circuit::check` and the claims' hashes equal to the
vector's:

| | D16v, 128 sig. | **D8t, 128 sig.** | D16v, 400 sig. | **D8t, 400 sig.** |
|---|---:|---:|---:|---:|
| positions used (of `2^24`) | 16,450,528 (98.1%) | **15,967,064 (95.2%)** | 16,714,528 (99.6%) | **16,223,448 (96.7%)** |
| Keccak-f positions | 15,992,832 | 15,507,072 | 16,244,736 | 15,751,296 |
| other positions (glue) | 457,696 | 459,992 | 469,792 | 472,152 |
| regions / blocks | 18 / 33 | 14 / 26 | 18 / 42 | 14 / 25 |
| **selector pairs** | 197 | **110** | 305 | **118** |
| **the verifier's formulas: terms / products** | 454 / 176 | **121 / 25** | 454 / 176 | **121 / 25** |
| fold values at `t` | 16 | **8** | 16 | **8** |

**It fits, with room**: 483,464 positions fewer than D16v at 128 signatures (−2.9%), and the glue (packings, `E`
units, free bits, ports) costs about the same in rows of 8 (+0.5%). Beyond the eight fold values, the verifier's work
collapses: 110 selector pairs instead of 197 (305 at 400 signatures, where D16v had no room to pad its regions), and
121 formula terms instead of 454. So the standard side, which binds once the stream loses 192 bytes, drops too.

### The gadget (what was counted)

A round is two arrays of rows of 8, each aligned with one layer:

| region | rows a round | roles (pull: push) |
|---|---:|---|
| `keccak8/theta`, a θ column `(x, ·, z)` | 320 | 0–4 (`A_(j−1)[x, y, z]`): `b = c_y + c_7`, to the Χ row of `ρπ(x, y, z)`; 5, 6 (free ends): `C_j[x][z] = Σ_(y<5) c_y`, to two D slots; 7 (`D_j[x][z]`): spare (a constant, or junk) |
| `keccak8/chi`, a χ row `(·, y', z')` | `64 · planes` | 0–4 (`b`): `χ_x = c_x + c_(x+2) + c_(x+1) c_(x+2)` (+`RC` by `κ` at plane 0, role 0); 5 (`C_j[x−1][z]`): `D_j[x][z] = c_5 + c_6`, to its Θ row's role 7; 6 (`C_j[x+1][z−1]`): spare; 7: a forward (unused) |
| `keccak8/d` | the last round's D values no Χ row holds | four D units (`D = c_(2u) + c_(2u+1)`, then a spare slot) |

- **Every Keccak value has fan-out one**: no forward carries one (D16v forwards each `D` through four rows and chains
  the partial sums). `A_(j−1)` ends at its Θ row, whose column sum `C_j` is its own; `C_j[x][z]` is pushed twice
  (roles 5 and 6), each copy ending at one of its two consumers' D slots; `D_j[x][z]` ends at its Θ row's role 7, read
  by the row's five `b`; each `b` ends at its Χ row. Round `j`'s 320 D values are made in round `j`'s 320 Χ rows (one
  a row), so there are no `kprep` nor `kd` rows.
- **`24 · 640 · 8 = 122,880` positions a permutation** (D16v 128,000); a digest's (the last round's Χ rows of plane 0
  only, its 256 other D values in 64 `keccak8/d` rows) 121,344 (D16v 123,904).
- Degree ≤ 2 throughout; every placed cell is read by a formula of its row (role 7 by roles 0–4, the Χ row's role 6 by
  role 5): the layout's invariant (`Builder::finish`).
- ι: `κ = RC_j[z']` at the plane-0 Χ rows' role 0. The input's constants (padding, capacity) take Θ rows' spare role 7.

## 2. The full π2 on D8t (built, `dd75b72d`)

What changed, and what did not:

- **The circuit** (`crates/leanvm/rec/src/circuit`): `keccak8.rs` (the gadget above); `keccak::Permutation` picks the
  template by the rows' width; `units.rs` in rows of 8 (Horner windows of 7 bits and a top window of 3 bits, two a
  row; an `E` unit whose slot operand cannot end there has that operand's three limbs copied first, `copy` units,
  instead of D16v's nine-role forwarded unit); `compile::LOG_WIDTH = 3` (`compile::pi2_with` compiles either width,
  for the counts); the witness plan fills rows of 8 (`plan.rs`, one template a last round's planes, as D16v).
- **π2's PIOP is unchanged**: `pi2::circuit::Circuit` was generic in the row width `r` (its prover asserts `r ≥ 3`);
  at `r = 3` the stream carries 8 fold values and `W`'s claim reads the fold at `(ρ, ρ², ρ⁴, w_3, …, w_23)`. The
  transcript's name is new, **`leanvm-rec-pi2d8`** (`pi2::verifier::NAME`), so a D16v proof is not a D8t proof; the IV
  (tag `leanvm-rec-iv-v4`) hashes the circuit's digest, which binds its width, regions, blocks, `σ` and `κ`.
- **The contract** is regenerated from the recorded verifier at `r = 3`: 10,184 B of code at 128 signatures (D16v
  15,539), 10,466 B at 400 (19,319).

### 2.1 Tests (h6, 2026-12-19; all pass)

- `cargo test --release -p leanvm_rec` (every default test): the sponge's tests in **both widths** (`circuit::tests`:
  Keccak-256, the rate lanes of the wide draws, `K320` at every length `0 ..= 420` and π1's claims' lengths, every pull
  equal to its push, wired mutations caught; `d8_rows_a_permutation`: 7,680 Θ and 7,680 Χ rows a permutation, a
  digest's 64 `d` rows, no constant rows); `tests/circuit.rs` on the real π1-rec4 and π1-rec3 proofs (the calls and
  payloads the vector's, every digest and element the evaluator's, mutations caught, the claims dropped last first at
  smaller bounds: `[0, 1, 2]` 15,967,064 positions, `[0, 1]` 15,212,728, `[0]` 14,333,928, none 13,454,112);
  `tests/witness_plan.rs` (the plan replays the compiler's witness; replay 7.9 ms on h6); `tests/pi2.rs` (the PIOP's
  synthetic D16v circuits, unchanged).
- **The main line at 32 signatures now fits `2^24`** (16,670,432 positions, 99.4%, none of its claims hashed: D16v
  needed `2^25`): `keccak_32_d8t_fits` replaces `keccak_32_d16v_does_not_fit`.
- `tests/circuit_audit.rs` (ignored, all three shapes): determinism from the bits and free cycles, an independent
  evaluator, every bit reaching a zero port or the statement, flipped bits caught at a zero port, the targeted cheats
  moved to D8t's roles (a wrong `b` at Θ roles 0 and 4, a wrong `C` at roles 5 and 6, a wrong χ at Χ roles 0 and 3, a
  wrong `D` at Χ role 5 and at a last round's `d` unit, fused XOR slots, non-bits at bit loops): each rejected at its
  own slot; the payloads `K320` of an independent encoding on real, flipped and random streams.
- `tests/pi2_real.rs` (ignored): `real_gas` (128 and 400 signatures, the contract = the Rust verifier),
  `real_end_to_end` at 128 and 400 signatures (the four openings accepted by `lean_pcs_verifier`, the contract
  accepting with its frame declaring exactly the seven claims, every one of the 400 calldata bytes flipped at bits 0
  and 7 rejected, 73 raw-frame payload changes and cuts rejected, every claim's root changed rejected, the frame's
  attacks rejected), `dropped_claim_end_to_end` (`F`'s claim encoded: 665 B, 72,544 gas; D16v 857 B, 84,832).
- **Pins updated in the same commit** (`dd75b72d`, `pi2_real.rs` and `pipeline.rs`): π2's stream `ed55d63f…`, roots
  `f73b8149…`, `09a04609…`, openings `ed0b305f…` (`pipeline.rs`'s `1f858740…`), code `c078d148…`, gas `(22,715, 29,107,
  55,648)`: a new circuit and a new transcript name change every byte.

### 2.2 Gas (measured, `real_end_to_end`, `real_gas`)

| | D16v (`night-opt`) | **D8t** |
|---|---:|---:|
| calldata | 593 B | **401 B** (`−8 · 24`) |
| execution, 128 signatures | 34,345 | **22,715** (−34%) |
| standard / floor, with the frame (281 B) and `pcs_gas` 12,000 | 60,293 / 67,936 | 45,603 / 55,648 |
| **paid, 128 signatures** | **67,936** | **55,648 (−12,288, −18.1%)** |
| paid, 400 signatures | 68,481 (standard binds, 305 pairs) | **55,648** (execution 23,308, 118 pairs) |
| the PIOP's frame alone (the EIP's PIOP column) | 43,809 | 29,107 |
| contract code, 128 / 400 signatures | 15,539 / 19,319 B | 10,184 / 10,466 B |

**The floor binds by 10,045 gas**: the standard side is 45,603, so execution no longer counts at all (it would take
another 157 B of calldata cut before it did). Fable's estimate was "about 57,000, the standard side binding": the
pairs (197 → 110) and the formula terms (454 → 121) cut the execution by a third, which the estimate did not count. The
400-signature shape now pays exactly the 128-signature price (one formula set, few regions: 118 pairs).

Where the 55,648 go: `64 · (401 + 281) + 12,000`; the 401 B are the public input (32), two roots (80), two
out-of-domain answers (48), the 8 fold values (192), `ξ` and `s` (48) and the frame index (1).

### 2.3 Prover (measured)

The pipeline (`tests/pipeline.rs`: trace of 128 signatures → π1-rec4 and its openings → π2's witness, proof and four
openings), `night-opt` (`6fbd6a5a`, D16v) interleaved with D8t, each run the median of 3 warm passes,
`LEANVM_NUM_THREADS=8`; binaries built on h4 (AVX-512:
`x86-64-v4 +gfni,+vpclmulqdq,…`; AVX2: `x86-64-v3 +pclmulqdq,+vpclmulqdq,+gfni,+aes`).

**h3, AMD EPYC 9355P, AVX-512, `taskset -c 0-7`, 6 interleaved runs each:**

| | D16v | D8t |
|---|---:|---:|
| π1-rec4 proof (unchanged) | 0.876–0.882 s | 0.874–0.881 s |
| π2 proof | 0.853–0.868 s (median 0.860) | **0.815–0.825 s (median 0.819)**, −0.04 s (−5%) |
| π2 openings | 0.705–0.714 s | 0.704–0.713 s |
| **total** | 2.654–2.697 s (median 2.676) | **2.612–2.648 s (median 2.637)**, −1.5% |
| live peak (pass 3, the memory profiler) | 5.76 GB | 5.83 GB |
| peak RSS, warm passes | 6.83–6.85 GB | 7.30–9.29 GB (allocator; the live peak is the same) |

**h2, Intel Core Ultra 7 265, AVX2 + GFNI + VPCLMULQDQ, 8 P-cores (`taskset -c 0-7`):** 6 interleaved runs each, the host
shared with another benchmark (load about 6 between runs), so π1's and the openings' times move by ±0.1 s from run to
run:

| | D16v | D8t |
|---|---:|---:|
| π1-rec4 proof (unchanged) | 1.663–1.714 s | 1.688–1.725 s |
| π2 proof | 1.691–1.729 s (median 1.716) | **1.662–1.698 s (median 1.677)**, −0.04 s (−2%) |
| π2 openings | 1.408–1.572 s | 1.407–1.483 s |
| **total** | 5.202–5.417 s (median 5.33) | **5.225–5.357 s (median 5.31)**: the same within the noise |
| peak RSS, warm passes | 6.85–8.95 GB | 7.30–7.32 GB |

**Memory**: the same. The live peak (`PIPELINE_MEMPROF`'s accounting, h3) is 5.83 GB against 5.76 GB (+1%: the witness
plan's per-permutation holes, D8t's Θ rows' free ends); the warm passes' resident peak moves with jemalloc's reuse
between passes (h3: D8t higher in two runs of three, h2: lower).

Why π2's proof is a little faster: the coset pass evaluates rows of 8 with 50 groups of 130 terms and 21 products
(D16v: 454 terms, 176 products, 197 pairs), and `P_v`'s quadratic form is smaller. Everything else in π2 (`W`, `Q`'s
`12N` words and their transforms, the openings) has the same size: `N` is still `2^24`.

## 3. Soundness (as `Q/ε`, `Q = 2^64`)

**The PIOP** (`PI2.md` §7) is independent of the row width; what moves:

| round | D16v | D8t |
|---|---|---|
| the copy argument `(α, β, γ)`: `(4N + 4)/2^192` over `L_W` | unchanged (`N = 2^24`) | unchanged |
| `t`: the copy identity as read (below `5N`) and `P`'s definition | `5N/2^192` over `L_W L_Q` | unchanged: the formulas have degree ≤ 2 in either width, so `E` is below `2N`, `P_v` below `3N`, `I` below `5N` |
| `ρ`: `W`'s fold `Σ_k eq(ρ⃗, k) a_k` | degree 15 | **degree 7** (`2^r − 1`, `r = 3`) |
| `ρ`: `Q`'s pushes' claim | degree 2 | unchanged |

`params/leanvm_rec_params.py` (`ROW = 8`): `W`'s fold 189.2 bits alone, 164.1 after version 1's lists (D16v 188.1,
163.0); the weakest round stays `t` (140.60 after the lists on version 1; **147.88 on leanPCS**, as before); **the
recursion stays at 139.61 bits** (π1-rec4's narrow batch the limit). Fewer fold values cost nothing: `W`'s claim
binds all `2^r` of them with `eq(ρ⃗, ·)` as before; they are 8 instead of 16 because the row is.

**The circuit** (what the Lean's `RecCircuit` would state for D8t; the layout argument of `SPEC-REC.md` §2.3 with
other row types). For a witness whose every pull is the push sent to it (the copy argument), by induction on the
rounds of each permutation:

1. A Θ row `(x, z)` of round `j` pulls at roles 0–4 the values `σ` sends there: round `j − 1`'s χ outputs
   `A_(j−1)[x, y, z]` (or the permutation's input), and at role 7 the push of the Χ row (or `d` unit) whose role-5
   formula is `c_5 + c_6`, whose cells are the pushes of the Θ rows `(x − 1, z)` (role 5) and `(x + 1, z − 1)` (role
   6), each `Σ_y` of that column's pulls: so role 7 holds `D_j[x][z] = C_j[x−1][z] + C_j[x+1][z−1]` exactly.
2. Its roles 0–4 push `c_y + c_7 = A_(j−1)[x, y, z] + D_j[x][z] = b`, which `σ` sends to the Χ row and cell of
   `ρπ(x, y, z)`; a Χ row's roles 0–4 push `c_x + c_(x+2) + c_(x+1) c_(x+2) + κ = χ + ι`. So round `j`'s outputs are
   Keccak's round function of its inputs, as polynomials over `K` (no bit assumption needed for the linear layers).
3. **Bits stay bits**: the inputs are free bits (`b = b²` self-loops), constants `0`, `1` (`κ`), or earlier outputs;
   sums of elements of `GF(2) ⊂ K` stay in `GF(2)` (characteristic 2) and so do their products, so every Keccak
   value is a bit and `c_x + c_(x+2) + c_(x+1) c_(x+2) = c_x ⊕ (¬c_(x+1) ∧ c_(x+2))`.
4. What no formula reads constrains nothing and is never needed: Θ roles 5 and 6 pull free ends (junk, unread), Θ
   role 7 and Χ role 6 push a constant or junk (their pulls are read), Χ role 7 is a forward self-loop no formula
   reads, and the last round's pushes to planes not made end at free ends. The layout's invariant (`Builder::finish`:
   every placed cell is read by its row, nothing live reads an unplaced cell) and the audit (`circuit_audit.rs`:
   every value a function of bits and free cycles, by an acyclic graph of slots) check it on the real circuits.

Every formula has degree ≤ 2 and coefficients 1 (the witness plan's bit programs check the latter).

## 4. What was not done, and next

- **Rows of 4** (4 fold values instead of 8: −96 B, −6,144 gas at the floor, the floor still binding): a χ row
  needs `b_x … b_(x+2)` in one row and a θ column its five `A`, so rows of 4 bring back forwards and partial sums. A
  sketch (estimate, not built): χ outputs two a row (`b_0 … b_3 → χ_0, χ_1`; `b_2, b_3, b_4, b_0 → χ_2, χ_3`;
  `b_4, b_0, b_1 → χ_4`), 12 positions for 5 bits; θ as two partial-sum rows and two `b` rows a column (`A_0, A_1, A_2,
  D → b_0, b_1, b_2` and `D` forwarded; `A_3, A_4, D → b_3, b_4`) plus a D unit, about 18 positions for 5 bits: about
  6 positions a state bit and round against D8t's 3.2 and the 3.43 that `2^24` leaves. So `N = 2^25` (about 29M of
  33.5M): π2's proof and openings and `Q`'s stack (`2^29` words) doubled, about +1.5 s on AVX-512 and +3 s on AVX2,
  π2's memory doubled. Not built: −11% gas at that prover cost was left as a decision.
- **Execution** no longer matters while the floor binds by 10K: the aligned regions (fable-ideas §5) are moot.
- **Composes with LC-VP** (`rlcvp.md`, π2's copy argument: `s` and one claim on `Q` fewer): its change is in the PIOP,
  D8t's in the circuit; together `64 · (377 + 241) + 11,000 = 50,552` (estimate; built as π2v8, measured 50,552).
- The free room (`2^24 − 15,967,064 = 810,152` positions at 128 signatures, 553,768 at 400) could hold more
  signatures (π1-rec4 at about 600 is an estimate to count) or π1's main line (it fits now).

## 5. With night-opt's frame scan (`79fc9323`, later reverted)

Both contracts found the PCS frame by a scan (no index byte). D8t with it, measured (h6, `real_end_to_end`):
**400 B of calldata, 22,594 execution, 55,584 gas** at 128 signatures (standard 45,478); 400 signatures: 23,187
execution, 55,584; `F`'s claim dropped: 664 B, 72,480. Code 10,116 B (10,398 B at 400). π2's proof bytes are
unchanged by the merge (stream `ed55d63f…`, openings `ed0b305f…`); the code pin is `853150ff…`.
