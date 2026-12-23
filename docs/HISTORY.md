# History

Superseded protocols and figures, by line and commit, newest first within each. The current ones are in
[`../AGENTS.md`](../AGENTS.md), "Numbers", and the design documents ([`README.md`](README.md)). The documents as they
were before this file was written (the per-round `PERF_*.md`, `EIP_CLAIMS.md`, `HIDING.md`, `SPEC-POINTS.md`,
`SPEC-FLOCK.md`, `flock/KECCAK.md`) are in git at `bbb0255c`; they hold every A/B table and per-phase timing that is
only summed up here.

Gas is without the 21,000 base; "frame transaction" is EIP-8141 under EIP-7976's floor without the per-frame costs;
"with the frame" adds the frame of PCS claims (`1 + 32` B a claim on PCS claim version 1, `1 + 40` on leanPCS) and
`pcs_gas` (5,000 + 1,000 a claim).
Since 2026-12-19 the contracts are PIOP contracts of leanPCS proof frames
([`night/eipfaithful.md`](night/eipfaithful.md)): everything below in a frame of PCS claims is history.

## Membership

| | hidden layouts | `f96a7938` (six claims; `formal/` proved it before the port) | `866ba889` (four claims) | `pcs-quotient-kc3` (three claims; superseded by v5z, 2026-12-17; `formal/` proves it) | v5z on PCS claim version 1 (2026-12-17 to 2026-12-18; [`membership/V5Z.md`](membership/V5Z.md); `formal/` proves it) | v5z on leanPCS (2026-12-18 to 2026-12-19; [`membership/V5Z160.md`](membership/V5Z160.md); superseded by v5c) |
|---|---|---|---|---|---|---|
| commitments | 2 (`2^25`, `2^28`) + index | 4 (`W` `2^25`, `H` `2^27`, `Q` `2^28`, `G` `2^25`) + index | 2 (`W` `2^24`, `T` `2^28`) + index | 2 (`W` `2^24`, `T` `2^28`) + index | 2 (`W` `2^26` masked, `T` `2^28` kernel layout) + index | 2 (`W` `2^26` masked, `T` `2^28` kernel layout, `T`'s sparse masks at `2^12`) + index; 40-byte roots |
| claims | 4, in 3 declared (claims on a layout) | 6 | 4 (W, wiring, copy and sum on `T`) | 3 (W, wiring, copy on `T`) | 3 (W, wiring, copy on `T`) | 3 |
| calldata | 253 B | 461 B (selector `0xde12c640`) | 301 B | 273 B (no selector) | 321 B | 337 B (3 zero) |
| frame of PCS claims | | 193 B | 129 B | 97 B | 97 B | 121 B (`1 + 40` B a claim) |
| execution | 14,831 | 18,899 | 16,414 | 15,753 | 15,580 | 16,305 |
| standard price | | 40,315 | 32,270 | 29,625 (29,649 before the slack words: the measured proof's zero bytes) | 30,220 | 31,597 |
| transaction (EIP-8141, `pcs_gas` in the floor) | 30,400 (with `PCS_OPEN`) | 52,856 (`64 · (461 + 193) + 11,000`) | 36,520 | 31,680 | 34,752 | 37,312 |
| code / deployment | | 6,667 B / 1,536,984 gas | 5,304 B / 1,242,838 gas | 4,866 B / 1,149,640 gas | 4,832 B / 1,142,221 gas | 4,977 B / 1,173,668 gas |
| prover | 1.7–2.2 s (M4 Max) | 2.8 s M4 Max (reduction 1.71, openings 1.08), 8.6 GiB; 2.29 s on 8 threads (1.49, 0.79); 0.91 s on 64 | 1.23 s on 8 threads (0.60, 0.62), 6.0 GiB; 0.63 s on 64 | 1.01 s on 8 threads | 1.01 s on 8 threads (0.66, 0.34), 11.0 GiB; 1.82 s on 4; then 0.995 s on an EPYC 9355P (0.56, 0.42), 3.98 GiB | 1.08 s on 8 threads of an EPYC 9355P (0.58, 0.49), 4.34 GiB |
| openings' sizes | | 291 / 278 / 313 / 335 / 288 / 311 KiB | 279 / 279 / 335 / 335 KiB | 278 / 276 / 336 KiB | 301.9 / 277.6 / 334.9 KiB (`W`, index, `T`) | 424.0 / 386.7 / 474.5 KiB |
| soundness as `Q/ε` | | 125.4 bits (proved) | 126.0 bits | 126.4 bits | 126 bits (proved, `ksBound5_le`) | about 126 bits (the PIOP's; `formal/` not yet adapted) |

### The night of 2026-12-19 (`night-opt`): v5z → v5c

Design notes in [`night/`](night/); the current figures in [`../AGENTS.md`](../AGENTS.md), "Numbers".

| step | calldata | gas (with the frame and the PCS gas) | what |
|---|---:|---:|---|
| v5z on leanPCS (base, `4689893f`) | 337 B | 37,312 | four row values `X, C, Y, V` revealed |
| **v5c** (`6becb659`, [`night/mgas.md`](night/mgas.md)) | 313 B | 35,776 | the copy slot shifted, three row values `X, C, V + Y`, the witness claim on a conic; transcript `membership-v5c`; the prover unchanged |
| the frame scan (`59a4563c`, [`night/fscan.md`](night/fscan.md)), **reverted** | 312 B | 35,712 | no frame-index byte: the contract read the transaction's first frame of PCS claims, so one transaction could carry one proof only; reverted in `415be543`, which also checks the frame's exact length (`FRAMEDATALOAD` pads with zeros: a frame cut inside its last payload, or with trailing bytes, had passed) |
| v5c with the index byte and the length check (`415be543`) | 313 B | 35,776 | the deployed contract (4,912 B) |

The prover's night, every proof unchanged but where the masks' distribution changed: the pruned masks
([`night/mmask.md`](night/mmask.md): `W` 42 lanes of 64, `T` 35; −5 to −7% on AVX2), trees without their leaf digests
and freed memory returned ([`night/mprov.md`](night/mprov.md): AVX2 2.32 → 2.14 s, peak below 4 GiB), the `b`
correction on `q`'s values ([`night/mtsplit.md`](night/mtsplit.md) §4: peak 3.56 → 3.18 GiB), trimmed Merkle trees
and `crates/prover_alloc` ([`night/mmem2.md`](night/mmem2.md): 3.10 → 2.82 GiB). Not taken: halving `T`
([`night/mtsplit.md`](night/mtsplit.md): every direction costs gas or a new theorem), XOR nets in the copy argument
([`night/mxor.md`](night/mxor.md): no XOR relation from a function `σ`; the corrected form does not fit `2^21` rows
cheaply), the full domain with the conic (34,240 gas, `T` at `2^29`: [`night/mgas.md`](night/mgas.md) §4.5).

### After the night (2026-12-19): the list hash, then the proof frame

| step | bytes | gas | what |
|---|---:|---:|---|
| the list hash (`e4f5264f`, [`night/listhash.md`](night/listhash.md)) | 313 calldata + 41 frame | 27,656 | one frame payload, `K320` of the three claims' encodings concatenated; the PCS gas a flat 5,000 (execution 16,089, standard 26,729; 4,812 B of code, 1,138,067 gas to deploy) |
| v5d, a proof frame with a 20-byte key (`bccfcc33`, [`night/eipfaithful.md`](night/eipfaithful.md)) | 374 | 28,936 | the PIOP contract of a leanPCS proof frame: no frame reads, no storage, `pcs_statement` returned; transcript `membership-v5d` |
| v5d with a 32-byte key (`e04670af`) | 386 | 29,704 | the key the address and an empty `piop_key` (12 zero bytes); current |

At `f96a7938`, checking the claims declared cost 61 gas once (the frame's mode and scheme) and 43 a claim beyond its
`KECCAK256` (not re-measured; [`PCS_CLAIM.md`](PCS_CLAIM.md) gives the per-claim gas now).

### v5z on PCS claim version 1 (2026-12-17 to 2026-12-18)

v5z as first deployed, on leanVM `c445e3d5`'s WHIR (128 bits, Keccak-256 trees, 32-byte roots, 321 B of calldata,
`T`'s sparse masks at `2^11`); moved to leanPCS on 2026-12-18 ([`membership/V5Z160.md`](membership/V5Z160.md)),
its algebra, claims and layouts unchanged. `formal/`'s v5z theorems are stated for it. The designs it came from stay
as history: [`membership/V3.md`](membership/V3.md), [`membership/V5.md`](membership/V5.md) (its prototype
`examples/v5_timing.rs` is removed) and the Lean port's plan [`LEAN_V5Z_PLAN.md`](LEAN_V5Z_PLAN.md).

### Membership `pcs-quotient-kc3` (superseded by v5z, 2026-12-17)

The protocol deployed before v5z (to 2026-12-17): three one-point claims on `W` (`2^24`), `T`
(`2^28`) and the circuit's commitment, zero knowledge **only over a zero-knowledge PCS** (the EIP's ZK-WHIR; the
deployed plain WHIR openings were not zero knowledge). Its design document stays at
[`membership/PROTOCOL.md`](membership/PROTOCOL.md) (v5z keeps its statement, circuit, claims' form and integration
notes); its Rust (`quotient::protocol`, its contract, its bench) is removed, and v5z
([`membership/V5Z.md`](membership/V5Z.md)) replaces it: zero knowledge over plain WHIR by masked layouts and padding
rows, two more revealed elements (+3,072 gas), the same prover time. Its Lean end theorems (`Soundness`,
`E2ECompleteness`, `ZK`, `Evm`, `PcsQuotient`) stay in `formal/` and build; its differential runners now run on the
frozen vectors last written by its Rust.

### Membership at f96a7938

The protocol `formal/` proved before the port (formerly `docs/membership/EIP_CLAIMS.md`): the first fit to the EIP's claims, one
point a claim, each a plain point evaluation of the whole committed multilinear. `m = log_rows + 2` (24 at `2^22`
rows):

| commitment | variables | data | claims |
|---|---|---|---|
| `W`, the witness (row polynomials, then their masks) | `m + 1` | `2^m + 16` | 1 |
| the wiring (public; root and out-of-domain answer in storage) | `m` | `2^m` | 1 |
| `H`: `h`'s limbs, with their blinding | `m + 3` | `3 (2^m + 8)` | 2 (the quotient point, the sum point) |
| `Q`: the copy quotient's limbs, `4·2^m` coefficients each | `m + 4` | `12·2^m` | 1 |
| `G`: the gate quotient | `m + 1` | `≈ 1.75·2^m` | 1 |

The quotient table `T` had `m + 6` variables (a coefficient, then a chunk's digit, kind (`h`, `q`, gate) and limb,
two bits each), over WHIR's `2^28` words, so it was committed as three subcubes of its nonzero chunks: `H` (kind `h`,
digit's high bit 0), `Q` (kind `q`), `G` (kind gate, limb 0, digit's high bit 0). A claim on `T` at `P` was
`w_H(P) H(P_H) + w_Q(P) Q(P_Q) + w_G(P) G(P_G)` (`protocol::quotient_parts`); the proof carried `Q`'s and `G`'s values
after `ρ`, the verifier derived `H`'s. Every commitment's out-of-domain answer was absorbed right after its root.
Further: the gate `V + X + C + Y C` (roles before the swap), `a_0..a_3` all revealed and batched by `ρ`; the public
bits in `h`'s sum through a `γ`-weighted indicator of 2,048 cells, so the copy quotient had four digits and the gates
their own quotient `G`; masks (multiples of `X_n`, the witness of degree `n + 15`) with random rows; `h` blinded by
eight coefficients a limb; seven revealed scalars past the roots. Zero knowledge: three groups of revealed scalars,
two affine and of full rank, the third not affine (the masks of `X` and `V` meeting in `G` through `Y·C`) and measured
over `GF(2)` (`hiding::group_a_*`, since removed), not argued.

**Before it, the hidden layouts**: claims on a layout with a gadget made the openings hide, checked by a `PCS_OPEN`
precompile; the EIP's format has no claims on a layout. `formal/`'s F3 (`QuotientSecurity/Hiding`, `formal/QuotientZk`)
went with them.

### Membership at 866ba889

From `f96a7938` (52,856 → 36,520 gas): the public values as eight pinned `K`-words by Horner rows and eleven anchors
(`γ` gone); no masks, 16 random rows of free cells; `h` blinded by two coefficients a limb; one quotient
`q = (h d d' + d + d') / Z + μ g`; one table `T` (`m + 4` variables) read by two claims, copy and sum (`h`'s top
coefficient, zero). The pole condition became structural here (anchors `(0, 1, 1)`, `(0, 3, 3)`; `Index::new`
asserts it): before, zero-knowledge rows carried soundness. ZK ranks 15 of 15 and 3 of 3. To now (36,520 → 31,680):
the sum's claim replaced by `T`'s layout (`x h` through `ζ = Z x`, −3,048), the gate's roles swapped so one witness
claim on a conic binds three row values (−1,536), no selector (−256).

## leanVM

| | before the PCS claims (π2v2, `PCS_OPEN`) | `f96a7938` (`formal/` stated it before the port) | `866ba889` | `bbb0255c` (π2v3) | π2v4 on PCS claim version 1 (to 2026-12-18; `formal/` states it) | π2v4's PIOP on leanPCS, π2v5 (2026-12-18 to 2026-12-19; [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md); superseded by π2v8) |
|---|---:|---:|---:|---:|---:|---:|
| inner proof | π1-rec3 | π1-rec3 | π1-rec3 | π1-rec4 | π1-rec4 | π1-rec4 |
| π1's claims | encoded by the contract | encoded by the contract (24-byte challenges, selector) | `C1`'s hashed in π2's circuit (20-byte challenges, no selector) | all three hashed | all three hashed | all three hashed, into `K320` payloads |
| π2's claims | | 5 | 5 | 5 (`W`, setup, `Q`'s identity, pushes, sum) | 4 (`W`, setup, `Q`'s identity, pushes) | 4 |
| calldata | 1,004 B (59 zero) | 1,101 B (61 zero) | 941 B (8 zero) | 577 B (4 zero) | 577 B (4 zero) | 593 B (2 zero) |
| execution | 27,641 | 32,794 (33,740 at 400) | 37,406 | 31,524 (35,761 at 400) | 31,212 (35,452 at 400) | 34,345 (42,605 at 400) |
| standard / floor | 42,997 (EIP-7623) / 64,256 | 49,678 / 70,464 | 52,366 / 60,224 | 40,708 / 36,928 | 40,396 / 36,928 | 43,809 / 37,952 |
| with the frame | | 99,912 | 89,672 (90,952 at 400) | 66,376 | 63,328 | 67,936 (68,481 at 400) |
| contract | 13,219 B | 13.2 KB | 17,185 B, 205 selector pairs | 14,513 B, 176 pairs | 14,328 B, 176 pairs | 15,539 B, 197 pairs |
| π2's positions of `2^24` | 15,668,416 (93.4%) | | 16,482,912 (98.2%) | 16,413,312 (97.8%) | 16,413,312 (97.8%) | 16,450,528 (98.1%) |
| prover | 2.06 s M4 Max; 0.59 s on 64 threads | 3.7 s M4 Max (π1-rec3 1.41, π2 0.95, openings 1.25), 14.3 GB; 2.82 s on 8 threads | 2.62 s on 8 threads | 2.52 s on 8 threads | 2.29 s on 8 threads (π2's openings 0.73 → 0.51 s) | 2.41 s on 8 threads of an EPYC 9355P (2.38 s on version 1, interleaved) |

The `866ba889` round, step by step from `f96a7938`: narrow challenges as 20 bytes (`Read::Narrow`, −56 B, 96,328),
no selector (−4 B, 96,072), `C1`'s claim hashed (`HASHED_CLAIMS = [0]`, −100 B, 89,672). Then (`perf2/leanvm-gas`,
−23,296 gas): π1-rec4, D16v's trimmed last rounds, all three claims hashed; the three hashes needed 17,972,736
positions (107.1%) with `866ba889`'s transcript, 16,664,192 with π1-rec4, 16,413,312 with the trimmed rounds.

π2v4 on PCS claim version 1 → leanPCS (2026-12-18, [`leanvm/rec/LEANPCS.md`](leanvm/rec/LEANPCS.md)): transcript
`leanvm-rec-pi2v4` → `leanvm-rec-pi2v5`, IV tag `leanvm-rec-iv-v3` → `v4`; π1-rec4 106 → 107 Keccak-f (9,280 → 9,296 B
of stream); π1's claims hashed into `K320` payloads in π2's circuit (D16v's `k4` rows, 130,944 → 128,000 positions a
Keccak-f; 176 → 197 selector pairs); π2's contract 14,328 B (16,287 at 400) → 15,539 B (19,319 at 400); the prover 2.29 s,
15.6 GB on an AMD EPYC 9355P (2026-11-11) → 2.41 s, 15.8 GB on a second one; soundness as `Q/ε` 127.86 → 139.61 bits
(modelled). π1's main
line alone: 8,065 B, 231,489 execution → 8,081 B, 232,243.

π2v3 → π2v4 (`perf3/leanvm-claims`, −3,048 gas): `Q`'s sum claim (`h`'s top coefficient at `(1^m, 0, 0, y_0, y_1)`)
replaced by `Q`'s layout (`H = x h` in one slot, `q`'s digits on the slot bits' anti-diagonal, the fourth slot read
through `x² Z_V³`; `PI2.md` §7), one Q opening fewer. π2v3's slots: `h` at `(0, 0)`, its second digit (zero) at `(1,
0)`, `q`'s digits at `(0, 1)`, `(1, 1)`; `S` (zero) at limb code 3's `(0, 0)`, `P` at `(1, 0)`, `q_P` at `(0, 1)`,
`(1, 1)`; the identity's claim at the digit ratio `w_m` and kind ratio `ρ' = w_m / (c_h + w_m)`, the pushes' at
`(u, ρ, 1, 1)` (degree 1 in `ρ`); its empty slots argued at `4N/|E|` (`t`: 140.9 bits). Examined and not possible in
this PIOP: one claim for `Q`'s identity and pushes, fewer values at `t` (`PI2.md` §9).

### The night of 2026-12-19 (`night-opt`): π2v5 → π2v8

π1 (π1-rec4, its format and claims) fixed; only π2 changed. 128 signatures, with the frame and the PCS gas; design
notes in [`night/`](night/), the current figures in [`../AGENTS.md`](../AGENTS.md), "Numbers".

| step | calldata | claims | gas | what |
|---|---:|---:|---:|---|
| π2v5 on D16v (base, `4689893f`) | 593 B | 7 | 67,936 | rows of 16, `P` committed in `Q`, two claims on `Q` |
| π2v6 (`rgas`, branch `night-pi2v6`), **not taken** | 569 B | 6 | 62,840 | `P` dropped, `q` below `4N` in four digits, `Q` of 32 slots (`2^29` words), one claim on `Q`, no `s`: −5,096 gas for about +20% prover time; π2v7 got the one claim without growing `Q` |
| the frame scan (`59a4563c`), **reverted** | 592 B | 7 | 67,872 | as for membership above ([`night/fscan.md`](night/fscan.md)) |
| D8t on π2v5 (`rd8t`, `dd75b72d`; with the scan) | 400 B | 7 | 55,584 | Keccak-f in rows of 8 ([`night/rd8t.md`](night/rd8t.md)): 8 fold values instead of 16, 110 selector pairs instead of 197; transcript `leanvm-rec-pi2d8` |
| π2v7 on D16v (`rlcvp`, `f44a9425`) | 593 B | 6 | 64,376 | the linear copy argument with virtual pushes ([`night/rlcvp.md`](night/rlcvp.md)): no `P`, `q_P`, `β`, `T`, `Φ`, one claim on `Q`; `σ(t)`, `κ(t)` sent; the pipeline −0.97 s on AVX2 |
| π2v7 on D8t (with the scan, `a25124a2`) | 400 B | 6 | 52,024 | transcript `leanvm-rec-pi2v7` |
| π2v8 (`rgas2`, `1d9af007`; with the scan) | 376 B | 6 | 50,488 | no setup constant: ι by a cell, ones a region's constant formula, `K` constants packed from ones; the setup `σ` alone (`2^24` words), `κ(t)` gone ([`night/rgas2.md`](night/rgas2.md)) |
| π2v8 with the index byte and the length check (`415be543`) | 377 B | 6 | 50,552 | the deployed contract (9,936 B; D16v's code removed in `7e8fd964`) |

After the night (128 signatures; the same at 400):

| step | bytes | claims | gas | what |
|---|---:|---:|---:|---|
| π2v9, the list hash (`e4f5264f`, [`night/listhash.md`](night/listhash.md)) | 377 calldata + 82 frames | 6 | 34,376 | π1's three claims hashed in π2's circuit as one list (frame `i`), π2's three the list of frame `i + 1`; execution 19,416, standard 31,724; 8,624 B of code (8,764 at 400); 93.3% of `2^24` (94.9% at 400) |
| π2v10, a proof frame with a 20-byte key (`bccfcc33`, [`night/eipfaithful.md`](night/eipfaithful.md) §7) | 558 | 6 | 40,712 | each of π1's claims hashed with its tag (`h40`) in π2's circuit, the hashes in the transcript, `pcs_statement` returned; transcript `leanvm-rec-pi2v10` |
| π2v10 with a 32-byte key (`e04670af`) | 570 | 6 | 41,480 | current |

The contract's execution by phase (128 signatures): π2v8 on D8t (21,932): indicators 5,450 + 895, push formulas
5,093, claims written, hashed and checked 3,457, identity and claims 2,199, inversion 1,208, digits 861, fold 849,
transcript 712, calldata reads 638, ports 544, entry 26 (9,936 B, 119 selector pairs, 131 formula terms, 21 products).
π2v4 on version 1 (31,212): indicators 8,812 + 913, push formulas 8,558, claims 3,422, identity and claims 2,897, fold
2,336, inversion 1,208, digits 832, transcript 797, calldata reads 776, ports 512, setup 123, entry 26. π2v5 at 400
signatures: 52,021 standard, 68,481 with the frame (305 selector pairs, the standard binding).

The prover's night, the same proofs: the pipeline's low-memory mode (`Memory::Low`: `Q` in parts and on sub-cosets,
codewords not kept, trimmed trees, the big-buffer arena, now `crates/prover_alloc`), from 15.8 GB toward 4 GiB resident
([`night/rprov.md`](night/rprov.md), [`night/rmem2.md`](night/rmem2.md)), and AVX2 + GFNI kernels for Flock and
π2's arithmetic ([`night/rtime.md`](night/rtime.md)). Rejected on the way (each with its reason in the notes): rows of 4
(`N = 2^25`), a succinct setup, one root for `W` and `Q`, verifying one of π1's openings in π2's circuit
([`night/rgas2.md`](night/rgas2.md) §5). The night's first-principles surveys: [`night/ideas.md`](night/ideas.md),
[`night/fable-ideas.md`](night/fable-ideas.md).

### Benchmark 2.b: S32 with the fold values (2026-12-22 to 2026-12-23)

S32 ([`night/s32gas.md`](night/s32gas.md)) sent the row's 32 fold values and `σ(t)` at `t`: 1,146 B (transcript
1,040), PIOP 49,139 at 8 signatures (49,371 at 128), standard 74,703, paid **78,344** (the floor), 22,718 B of code,
three claims for π2 (six in the statement); prover 1.167 s on the Core Ultra, 1.476 s on the Ryzen, 1.87–1.88 GB.
Phones (`PHONES.md` at `0a4af615`, the proof plus its aggregation): Galaxy S25 4.6 s, A56 13.9 s, S21 14.2 s, iPhone 13
14.4 s, Pixel 3a 48.6 s, A15 5G 48.2 s, A14 5G 46.3 s. Replaced by the sumcheck fold ([`night/s32diet.md`](night/s32diet.md):
906 B, 62,984 gas).

### π1

- **π1-rec3 → π1-rec4** (2026-11-11): π1-rec3 drew every challenge by its own Keccak-256 call (70 calls, 116
  Keccak-f, 9,280 B of stream); π1-rec4 draws the challenges no message separates from one Keccak-f (60 calls, 106
  Keccak-f, the same 9,280 B), at the same 128.79 bits. π1-rec3 stays in the code (the Lean states it; its vectors and
  contract remain). Earlier shapes: π1-rec (`FsShape::Rec`: `α` and the zerocheck's eq point as powers), π1-rec2
  (narrow batch challenges), π1-rec3 (the batch two variables a round: 14 challenges instead of 27; π1's claims 408 B
  of calldata instead of 720, 744 at 400 signatures).
- **π1 alone as a contract with `PCS_OPEN`** (claims on layouts; `c` the price of a claim): 7,828 B / 222,928 at 32
  signatures, 8,020 B / 230,985 (358,957 transaction at `c = 0`) at 128, 8,116 B / 236,976 at 400; 1,000 signatures
  (infeasible, `C1` over `2^28`) 8,308 B / 247,340. A linker (since removed) cut the 400-signature contract into four
  EIP-170 contracts (252,591 execution).
- **π1's prover** before the 8-thread figures: M4 Max, π1-rec3 at 128 signatures 2.72 s cold (6.75 GB), 3.65 s warm;
  the main line at 400 signatures 6.61 → 4.69 s with the round-1 table kernel (14.4 GB); EPYC 9355P on 64 threads 0.94
  → 0.40 s (2026-11-09). leanVM `9d50c92a3`'s own prover: 0.28 s on the Mac at 128 signatures, 0.19 s on the EPYC.
- **Opening versions.** Version 2 (the layout openings) and version 3 (the recursion's WHIR ladder: deeper levels at
  rates `1/4, 1/8, …`, about half the opening time of version 1, proofs about 27% longer) were removed with the PCS
  claims, whose one version is leanVM's ladder.

### π2

- **π2v2 with `PCS_OPEN`**: claims checked by a precompile, encoded as `root word, layout word, k, k × (point, value)`;
  π2's three stacks opened once each (the claims on one commitment in one opening). 21 blocks, 133 selector pairs at
  128 signatures; the one-digit greedy block padding gave 70 blocks and 429 pairs before the look-ahead `pad_counts`.
  The prover on 64 threads: prove 0.196 s, open 0.104 s (0.048 s at version 3), pipeline 0.69 s (0.59 s at version 3).
- **π2v1** (transcript `leanvm-rec-pi2v1`, up to commit `0c6fcf3`, opening version 2): the ports' fingerprints pushed
  to outside tags inside the copy argument, `P` kept inside `d_push` (identity below `5N`, `q` below `4N`), `Q` of
  `15N` words (`m + 5` variables), no `s`; 980 B, 28,325 execution, 128.93 bits as π2v2. π2v1 → π2v2: prove 0.321 →
  0.255 s, peak 8.5 → 7.3 GB, 24 B more calldata, 684 less execution.
- **D32v** (rows of 32, 51,200 positions a Keccak-f): implemented, then removed; 1,388 B and 51,940 execution on the
  real 128-signature π1-rec3 before the PCS claims.

## Provers

All on the AMD EPYC 9355P unless said otherwise; every speedup kept the proofs byte for byte
([`PERF_PROVER.md`](PERF_PROVER.md)).

| branch (base) | membership | leanVM pipeline |
|---|---|---|
| `perf/membership-prover`, `perf/leanvm-prover` (`f96a7938`) | 0.91 → 0.53 s on 64 threads, 1.34 → 0.81 s on 16, M4 Max 2.74 → 2.19 s; peak 8.71 → 6.83 GiB | 0.91 → 0.85 s on 64, 1.55 → 1.40 s on 16, M4 Max 3.7 → 3.29 s |
| `perf/provers-combined` | 0.52 s (64), 0.83 s (16) | 0.84 s (64), 1.41 s (16) |
| `perf2/provers` (`866ba889`, 8 threads) | 1.235 → 1.158 s (four claims) | 2.629 → 2.511 s, peak 15.05 → 15.59 GB |
| `perf2/provers-main` (`fd525b68`, 8 threads) | 1.033 → 1.006 s | 2.617 → 2.501 s |

The night of 2026-12-19 and one WHIR prover (8 cores, medians of 5 interleaved; [`night/final-bench.md`](night/final-bench.md),
[`night/nowhir.md`](night/nowhir.md)): membership 2.313 s on an Intel Core Ultra 7 265 (AVX2) before the night, 2.078 s
after it with
`crates/whir`, 2.148 s with `lean_pcs_prover`; on the EPYC 1.041, 1.073, 1.085 s; peak 4.34, 2.39, 2.42 GiB. The
recursion's
pipeline on the Core Ultra: 4.879, 3.888, 3.915 s (fast mode 3.423, 3.438 s); on the EPYC: 2.289, 2.037, 2.007 s (fast
1.815,
1.790 s); resident 15.8, 4.10, 3.98 GB.

`lean_pcs_prover` before leanVM's L13–L18 (2026-12-19): as fast but heavier, so `crates/whir` stayed until `nowhir`.
At leanVM `5b22238c` (EPYC, ours → `lean_pcs_prover`): membership 1.042 s, 4.34 GiB → 1.131 s, 10.01 GiB; pipeline
2.291 s, 15.79 GB → 2.485 s, 20.04 GB. At `10e6fd15` (Core Ultra, AVX2, `3ada4189` → the port): membership 2.080 → 2.068
s,
peak 2.39 → 4.42 GiB; pipeline (low memory) 4.060 → 3.955 s, 4.01 → 4.76 GB.

Before the PCS claims the pipeline took 2.06 s on the M4 Max and 0.59 s on 64 threads; π2 on the M4 Max before the
prover's optimisations, 4.4 s + 1.7 s openings and 3.8 s of witness, 9.8 GB.

## Removed lines

- **SLH-DSA proof of concept** (`crates/slh_dsa`, `SPEC-FAST.md` in git): the Keccak-f Flock block and its structured
  terminal were designed for it (milestones M1, M3; the lane circuits of its §4.3, kept in
  `crates/membership/quotient/src/circuit.rs` and used by nothing else, were removed later). Its §4.5 linked the block's ports to a membership-style witness by a quotient `Q_link`; the Keccak VM
  uses `Q_W`'s copy identities instead.
- **The BLAKE2s VM** (leanVM `42422001`'s BLAKE2s block and π1 over it): removed from the Rust and from `formal/`
  (`Lv42`, `UniStatement` keep comments of that era). `formal/README.upstream.md` (deleted) was leanVM's
  `formal/quotient` README for the upstream full-adder circuit, `QuotientSecurity`'s starting point.
- **PCS claim version 1** (removed 2026-12-18, once both lines ran on leanPCS): leanVM `c445e3d5`'s WHIR at 128 bits
  (its Johnson/OOD profile, `config_for_rate`; rate `1/2`, 224 / 224 / 225 first-level queries at `n = 24 / 26 / 28`,
  17-bit query grinds, no fold grinds), Keccak-256 trees and 32-byte roots; claims `1 ‖ n ‖ root (32) ‖ ood ‖ point ‖
  value` (`82 + 24 n` B, `15 ≤ n ≤ 28`), the frame payload `keccak256(claim)` (32 B; `evm_link::Item::DeclaredClaim`,
  531 gas a claim at `n = 24`, 597 at 28); the opening seeded by the IV `keccak256(claim)` and a zero public digest,
  the root re-sent as its first two scalars, `λ` first (`ood + λ value`); proofs a scalar stream and pruned Merkle
  paths, checked by the vendored `c445e3d5` `verifier`. `formal/WhirBridge` states and proves it; its Lean vectors'
  writers (`pcs_claim`'s `examples/lean_vector.rs`, `quotient`'s `tests/whir_bridge_vector.rs` and
  `tests/whir_large_params.rs`) went with it. The vendored `verifier`, `fiat_shamir` and `bench` (but its allocator)
  went too, replaced by leanVM `acec1409`'s (`crates/vendor/README.md`). In git before `42569318`.
- **The frame of PCS claims** (to 2026-12-19): a dependency frame of scheme `PCS_SCHEME` whose payload the contract
  read with `FRAMEPARAM` and `FRAMEDATALOAD`, the frame's index the calldata's last byte, its exact length checked
  ([`night/fscan.md`](night/fscan.md)), one payload a claim and, from the list hash, one a frame. Replaced by the proof
  frame ([`night/eipfaithful.md`](night/eipfaithful.md)); its machinery in `evm_link` (`Item::DeclaredLeanClaims`,
  `declared_lean_claims`, `pcs_frame_check`) outlived its last contract until it was removed on 2026-12-21.
- **`crates/whir`** (removed 2026-12-19, [`night/nowhir.md`](night/nowhir.md)): this repository's WHIR prover, from
  leanVM `c445e3d5`'s `pcs`, with low-memory paths, lane tensors and trimmed trees; every commitment and opening is
  `lean_pcs_prover`'s since. leanVM's crates were git dependencies until 2026-12-20, then vendored in `crates/upstream`.
- **`MAX_PCS_CLAIMS_PER_STATEMENT = 256`**, the EIP draft's first value, until 2026-12-21: now 16.
- **`formal/Compose`'s layout-opening statements** and `Completeness`'s own end theorems stay built, superseded for the
  end theorems by `SoundPcs.knowledgeSoundness_deployed_pcs_of` and `EndToEnd`.

## Old document names

Lean comments (not edited) and some committed vectors' headers cite the documents by their names at `f96a7938`:

| old | now |
|---|---|
| `docs/membership/HIDING.md` | [`membership/PROTOCOL.md`](membership/PROTOCOL.md), "Zero knowledge" (of the current protocol; `f96a7938`'s: above) |
| `docs/membership/EIP_CLAIMS.md` | "Membership at f96a7938", above |
| `docs/membership/PERF_GAS.md`, `PERF_GAS2.md` | [`membership/PROTOCOL.md`](membership/PROTOCOL.md), [`LEAN_PORT.md`](LEAN_PORT.md) |
| `docs/leanvm/univariate/SPEC-FLOCK.md`, `docs/leanvm/flock/KECCAK.md` (§4.2, §4.5, M1, M3) | [`leanvm/univariate/FLOCK.md`](leanvm/univariate/FLOCK.md) ("The block", "The ports", "The structured terminal") |
| `docs/leanvm/rec/SPEC-POINTS.md` (§2.4, §6) | [`leanvm/univariate/SPEC.md`](leanvm/univariate/SPEC.md) §14 (§14.3); [`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md) §12 item 8 |
| `docs/leanvm/rec/PERF_GAS.md`, `PERF_GAS2.md` | [`leanvm/rec/SPEC-REC.md`](leanvm/rec/SPEC-REC.md) (§2.4.1, §2.4.5, §2.4.6, §5, §12); π1-rec4: [`leanvm/univariate/SPEC.md`](leanvm/univariate/SPEC.md) §14.4 |
| `docs/membership/PERF_PROVER.md`, `docs/PERF_PROVER2.md`, `docs/leanvm/rec/PERF_PROVER.md` | [`PERF_PROVER.md`](PERF_PROVER.md) |
