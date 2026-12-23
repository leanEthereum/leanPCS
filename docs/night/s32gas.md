<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `s32gas`: gas for the recursion's prover time (S32, π2's circuit in rows of 32)

**Since 2026-12-23, benchmark 2.b is S32 with the sumcheck fold** ([`s32diet.md`](s32diet.md): 906 B, 62,984 gas);
the figures below are S32's with the fold values, as it was until then.

Base: `zk-with-basic-WHIR` `1fcbc258` (π2v10 on D8t, 41,480 gas). Goal: the recursion's end-to-end prover at 8
signatures fast on phones, paying up to 100,000 gas for the proof frame. **S32 is an option, not the default**
(`PI2_ROWS=32` in the tests and `bench.sh`'s benchmark 2.b; `compile::pi2(…, S32_LOG_WIDTH)`); D8t's proofs, contract
and gas are byte-identical (pinned). Ported from the fast-recursion line (π2f1 on S32, 2026-12-19, where it cost
96,608 gas in the frame-of-claims model and was over that night's 75K cap), onto π2v10's PIOP and proof frame.

## 0. Result

| | D8t (deployed) | **S32** |
|---|---:|---:|
| π2's circuit at 8 signatures (π1's three claims hashed) | 14,771,440 of `2^24` | **6,359,168 of `2^23`** (75.8%) |
| at 128 / 400 signatures | `2^24` | `2^23` (127 / 129 Keccak-f) |
| proof frame (transcript) | 570 B (464) | **1,146 B** (1,040: 24 more values at `t`) |
| PIOP execution / standard / floor | 21,748 / 38,096 / 41,480 | 49,371 / 74,935 / 78,344 |
| **paid gas** (128 signatures; 8 and 400: the same floor) | **41,480** | **78,344** |
| at 8 signatures (`keccak8_rec4`): PIOP / standard | 19,206 / 35,554 | 49,139 / 74,703 |
| contract code (EIP-170: 24,576 B) | 9,787 B (8,584 at 8) | 22,822 B (22,718 at 8, 22,719 at 400) |
| π2's soundness (`Q/ε`, `Q = 2^64`, leanPCS `listHi`) | 148.20 bits | **148.62 bits** (the recursion: π1-rec4's 139.61; 137.63 at 8) |
| **pipeline, 8 signatures, Intel Core Ultra 7 265, 8 threads** | **1.97 s** | **1.17 s (−41%)** |
| π1 / π1's openings / π2's proof / π2's openings | 0.144 / 0.073 / 1.33 / 0.425 | 0.142 / 0.072 / **0.72 / 0.23** |
| peak RSS (the warm passes) | 3.60 GB | **1.87 GB** |

Pipeline: `tests/pipeline.rs` on leanVM `9d50c92a3`'s 8-signature trace, low memory, `taskset -c 0-7`, three runs
each interleaved, each the median of 5 warm passes (spread under 1%).

**Galaxy S25** (AWS Device Farm, `leanvm_sha3`'s build, `mobile/android/leanvm_job.sh` with `CONFIGS="PIPELINE_ROWS=8
PIPELINE_ROWS=32 PIPELINE_ROWS=8 PIPELINE_ROWS=32"` (the variable is now `PI2_ROWS`), 3 warm passes a run; the proofs byte-equal to x86's):

| run (in order) | D8t | S32 |
|---|---:|---:|
| 1, 2 | 6.93 s (passes 5.77, 6.93, 10.34) | **3.12 s** (3.42, 3.12, 3.07) |
| 3, 4 | 5.95 s (5.63, 5.95, 8.01) | 5.08 s (5.13, 5.08, 4.46) |
| best pass | 5.63 s | **3.07 s (−45%)** |
| peak RSS | 3.45 GB | **1.89 GB** |

The phone throttles as the job goes on (every later pass slower, both layouts): the best passes and the first pair
compare like with like, and agree with x86's −41%.

## 1. S32's Keccak-f (`circuit/keccak32.rs`)

One row a slice `(·, ·, z)` of χ's output, where χ of round `j` and θ of round `j + 1` meet:

| region | rows a permutation | cells (pulls) | roles (pushes) |
|---|---:|---|---|
| `keccak32/theta` | 64 (round 0's θ) | `x + 5y`: `A[x, y, z]`; `25 + x`: `C[x][z−1]` | `x + 5y`: `A[x, y] + Σ_y' A[x−1, y'] + C[x+1][z−1]` to round 0's row of `ρπ(x, y, z)`; `25 + x`: `C[x][z]` to slice `z + 1`; 30, 31 spare |
| `keccak32/slice` | `23 · 64` (χ of rounds 0–22, θ of rounds 1–23) | `x + 5y`: `B_j[x, y, z]`; `25 + x`: `C_(j+1)[x][z−1]`; 30: ι's bit | `x + 5y`: `χ[x, y] + Σ_y' χ[x−1, y'] + C_(j+1)[x+1][z−1]`; `25 + x`: `C_(j+1)[x][z] = Σ_y χ[x, y]`; 30, 31 spare |
| `keccak32/chi` | `⌈64 · planes / 5⌉` (round 23) | five plane-rows `k`: `5k + x`; `25 + k`: ι's bit | `5k + x`: `χ_x` (+ ι) |

`χ[x, y] = c_(x,y) + c_(x+2,y) + c_(x+1,y) c_(x+2,y)` (+ ι's cell at `(0, 0)`): 49,152 positions a permutation
(D8t 122,880). The glue (free bits, packings, `E` units, ports) is D8t's units of 8, four to a row.

**Soundness of the layout** (`rd8t.md` §3's argument with S32's rows), by induction on the rounds, for a witness whose
every pull is the push sent to it: round 0's θ row pulls the previous slice's column sums `C[x][z−1]` and pushes
`θ(A)[x, y, z]`, which `σ` sends through ρπ; a slice row pulls `B_j = ρπ(θ(A_(j−1)))` and ι's bit (a one of the `one`
region where `RC_j[z] = 1`, else a spare zero), so its `χ` is Keccak's `χ ∘ ι` output `A_j`, its roles `25 + x` push
`C_(j+1)[x][z]` and its roles `x + 5y` push `θ(A_j)[x, y, z]`; the slices' chain is a cycle of rows, not of values
(roles `25 + x` read the `B` cells only). Round 23's `chi` rows push the planes read. Bits stay bits. Tests: the
circuit audit `audit_s32_8`, `audit_s32_128`, `audit_s32_400` (ignored: the witness from its description alone, every
S32 role's formula against an independent transcription, θ's cycles, ρπ by π and ρ, ι at `RC_j`'s bits, 179 wrong
pushes at every role and 6 ρπ swaps rejected), `s32_keccak_on_random_inputs`, `s32_rows_a_permutation`, `s32_counts`,
`replay_is_the_compilers_s32`; `pi2_real`'s `real_end_to_end` with `PI2_ROWS=32` at 8, 128 and 400 signatures, pinned
at 8 and 128 (the openings verified by `lean_pcs_verifier`, the contract = the Rust verifier, every calldata byte
flipped at two bits rejected, the frame's attacks rejected).

## 2. What changes in π2 (rows of 32 only; D8t unchanged)

- **The PIOP is π2v10's at `r = 5`**: 32 fold values at `t` (24 more, 576 B). The transcript tag is unchanged; the
  width is bound by the IV (`Circuit::digest` hashes `log_row`), so a D8t proof cannot verify against S32's contract.
- **Stacks**: no `2^24` floor (PCS claim version 1's certified ladder, which leanPCS does not have): `W` and the
  setup at 23 variables, `Q` at 27. No D8t circuit is in `2^20 … 2^23`, so their proofs are unchanged.
- **The verifier's groups** relative to the role (a cell `c` read as `c ^ role`, role 0), and the formulas as sums of
  shared atoms (`verifier::SumPlan`): the same values, reassociated; the contract fits EIP-170.
- **The prover's coset pass** in chunks of `2^11` (S32's 64-row blocks wide).

**Soundness** (`params/leanvm_rec_params.py` prints it, "pi2v8 in S32's rows of 32", lists `listHi`:
`pi2v8_rounds(23, 32)`, `W` at 23 variables with list 824, `Q` at 27 with 414): the copy argument `(2N + 2J + 1)/2^192` over `L_W`; `t`, degree `≤ 4N + 1`, over
`L_W L_Q`: **148.62 bits** (D8t 148.20: `N` halves, `Q`'s list at `2^27` is 414 against 277 at `2^28`); `ρ`, `W`'s
fold of degree 31, far above. The Lean (`formal/`) states neither D8t's π2v10 nor S32.

## 3. The trades (8 signatures, Intel Core Ultra 7 265, 8 threads)

| trade | paid gas | π2's `N` | pipeline |
|---|---:|---:|---:|
| D8t, deployed | 41,480 | `2^24` | 1.97 s |
| D8t, π1's claims encoded by the contract (all three) | about 62,000 (estimate; `F`'s alone 55,816) | `2^24` (12.5M used) | no gain: `N`, so `W`, `Q` and the coset pass, unchanged |
| **S32** | **78,344** | `2^23` | **1.17 s** |
| S32 and π2f1's `Q` split (`Q1` at `2^26`, `Q2` at `2^24`, one more claim and value; not ported) | about 84,000 (estimate) | `2^23` | about 1.0 s (estimate, from `qsplit_bench`'s −28% on `Q`) |
| π1 verified on chain, no π2 | over 560,000 (its 8,720-byte stream at 64 gas a byte) | none | π1 alone |

`2^22` is out of reach: π1-rec4's Fiat–Shamir is 117 Keccak-f at 8 signatures (99 without the claims' hashes), and
`2^22` positions are 35,800 a permutation, below one position a bit and round. Moving π1's transcript to the contract
costs at least 136 B of calldata (8,704 gas) a permutation saved.
