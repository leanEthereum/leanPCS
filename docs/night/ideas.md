<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night ideas: first-principles redesigns of the two benchmarks

The research run's note (tag `ideas`, 2026-12-19). It asks what the ideal proof system for each statement would be
under the fixed EIP layer (leanPCS single-point claims, `K320` payloads, the EIP-7976 floor), ranks concrete designs
by a careful cost model, and records the negative results, so that the implementers do not spend the night on them.
Nothing here is implemented; every prover figure is an **estimate** unless marked measured. The cost model is a
script: [`ideas/gas_model.py`](ideas/gas_model.py) (`python3 -I docs/night/ideas/gas_model.py`), which reproduces
both measured baselines to the gas.

**Status (2026-12-21).** A record, in the frame-of-claims gas model (`pcs = 5,000 + 1,000 c`, a frame of `1 + 40 c`
bytes, `machine::frame_tx_gas`, since removed), which the proof frame replaced (`eipfaithful.md`: `PCS_GAS = 5,000` a proof frame,
`evm_link::frame::proof_frame_gas`); its figures are history. What became of the ideas: 1 as D8t at `N = 2^24`
(`rd8t.md`), 3 as LC-VP (`rlcvp.md`), 5 tried and reverted (`fscan.md`); 4 not built (`mgas.md` §4.5).

Constraints taken as binding (the brief and the user's answers): π1 (its PIOP, format, commitments, three claims) is
fixed, only π2 may change; no zero knowledge for the recursion; zero knowledge for membership, masked commitments
opened once; PIOPs about 128 bits as `Q/ε`; memory ideally ≤ 4 GiB for both provers; the AVX2 target is
x86-64-v3 + GFNI + VPCLMULQDQ-256.

## 0. Ranking (the short version)

| # | idea | line | gas (model) | prover / memory (estimate) | risk | owner |
|---|---|---|---:|---|---|---|
| 1 | **Rows of 8 in π2 (D8v) at `N = 2^25`**: 8 fold values instead of 16 | rec | **67,936 → 56,353 (−11,583, −17.0%)** at equal execution; the standard then binds, so each 1K of extra execution costs 1K | π2 about 2× (pipeline +1.1–1.3 s on AVX-512, about +3 s on AVX2); `Q` at `2^28.6` words: memory needs `Q`'s low-memory commit | medium: the fit at `2^25` (estimate 87–99%) | rgas + rprov |
| 2 | **Execution once the floor stops binding**: every design that cuts more than ~158 B (recursion) / ~119 B (membership) of calldata makes the *standard* bind, and then π2's 34K of execution is the lever, 1:1 | both | idea 1 + 705; ideas 1 + 3 + up to 3,217 | none | low | rgas |
| 3 | **One claim on `Q`** (no committed `P`, `d_push` from `P_v`, `q` below `4N`, 64 slots): one claim and `s` fewer | rec | −5,096 alone; with 1: **50,552–53,769 (−20.9% to −25.6%)** | `Q`'s stack `2^30` (64 slots, 15 nonzero): its hashing ×4, +1–1.5 s | **high**: the 32-slot layout is unsound (§2.2); the 64-slot one needs a lemma | rgas |
| 4 | **Full-domain v5z** (the superseded algebra with v5z's masks and padding rows): 4 revealed values instead of 6 | memb | **37,312 → 34,240 (−3,072, −8.2%)** = this family's floor but 64 | `T` with its kernel masks at `2^29` (data on 40 lanes > 32): prover +50–70% | medium (ZK lemmas to redo) | mgas (decide with mprov) |
| 5 | **Find the PCS frame by a scan** (no index byte; reverted: one proof a transaction, `fscan.md`): `FRAMEPARAM` over the frames, execution nearly free while the floor binds | both | −64 each | none | low | mgas, rgas |

Alternatives modelled and ranked below them: a π3 wrapper of π2 in the membership's bit gates (−10,824, a whole new
layer and three more claims), rows of 4 in π2 (−13,559, π2 about 4×), π2 itself in bit gates (−25,064, the recursion
family's floor, π2 about 3–4× and far over the memory goal).

**Two conclusions that should steer the night:**

- **The membership's gas is within 8.4% of what its PIOP family can reach** (34,176 against 37,312: §3). Every
  structural alternative examined (sumcheck/GKR/Flock, wiring-free AIRs, multiplicative domains, reusing the
  out-of-domain answers, fewer revealed values) is worse or impossible (§4). So the membership's night is best spent
  on the **prover and memory** (mprov), and on idea 4 only if its prover cost is accepted.
- **The recursion's gas is a row-width trade**: each halving of π2's row width saves 8 (then 4) revealed elements and
  doubles `N`. Past one halving the **standard** gas binds (execution 34,345), so idea 1 must go with execution cuts
  (idea 2) to pay further; rows of 4 buy only 2,000 more gas than rows of 8 at twice the prover.

## 1. The cost model

From `crates/evm_link/src/machine.rs` as it was (`frame_tx_gas`, `dependency_gas`, both since removed): with `c` claims,
`pcs = 5,000 + 1,000 c`, frame `= 1 + 40 c` bytes, and

    standard = 16·(nonzero bytes) + 4·(zero bytes)   [calldata and frame]  + execution + pcs
    floor    = 64·(calldata bytes + frame bytes)                            + pcs
    total    = max(standard, floor)

Measured baselines, reproduced exactly by the script: membership 37,312 (floor; standard 31,597), recursion 67,936
(floor; standard 60,305 in the model, 60,293 reported: two zero bytes of difference).

**Unit costs while the floor binds**: a revealed element of `E` 24 B = **1,536**; a prover commitment (40-byte root
and 24-byte out-of-domain answer) **4,096**; a claim (1,000 + 40 B of frame) **3,560**; on the standard side a claim
is 1,640 + its check's execution (752–836), an element 384 + about 60 of execution.

**The crossover.** A byte cut lowers the floor by 64 and the standard by 16, so the gap closes by 48 a byte:
`(floor − standard)/48` = **119 bytes for membership, 158 for the recursion**. Past that, a byte saves 16 and
execution counts 1:1. Every ranking below uses `max`, not the floor alone.

**Decomposition today.**

| | membership | recursion |
|---|---:|---|
| fixed: `pcs` base 5,000, frame's scheme byte, the index byte, the statement (64 B / 32 B) | 9,224 | 7,176 |
| π1's three claims (fixed by π1) | | 10,680 |
| prover commitments (2 × 4,096) | 8,192 | 8,192 |
| claims of the outer proof | 3 × 3,560 = 10,680 | 4 × 3,560 = 14,240 |
| revealed elements | 6 × 1,536 = 9,216 (`X, C, Y, V, next_u, next_v`) | **18 × 1,536 = 27,648** (16 fold values, `ξ`, `s`) |
| total | 37,312 | 67,936 |

## 2. The recursion (π2)

### 2.1 Idea 1: rows of 8 (D8v) at `N = 2^25`

**Idea.** D16v's row is 16 positions, so the verifier needs the 16 values `w(t + ω_c)`, `c < 16`, at `t`: 384 B,
41% of the transaction. The fold values are inherent to the row width: every role's formula reads its row's cells
permuted by `XOR k`, the formulas are quadratic, and `W`'s claim `Σ eq(ρ⃗, k) a_k` binds them only if all are
revealed (PI2.md §9, and §4.6 below: fewer revealed values leave the lies as many degrees of freedom as the checks).
Rows of 8 halve them. PI2.md §9 rejected D8v because `N = 2^25` gave `Q` at `2^28.58` words, past version 1's
certified `2^28`: **leanPCS commits up to `2^32` words, so that objection is gone.**

**Layout (estimate).** Per (round, plane, `z`) slice D16v spends one row of 16 (5 `A`, 5 `D`, 5 partial sums, a spare).
With 8 cells a χ output's three `b = A + D` (six cells) leave no room for the partial sums; materialising `b`:

- `b` rows: 4 pairs `(A, D)` a row push 4 `b` and forward 4 `D` (10 positions for a slice's 5 `b`, the `D` chain kept);
- χ rows: `b_0 … b_4` and three spare cells push the 5 χ outputs (8 positions);
- partial-sum rows for `P_{y'} = P_{y'−1} + A_j` (about 10 positions);

about 28 positions a slice against 16: **1.75× D16v** (2× if `b` is not materialised, as PI2.md estimated). At 128
signatures that is about 29.3M positions (Keccak-f 27.8M, the rest about 1.5M) of `2^25` = 33.5M (**87%**; 99% at 2×,
so the `b` rows matter). At 400 signatures 1.6% more. To be measured by the circuit compiler before anything else:
`circuit::tests::d16_rows_a_permutation`'s analogue for D8v.

**Cost.** Calldata 593 → 401 B. Floor 55,648, standard 56,353 (execution unchanged in the model): **56,353, −11,583
(−17.0%)**. The standard binds: the last 705 gas need execution cuts (idea 2). Claims unchanged (7).

**The caveat: execution now costs 1:1.** The total is `max(55,648, 56,353 + Δexec)`. D8v's row types (`b`, χ and
partial-sum rows instead of `k0`/`k1`/`k4`) change the verifier's selector pairs and formula terms, which set π2's
execution (D16v: 176 → 197 pairs and 330 → 454 terms took it from 31,212 to 34,345, LEANPCS.md §3). A formula of 8
cells has fewer terms, but more row types mean more regions. So the gain is **−11.6K at equal execution, −8.6K at
+3K, −5.6K at +6K**: the go/no-go needs the compiler's pair and term counts as much as its position count.

**Prover (estimate).** π2's proof and openings scale with `N`: 0.76 + 0.55 s → about 1.5 + 1.0 s on 8 threads of
AVX-512 (`Q`'s stack `2^29` words, `W` `2^25`, the setup `2^26`); pipeline 2.41 → about 3.6 s (+50%); AVX2 about ×2.4 of
that. Memory: `Q`'s data 12 · 2^25 words = 3 GiB, its codeword twice: only with the low-memory encodes and π1's tables
freed before π2 (rprov's ground). This is the cost the user's order of priorities (gas, then prover time, then memory)
weighs.

**Soundness.** π2v5's argument (PI2.md §7) is independent of the row width: `t`'s error `5N/|E|` doubles (`2^-164.7`),
`W`'s fold has degree 7 instead of 15 (`ρ⃗` of 3 coordinates), the lists at `n = 25` and `29`; still far above π1-rec4's
139.6 bits, which limits the recursion. No zero knowledge needed.

**Effort.** The circuit compiler's Keccak units (`k0`/`k1`/`k4`, `kd`, `kprep`), the `E` units (a product unit is 6
pulls and 6 pushes: one row of 8 with 2 spare), the plan's templates, the verifier's fold (`r = 3`), contract
regenerated, vectors re-pinned. Two to four days of focused work; the fit is the go/no-go and can be checked first.

### 2.2 Idea 3: one claim on `Q`

**Idea.** π2 has two claims on `Q` (the identity's; the pushes' binding `P(t) = s`, `P`'s definition and `S(t) = 0`)
because `P` is committed (PI2.md §9). Without `P` (π2v1's `d_push = α + P_v + κ + βσ`, computed from the fold values),
`s` and the pushes' claim go: `q` rises below `4N` (five `E` polynomials: `H`, four digits). leanPCS's `2^32` admits a
32-slot stack (`2^29` words at `N = 2^24`), which version 1's `2^28` did not.

**Cost.** −24 B and one claim: **62,840 (−5,096)** alone; with idea 1, 377 B and 6 claims: floor 50,552, standard
53,769 (the execution decides: with 3.2K of execution cut, **50,552, −25.6%**).

**The obstacle (a negative result for the obvious layout).** A claim is a rank-one weight on the slot bits. Four digits
of ratio `Z_V` need two slot bits of ratios `(Z_V, Z_V^2)`, so the other half of the cube, where `H` sits, weighs
`{1, Z_V, Z_V^2, Z_V^3}`: `H` has a neighbour `G_1` weighted `Z_V` against it, and PI2.md §7's negative control applies
verbatim (`H = x h + σ Z_V`, `G_1 = σ` passes a dishonest port). The cure is π2v4's: every neighbour of `H` must be a
digit (weight `a Z^k`, `a ∝ t`), so that the free slots weigh `a^2 Z^k` (an `x^2` factor, as π2v4's `G` at `x^2 Z^3`).
With `H` at `000` and ratios `(a, aZ, aZ^2)` only three digits are neighbours, and the fourth weight `aZ^3` is no
monomial of the cube (`a^2 Z`, `a^2 Z^2`, `a^2 Z^3`, `a^3 Z^3`). **Four slot bits** do it (`H` at `0000`, ratios
`(a, aZ, aZ^2, aZ^3)`, every other slot `a^{≥2}`), at 64 slots: `Q`'s stack `2^30` words, its tree `2^25` leaves of
512 B, four times today's hashing (about +1–1.5 s on AVX-512, estimate) and its memory. **Open, and costly: do not
start before the layout lemma (the `x^2` factor's sufficiency, PI2.md §7 steps 5–6) is written and the 64-slot
commit's cost is measured.**

### 2.3 Idea 2: execution, once the floor stops binding

Today 158 B can go at 64 gas each; idea 1 removes 192. The standard is then
`16·bytes + 34,345 + pcs`; π2's execution (selector-pair groups: 305 at 400 signatures, the ports' fractions, the
fold, the norm inversion, four `K320` checks) becomes worth 1:1 until the floor is met again (705 gas after idea 1;
3,217 after ideas 1 and 3). With D8v the region blocks and roles change, so the group count must be re-optimised with
the layout. This is rgas's lever once idea 1 lands; before it, execution cuts are worth nothing.

### 2.4 Alternatives, modelled

| design | calldata | claims | total | vs base | why not first |
|---|---:|---:|---:|---:|---|
| D4v, rows of 4 at `N = 2^26` (6 values) | 305 | 7 | 54,377 (standard) | −13,559 | 2,000 gas past D8v for π2 ×2 again; `Q` `2^29.6` words |
| **π3 wrapper**: a membership-style bit-gate SNARK (full domain, no ZK, about 35 Keccak-f + 800 `E` products: `2^22` rows) of π2's verifier; π2's commitments and values leave calldata | 257 | 10 | 57,112 (floor) | −10,824 | as good as D8v on gas, but a third proof layer (+1 s AVX-512, +2.5 s AVX2), three more claims (the EIP's prover column +0.3 s), a new Lean chain |
| π2 as bit gates (the membership's gate, `2^24` rows, full domain) | 257 | 6 | 42,872 (floor) | **−25,064** | the family's floor (2 commitments, 3 claims, 4 values); `T` at `2^30` words, π2 ×3–4, memory far past 4 GiB |

SPEC-REC §3 dismissed a chain π1 → π2 → π3 as "π2's claims in calldata and 4 more claims, for no saving": with π2's
claims hashed in π3's circuit (as π1's are in π2's), π3 trades π2's 560 B (35.8K at the floor) for its own 257 B and
three claims, a real −10.8K. It stays behind D8v because it adds a layer.

### 2.5 What stays: the recursion's lower bound

With π1 fixed: π1's three claims; π2 needs a copy argument (no wiring-free Keccak, §4.2), so two prover commitments
(the witness before `α, β`, the quotient after) and a setup commitment (σ is not succinct, §4.4): **≥ 3 claims of its
own, ≥ 2 commitments**, and as many revealed values as its row reads. The floor of the family is 42,872 (bit gates);
D16v pays 25K over it for a 3.5× smaller circuit, D8v 13.5K for 1.75×.

## 3. Membership (v5z)

### 3.1 The family's floor

v5z is a quotient PIOP with a copy argument: **two prover commitments** (`W`, then `α`, then `T`: the copy argument's
quotient depends on `α`), **the index** (σ is not succinct, §4.4), so **three claims**, and the values the identity
reads nonlinearly at `s`. On the full domain those are 4 (`X`, `C`, `V + Y`, `next`: the superseded
[`PROTOCOL.md`](../membership/PROTOCOL.md)); the half domain needs 6 (two columns `ũ, ṽ`, so `Y` and `V` apart and two
wiring values: the copy terms `ũ S_u D_v + ṽ S_v D_u` are bilinear in `(σ_u(s), σ_v(s))`, §4.6). Floor of the family:
`9,224 − 64 + 2·4,096 + 3·3,560 + 4·1,536` = **34,176**. Today is 37,312: **8.4% above it**, all of it the half domain's
two values and the index byte.

### 3.2 Idea 4: full-domain v5z

**Idea.** v5z = V5 (half domain) + zero knowledge. The half domain halved `T` before masking (V5's prototype: 1.83 →
1.03 s), but masking `T` adds a lane bit (V5Z.md, "Why `T` is `2^28`"), and v5z measured the same time as the
superseded full-domain prover (1.82 s against 1.83 s, 4 threads, previous PCS). Going back to the full domain with
v5z's masks: 4 revealed values. **Cost: 289 B, 34,240 (−3,072, −8.2%)**; floor still binds (standard 30,709).

**Prover (estimate).** The superseded `T` was `2^28` words on 40 of 64 lanes; the kernel layout's lane bit `a` needs
the data on at most 32 lanes, so `T` → `2^29`: `T`'s commitment and opening (about 60% of the proof: 1.08 of 1.86 s on 4 threads, V5Z.md §7) double, **+50–70%**
(AVX2 2.58 → about 4 s), memory +1.5–2 GiB unless streamed. `W`'s `h, a` layout stays `2^26`.

**ZK.** The revealed `(X, C, V + Y)` and `next` must be uniform: the padding rows give `(X, C, Y + V)` by their `C`
words given their `X` words (V5Z_HIDING's argument, one dimension fewer); `W` masked as today (Theorem 1), `T` in the
kernel layout (Theorem 5) at `2^29`; the pole condition as P5z on the full-domain wiring. **Soundness** as the
superseded protocol (126.4 bits proved on version 1).

**Verdict.** The only membership gas idea above noise; worth it only if the user values 8% of gas over +50% of
prover time. Recommend: do **not** implement tonight; let mprov shrink `T` first (if `T` ever fits `2^28` with masks on
the full domain, idea 4 becomes free).

### 3.3 Small, free

- **Idea 5, the frame scan** (−64): the contract finds the PCS frame by `FRAMEPARAM` over the transaction's frames
  (2 gas each) instead of the calldata's last byte; with several PCS frames it checks each claim's payload in any of
  them. Execution +60 under a binding floor. Both contracts.
- **XOR in the wiring** (a free generalisation; no gain today). The linear copy argument's sum is
  `Σ_ℓ (w(ℓ) + Σ_{σ(c)=ℓ} w(c)) / (α + ℓ)`: the soundness argument never uses that σ is a bijection. With a selector
  making gate outputs send-only (succinct: they are `ṽ` on `R' + 1`), any cell may be the XOR of the cells pointing
  at it. θ's column sums then cost no rows: about 2.2 rows a state bit and round instead of 3.0 (3.88M → about 2.9M
  rows). **It does not cross `2^21` rows**, so `T` and the prover are unchanged; noted for a future statement where it
  would.

## 4. Negative results (do not spend the night on these)

1. **Sumcheck, GKR or Flock for membership.** Flock on 34 Keccak-f (`log_n = 23`, skip 3) reads
   `2^3 + 2·20 + 2 + 2·11 + 64 = 136` elements: 3,264 B, about +200K gas. The 64 slices are ring switching's message,
   which E-linear single-point claims cannot absorb (FLOCK.md, "Why the slices are sent"). Any sumcheck spends 2–3
   elements a variable; the quotient PIOP spends one per cell its identity reads.
2. **A wiring-free AIR for Keccak** (one commitment, one claim). Shifts must be additive (the claims are rank-one
   points; a row `t + V_r` is a fold), and ρ's rotations are not translations of `(Z/2)^6` under any labelling (a cyclic
   group of order 64 against an elementary abelian one). A multiplicative domain (a subgroup of `GF(2^64)^*`) makes
   shifts degree-preserving, but `w(g t)` is not a fold of `w(t)`'s point (`Σ_k eq(ρ, k) g^{ki}` is not a tensor in
   `i`'s bits), so every shift costs a claim. So two commitments are the minimum with this PCS.
3. **The out-of-domain answers as PIOP values.** The point is fixed by the root alone (`ood_point`: `n` independent
   coordinates, each a Keccak-256 of the root), not by the transcript. It is never of the structured form a univariate
   check needs (`(w_l(t))_l` or the claims' embedded points), and using it as a challenge lets a prover pick `T` first
   and fit `W` to its point (a few equations against `2^24` free values). The 24 B a commitment are a tax.
4. **A succinct index.** σ restricted to a repeated Keccak-f is `x + Φ(w_k(x))` with `Φ` the block's wiring
   (`2^17` coefficients): still a claim, now on a `2^17`-word commitment. ρ is not algebraic, so `Φ` is not evaluable by
   the contract (2^14 coefficients a round at best: about 500K gas). The index claim stays (prover note: generating
   σ's coset values from `Φ` would cut the index's 0.9 GiB, if the layout puts the 34 blocks on aligned cosets, which
   34 > 32 blocks of `2^17` rows forbids at `2^22`).
5. **Merging claims across commitments.** A claim is one (commitment, point). Sharing a setup commitment between π1's
   `F` and π2's setup, or putting the index in `W`'s stack, does not reduce claims (different points; a leaf mixes all
   64 lanes, so no fixed subtree exists).
6. **Fewer revealed values than the identity reads.** E.g. membership revealing `X, Y, g = V + C(1 + X)` with
   `c_23 = 1/X` so that `W`'s claim reads only `g`: the claim then gives 2 equations (coefficients of `c_0`), the copy
   claim 1, against 3 free lies: generically solvable, unsound. A rank-one fold binds exactly the values it spans.
7. **Challenges in `K` to get 8-byte values.** `t ∈ K` makes every value an 8-byte `K` element but costs `2^-37.7` a
   point; three points match one `E` point's bits and bytes. No gain.
8. **The recursion's D32v** (34 values, `2^23`): the other direction of idea 1, +24K gas.

## 5. Prover and memory, from first principles

The provers are dominated by the outer quotient table: membership's `T` (`2^28` words: its codeword `2^29` words,
`2^23` leaves of 512 B, about 4 SHAKE permutations a leaf, plus a `2^28`-word additive NTT), π2's `Q` (`2^27.58` in a
`2^28` stack). Protocol-level levers, each for mprov/rprov to weigh:

- **Membership `T` at `2^27`** would halve the dominant cost; V5Z.md explains why masks need a lane bit and the
  quotient two digits. The open question worth a design note: a third fixed coordinate for `T`'s claim that does not
  need `q_1(s)` separately (V5Z.md, "Why `T` is `2^28`").
- **The membership circuit is 92% of `2^22` rows**: no free halving (the XOR wiring, §3.3, gets to 2.9M rows, not 2.1M).
- **The recursion's 15.8 GB** is, most likely (to profile), π1's and π2's tables alive together; the protocol allows π1's codewords to be dropped
  after its openings, before π2 commits (π1's openings depend only on π1's transcript). Ideas 1 and 3 raise π2's share;
  pair them with `Q`'s low-memory commit.
- **AVX2**: the field is `GF(2^64)` with VPCLMULQDQ-256 and GFNI; the ratio Core Ultra 7 265 / EPYC 9355P (2.58/1.08 = 2.4) says the provers
  are multiplication-bound. Not a protocol question.

## 6. Out of scope tonight (for the user, about the EIP)

With single-point claims fixed, a claim is 3,560 gas, more than two revealed elements. The recursion pays 10,680 for π1's
claims it cannot touch; a two-point claim would merge `Q`'s two claims; a claim on a fixed commitment at a point
independent of the proof would be free (a constant). Noted only; the EIP is fixed for tonight.

## 7. Reproducing

`python3 -I docs/night/ideas/gas_model.py` prints every design's calldata, claims, standard, floor and total, and the
crossovers. The execution deltas in it are estimates (a claim's check 800, an element 60).
