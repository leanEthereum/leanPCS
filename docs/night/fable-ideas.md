# Night notes (`fable-ideas`): new PIOP designs for the two benchmarks

Design ideas only: nothing here was built or measured when written. Every figure is an **estimate** from the
documents' measured figures (`AGENTS.md` "Numbers", `docs/membership/V5Z.md`, `docs/leanvm/rec/SPEC-REC.md`, `PI2.md`),
unless it says "measured" and names its source. Base: `night-opt` (`4689893f`).

**Status (2026-12-21).** Built later the same night: §1 LC-VP (`rlcvp.md`, π2v7; without `κ` in π2v8, `rgas2.md`), §2
D8t (`rd8t.md`), §4 the conic (`mgas.md`, v5c). §3 (v6) and §5 not built. The gas figures are of the frame-of-claims
model (history); today's proof frame: `eipfaithful.md`.

## 0. The cost model, itemised

`crates/evm_link/src/machine.rs`, `frame_tx_gas` (since removed): with `c` claims, calldata `B` bytes, frame `1 + 40 c` bytes,

- `floor = 64 · (B + 1 + 40 c) + 5,000 + 1,000 c`
- `standard = 16 · nonzero + 4 · zero (calldata and frame) + execution + 5,000 + 1,000 c`
- the transaction pays `max(standard, floor)`.

So at the floor: a claim is 3,560 gas, an element of `E` in calldata 1,536, a root 2,560, an out-of-domain answer
1,536. Where today's gas goes:

| | membership (37,312) | recursion (67,936) |
|---|---:|---:|
| statement / public input | 64 B, 4,096 | 32 B, 2,048 |
| two roots | 5,120 | 5,120 |
| two out-of-domain answers | 3,072 | 3,072 |
| values at the point | 6 (`X, C, Y, V, next_u, next_v`): 9,216 | 18 (16 fold values, `ξ`, `s`): 27,648 |
| claims | 3: 10,680 | 7 (π1's 3, fixed): 24,920 |
| base, the two index bytes | 5,128 | 5,128 |

Two remarks that shape everything below.

- **A claim's value is not a free channel.** The frame holds `K320(claim)`, which the contract recomputes, so it must
  derive every byte of the claim (root, answer, point, value) from calldata. A claim is free of calldata only when
  its value is a function of what is already there. The frame's payloads can be read as *inputs* (π2 does it for
  π1's three claims), never as carriers of something the contract cannot recompute (§7, negative results).
- **What a single-point claim can read.** A claim on a stack is `Σ_slots τ(slot) · f_slot(s)`, with `τ` a rank-one
  tensor over the slot bits and the row bits. Two consequences used below: (a) *a sum or a broadcast along an aligned
  coset is one tensor functional*, so it costs no position, no copy and no value; (b) the number of values a
  quadratic check needs is the dimension of the span of the tensor curve the claim's point runs over, not the row
  width times the number of polynomials (a line binds 2 combinations, a conic 3, a full `2 × 2` tensor 4).

The repository's EIP draft has since moved to one 40-byte statement per proof frame and a flat `PCS_GAS`: there a
claim costs no gas and no frame bytes, only the contract's hash of it (about 800 gas of execution) and the prover's
aggregation. Under that model idea 1's claim saving shrinks to execution, and
ideas 2 and 4 (values) keep their full gain. The ranking in §8 gives both.

## 1. π2 on the linear copy argument with virtual pushes ("LC-VP")

**Observation.** π2 uses the logarithmic-derivative copy argument, `1/(α + w + βx) + 1/(α + P + κ + βσ)`. The push
value `P_v` (degree below `3N`) sits in a denominator, which is why `P` is committed, why `q_P`, `s = P(t)` and the
second claim on `Q` exist (`PI2.md` §9, "Two claims on `Q` are this PIOP's minimum"). v5z's *linear* copy argument
(`V3.md` §2) puts the value in the numerator. With virtual pushes:

  `h(x) = w(x)/(α + x) + (P_v(x) + κ(x))/(α + σ(x))`,  `Σ_V h = c(α) := Σ_J F_J/(α + τ_J)`.

- Residues: at a position `ℓ`, `w(ℓ) + push(σ⁻¹ ℓ)`; at an outside tag `τ_J`, the port's push. All poles are
  distinct (tags are positions, `τ_J ∉ V`), so the sum equals `c(α)` for all `α` iff every pull is the push sent to
  it and every port pushes `F_J`. No multiset argument, no `β`, no holes: a position nothing pushes to is forced to
  **zero** (its residue is `w(ℓ)`), so zero constants are free; a zero check is a push to any outside tag (in no
  `c`); a five-limb port becomes two ports (3 + 2 limbs, fingerprints `L_0 + Y L_1 + Y² L_2`), so no `γ` either.
- The identity: `Z_V q = h D + w (α + σ) + (P_v + κ)(α + x)`, `D = (α + x)(α + σ)`. Degrees: `h D < 2N`,
  `(P_v + κ)(α + x) < 3N` (`deg P_v ≤ 3N − 2 − 2^s`), so **`q < 2N` with `P_v` uncommitted**.
- The sum by the layout, as today: `H = x h'` with `h' = h + c(α) λ`, `λ` the top novel-basis polynomial scaled to
  sum 1 over `V` (the verifier adds `c(α) λ(t) D(t)`), `Q`'s slots `H, q_0, q_1, G` (the zero slot, weighed as in
  `PI2.md` §7).

**What changes.** `Q` holds 9 nonzero slots of `N` instead of 12 (no `P`, no `q_P`); one claim on `Q` (the
identity's), so **π2 has 3 claims** (`W`, setup, `Q`) and the recursion 6; the stream loses `s`; the setup claim
must give `σ(t)` and `κ(t)` apart (the `ξ = κ + βσ` trick needs the tag inside the fingerprint), bound by one claim
at a coordinate drawn after them. `κ` can also be removed: zeros are free (above), the round constants become role
variants on cosets periodic across permutations (about 86 more pairs), and each other constant is injected once as a
public term `c/(α + x_c)` of `c(α)` and forwarded: then the setup is `σ` alone (`2^24` words, one value).

**Cost.**

| | today | LC-VP, `κ` kept | LC-VP, no `κ` |
|---|---:|---:|---:|
| calldata | 593 B | 593 B (`−s`, `+κ(t)`) | 569 B |
| claims, frame | 7, 281 B | 6, 241 B | 6, 241 B |
| floor | 67,936 | `64 · 834 + 11,000 =` **64,376** | **62,840** |

The standard side: today 60,293; one claim's hash fewer (about −800) and no pushes' claim arithmetic, so it stays
below the floor. Prover: `Q`'s encode loses a quarter of its nonzero lanes (36 of 64 instead of 48), one `2^28`
opening goes (π2's four openings are 0.55 s today, `Q`'s two batched), and the coset pass drops `P`'s transforms and
`q_P`. Estimate −0.15 to −0.2 s of π2's 1.31 s, and about −1.5 GB at the peak (three slots of `N` words, their
codeword and tree share).

**Soundness** (as `Q/ε`). `α`: `R(α) = Σ_V h − c(α)` has at most `N + J` poles, so a wrong witness passes with
probability `≤ (2N + J)/2^192` over `W`'s list (today `(4N + 4)/2^192`). `t`: the identity as the claim reads it,
degree below `5N`, over `W`'s and `Q`'s lists, as today; no pushes' claim, so no `ρ`-degree-2 term. On leanPCS's
lists (`listHi` 825 and 277) the `t` round is `2^-(192 − 26.3 − 17.5) ≈ 2^-148`: π2 stays near 148 bits, the
recursion at π1's 139.6. Push values may be in `E` (ports' fingerprints): nothing above needs them in `K`.

**Risks.** (a) Constants without `κ` need a forward chain to every use: positions to count on the real circuit.
(b) The `G`-slot argument of `PI2.md` §7 must be redone with `D` a polynomial of the committed `σ` alone (simpler:
`D` no longer depends on `Q`). (c) Completeness: `α` a tag (`2N/2^192`).

**Prototype.** `crates/leanvm/rec/src/pi2/{prover,verifier,contract}.rs`: replace `h_on_v` by the linear `h`
(one batched inversion of `(α + x)(α + σ)` per run of positions), drop `P_SLOT`, `QP_SLOT` and
the pushes' claim; `tests/pi2.rs`'s cheats (`ConstH`, `AbsorbInG`, dishonest ports) carry over unchanged. First
step: `synth::small_d16v` with `κ` kept; measure `real_gas`.

## 2. D8t: Keccak-f in rows of 8, two coset alignments a round

**Observation.** `PI2.md` §9 sets D8v aside at "about 2× D16v's positions": a χ row of 8 cannot hold `A`, `D` and
the partial sums. That count keeps one row alignment. With virtual pushes a round can use **two arrays of rows of 8,
each aligned with one layer**, and ρπ, which is wiring anyway, joins them:

| array (320 rows a round) | the row is | pulls (slot: what) | pushes |
|---|---|---|---|
| **Θ**: the coset over `y` of `(x, ·, z)` | a θ column | 0–4: `A[x, y, z]`; 7: `D[x][z]`; 5, 6: spare | 0–4: `A + D` (degree 1), to the Χ array at `ρπ(x, y, z)`; 5, 6: `C[x][z] = Σ_{y<5} A[x, y, z]` (the row's own sum), to two D units; 7: spare |
| **Χ**: the coset over `x` of `(·, y', z')` | a χ row | 0–4: `b[x, y', z']`; 5, 6: `C[x−1][z]`, `C[x+1][z−1]` of one D unit; 7: spare | 0–4: `b_x + (1 + b_{x+1}) b_{x+2}` (+ ι), to the next round's Θ array at `(x, y', z')`; 5: `D = c_1 + c_2`, to its Θ row's slot 7; 6, 7: spare |

- θ's parity costs no position: `C` is a linear push of the column's own row, `D[x][z]` is pulled once and read by
  the five pushes of its column (D16v forwards each `D` through five lanes and chains the partial sums `P_y`).
- Each row has 8 pulls and 8 pushes; the three spare pushes of a (Θ, Χ) pair feed its three spare pulls (or carry
  constants and later blocks' XORs, as `k1`'s spare role does today). Every formula has degree ≤ 2; every pull that
  ends is read by a formula of its row (the layout's invariant, `SPEC-REC.md` §2.3).
- **Positions: `24 · 640 · 8 = 122,880` a permutation** (D16v: 128,000), about 120,000 for a digest's (the last
  round's Χ array is plane 0's 64 rows; the D units they held move to spare slots). π2 stays at `N = 2^24`, with
  about 4% more room.
- **The verifier reads 8 fold values, not 16**; the row's fold is 12 products, not 32.

**Cost.** π2's stream loses 8 elements, 192 B.

| | today | D8t alone | D8t + idea 1 (`κ` kept) |
|---|---:|---:|---:|
| calldata | 593 B | 401 B | 401 B |
| claims, frame | 7, 281 B | 7, 281 B | 6, 241 B |
| floor | 67,936 | `64 · 682 + 12,000 =` 55,648 | `64 · 642 + 11,000 =` **52,088** |
| standard (estimate: execution 33–34K, 32–33K) | 60,293 | about 57,000 | about 53,500 |
| pays | 67,936 | **about 57,000** | **about 53,500** |

The floor stops binding: from here each 1,000 gas of execution counts, down to the floor (55,648, 52,088). The
execution is mostly the pairs' fractions (197 pairs today); D8t has two Keccak row types of 6 and 7 formula roles
against D16v's five types, so fewer groups are plausible, not counted. Prover: unchanged size; the coset pass
evaluates rows of 8.

**Soundness.** The PIOP is unchanged (rows of `2^r`, `r = 3`: `pi2::circuit::Circuit` is generic in `r`); `W`'s
fold has degree 7 in `ρ` instead of 15. The circuit's correctness is the layout's: each Θ row's pushes are functions
of its eight pulls, the wiring is a permutation of positions, bits stay bits (free bits are self-loops, every other
value a degree-2 function of bits). To audit as D16v was (`tests/circuit_audit.rs`).

**Risks.** (a) The glue (packings, `E` units of 6 pulls and 3 pushes, ports) is laid out for rows of 16: units of
6 pulls need rows of 8 with 2 spare, so the `E` arithmetic packs one product a row instead of two: about +0.2M
positions, inside the room D8t frees (to count). (b) Role-dependent XOR offsets: 13 formula roles need their
indicator groups; the contract's size (15.5 KB today) must stay under EIP-170.

**Prototype.** `crates/leanvm/rec/src/circuit/keccak16.rs` is D16v's permutation; add `keccak8.rs` (the two arrays,
`permute` with the lanes read), `layout.rs` rows of 8, and run `tests/circuit.rs`'s position counts and
`pi2_real.rs`'s `real_gas` before touching the prover. The witness plan (`plan.rs`) needs the two templates.

## 3. Membership on π2's machine: `2^22` positions instead of `2^24` cells ("v6")

**Observation.** The membership circuit is 34 Keccak-f and little else; π2's circuit is 127 Keccak-f and little
else. v5z spends 452,456 cells a permutation (one χ gate a row of 4), π2 128,000 positions (virtual pushes), D8t
122,880. With ideas 1 and 2 the membership statement is **`34 × 120,000 ≈ 4.08M` positions plus glue: `N = 2^22`**
(4,194,304), a quarter of today's `2^24` cells. Glue, estimated: 32 path bits and `32 × 256` sibling bits as free
bits (2 positions each, 16K), the 32 muxes `cur + p (cur + sib)` on 512 bits (degree 2, about 48K), the leaf's and
`y`'s blocks, the eight public words as ports (a word is packed by linear pushes of its bits' rows, about 9 rows a word). About
99% of `2^22`: **the first thing to count**; if it does not fit, `N = 2^23` and the gain below halves.

**The protocol.** Idea 1's PIOP as it is, with v5z's zero knowledge:

- `W`: `w` (`2^22` words) in the masked layout: `2^24` words (today `2^26`);
- `T`: `H, q_0, q_1` and the zero slot, limbs, the partner bit `a`: `22 + 5` bits, **`2^27` words** (today `2^28`),
  in the kernel layout with partner lanes (its claim has v5z's shape: fixed limb weights, `a = 0`, two slot
  coordinates that depend on `t`);
- the index: `σ`, `κ`, `2^23` words (today `2^24`);
- padding: free self-loop rows (a position pushing its own pull to itself carries any word of `K`); three rows of 8
  give the 24 `K`-dimensions that make the eight fold values uniform, with no gate tying their cells (v5z's
  two-stage argument for `X, C, Y + V` then `Y` is not needed).

**Cost.**

| | v5z today | v6 (`κ` kept) | v6 (no `κ`) |
|---|---:|---:|---:|
| values | 6 | 10 (8 fold, `σ(t)`, `κ(t)`) | 9 |
| calldata | 337 B | 433 B | 409 B |
| claims | 3 | 3 | 3 |
| floor | 37,312 | `64 · 554 + 8,000 =` 43,456 | 41,920 |
| prover, 8 threads AVX-512 | 1.08 s | about 0.45 s | |
| prover, 8 P-cores AVX2 (Core Ultra 7 265) | 2.3–2.5 s | about 1.0 s | |
| peak memory | 4.34 GiB | about 1.5 GiB | |

The prover's estimate is π2's own measured figures scaled: π2 at `N = 2^24` takes 0.76 s + 0.55 s (proof, four
openings), so about 0.33 s at `2^22`, plus the masks (`W` four times its data, `T`'s partner lanes). The gas rises by
4,600 to 6,100: four more values. So v6 is **the prover's and the memory's order of magnitude against 12–16% of
gas**: the only idea here that meets the 2 GiB target, and the one that makes a single PIOP, prover and contract
generator serve both benchmarks (v5z's half domain, `b` correction, pole condition and their Lean go).

Computing `σ(t)` on chain instead of the index claim does not pay here: the claim and its two values cost 6,632 gas;
ρπ's 25 rotations as carry chains over the six `z` coordinates are about 400–600 `FIELD_MUL`, 8–12K of execution,
which the standard side then pays in full.

**Soundness and zero knowledge.** Soundness is idea 1's: `(2N + J)/2^192` for `α`, `5N/2^192` for `t`, over
`W`'s and `T`'s lists at `n = 24` and `27`, far below the transcript's 128 bits: about 126 bits as `Q/ε` as today.
Zero knowledge: Theorem 1 for `W` at the fold's point `(ρ, ρ², ρ⁴, digits of t)` and Theorem 5 for `T`
(`ZK_PLAIN_WHIR.md` §2, §9), each opened once; the revealed fold values uniform by the padding rows; `σ(t)`,
`κ(t)` public. To check: Theorem 1's condition on the claim's point ((N2), proved today for v5z's `(c_0, s, c_23)`)
at a point whose three row coordinates are powers of one `ρ`.

**Risks.** The fit in `2^22`; Theorem 1 at the new point; the contract's execution (about 200 pairs in π2 cost
34K; the membership circuit has one permutation template and little glue, so fewer, not counted).

**Prototype** (cheap, decisive): compile the membership statement with `leanvm_rec`'s circuit builder
(`circuit::{keccak16, units, layout}`: `Sponge::keccak256`, `Bools`), print its positions, and run π2's prover on it
unmasked (`pi2_real`'s harness at `N = 2^22` or `2^23`): that gives the position count and the prover's time before
any protocol work. D8t is needed for `2^22` (D16v: `34 × 124K = 4.2M`, over).

## 4. v5z: three row values instead of four, by a conic point on `W`

**Observation.** v5z sends `X, C, Y, V` and binds them with `W`'s claim at two independent coordinates `(c_0,
c_23)`: a full `2 × 2` tensor, four equations, four values. The verifier does not need four numbers. With
`κ_u = S_u D_v + Y³ (Z'/Z_{P'}) D_v`, `κ_v = S_v D_u`, `g = Y³ Z_{R'}(s + 1)`:

  `rest(s) = κ_u X + κ_v Y + g (Y + V + C + X C) + const`.

Let the claim's point run over a **conic** of the tensor instead: selector weights `(1, ρ)` on `(ũ, ṽ)`, cell
weights `(1 + ρ m, ρ)` on (the cell at `s`, the cell at `s + 1`). The claim reads

  `X + ρ (m X + C + Y) + ρ² (m Y + V)`,

three equations for one `ρ` drawn after the prover's values: it binds `e_1 = X`, `e_2 = m X + C + Y`,
`e_3 = m Y + V`. Substituting `C = e_2 + m X + Y`, `V = e_3 + m Y`:

  `rest = κ_u X + const + g (1 + X)(e_2 + m X) + g e_3 + Y · (κ_v + g (X + m))`,

and with **`m = κ_v / g + X`** the coefficient of `Y` vanishes: `rest` is a function of `(X, e_2, e_3)` alone. `m`
depends on `X` (sent before `ρ`) and public values; `g ≠ 0` joins the degenerate coins (`s + 1 ∉ R'`).

The point: `c_23 = ρ/(1 + ρ)`; `c_0 = N_1/(N_0 + N_1)` with `N_0 = 1 + ρ m + ρ`, `N_1 = s (1 + ρ m) + (s + 1) ρ`
(from `X = (u_0 + s u_1)/N'`, `C = (u_0 + (s + 1) u_1)/N'`); the claim's value is `X + ρ e_2 + ρ² e_3` times the
public scale. Stream: `X, e_2, e_3, next_u, next_v`, then `ρ, r`.

**Cost.** One element fewer: calldata 313 B, **`64 · (313 + 121) + 8,000 = 35,776`** (−1,536, −4.1%); about ten
more `FIELD_MUL` and one more factor in the batched inversion (the standard side is 5,700 below the floor today).
Prover: unchanged.

**Soundness.** The claim is a polynomial of degree 2 in `ρ` whose three coefficients are fixed before `ρ` (`m` is a
function of the sent `X`): all three vanish but with probability `2/|E|` over `W`'s list (today `2/|E|` over
`c_0, c_23`). Then `X` is `ũ*(s)`, so `m` is the honest `m`, and `rest` computed from `(X, e_2, e_3)` is the true
`rest(s)`; the copy claim's argument (`V5Z.md` §3, steps 2–4) is unchanged. The bound stays about 126 bits.

**Zero knowledge.** `(X, C, Y, V)` is uniform on `E^4` (`V5Z_HIDING.md`); given `X`, `(C, Y, V) ↦ (e_2, e_3)` is
linear and onto `E²`, so `(X, e_2, e_3)` is uniform on `E³`: the simulator draws it. `W`'s opening is Theorem 1 at
another point of the same form (two slot coordinates, `s`'s coordinates between them); the point now depends on
`X` through `m`, as today's depends on the revealed values through the transcript.

**Why not two values.** A line of the tensor (one free coordinate, the other pinned) binds two combinations
`a X + b C`, `a Y + b V` (or `a X + b Y`, `a C + b V`) with one ratio `a : b` for both, which cannot give `X` alone
and the rest. Pinning `ρ` to make the weights rank one leaves one equation in which the prover chooses `X`: the
check becomes a quadratic in the sent `X`, which it solves about half the time (the attack `PI2.md` §9 names for
`s`). Three is this claim's minimum while `ũ(s) ũ(s + 1)` is a product of two values of `W`.

**Risks.** Small: (N2) of Theorem 1 at the conic point (it is a condition on `s`'s coordinates today); the
degenerate coins `1 + ρ`, `N_0 + N_1`.

**Prototype.** `crates/membership/quotient/src/v5z/verifier.rs` (`reduce`: the stream of 12 scalars becomes 11, the
witness claim's point and value), `prover.rs` (two sums), `crates/membership/evm/src/v5z.rs` (313 B), the pins and
the `revealed_values_are_uniform_by_the_padding_rows` test (rank of `(X, e_2, e_3)`). A day with the tests; the
Lean's `stepReveal` and `Evm5` change with it.

## 5. Keeping the floor binding: aligned regions with the room D8t frees

Not a new lever (`SPEC-REC.md` §10.4 pads regions when there is room), but ideas 1 and 2 make it the next
bottleneck. Once the stream is 192 B shorter the standard side binds (§2's table), and π2's execution is mostly its
selector pairs: **76 gas a pair**, measured from the two shapes (`(42,605 − 34,345)/(305 − 197)`), 197 pairs at 128
signatures because the circuit is 98.1% full and its regions are cut into many aligned blocks.

D8t's two arrays are exactly `7,680` rows a permutation each (`24 · 320`): a permutation is a Θ block and a Χ block
of `2^13` rows, `2^17` positions, with 512 spare rows in each block for the glue. Laid on that grid, every Keccak
formula role is one coset that is **periodic across permutations and rounds** (the indicator of "role `k` of a Θ
row" is the coset fixing three position bits and one block bit, minus the spare rows' aligned block): about 13
roles, two fractions each, whatever the number of permutations. 127 permutations take 127 of the 128 blocks of
`2^24`; the glue (about 0.6M positions today) has the spare rows (`127 · 8,192`) and the last block.

**Estimate.** Pairs 197 → 60–90 (the glue's regions remain), execution −8K to −10K: the floor binds again (52,088
with ideas 1 and 2), the 400-signature shape pays the same as the 128 one (today 68,481 against 67,936), and the
contract's code no longer grows with the shape (15.5 KB → 19.3 KB today). The digest's trimmed last rounds are
given up (a trimmed permutation is not periodic): unread outputs end at free pulls.

**Risk.** The glue must fit the spare rows without new unaligned regions; a non-prefix coset's `Z_U(t)` costs a
short chain of products per distinct subspace (a few subspaces). **Prototype**: with `keccak8.rs` (idea 2), place
permutations on the grid in `layout.rs` and read the pair count from `real_gas`.

## 6. Smaller items

- **Public inputs the chain already holds.** The membership benchmark's 337 B count `root` (32 B), which an
  application reads from its storage and passes in an inner call: −2,048 gas at the floor for one cold `SLOAD` of
  execution. The same holds for π2's 32-byte public input when it is a value the chain knows. An accounting point:
  the protocol is unchanged.
- **Zeros and zero checks are free in the linear copy argument** (idea 1): no constant position, no port, no `Φ`.
  π2's padded zero ports (lever 3c) and the capacity lanes' zero constants go.
- **A sum or a broadcast along an aligned coset is one tensor functional** (§0): a row formula may read "the sum of
  my row" at no cost in values. D8t uses the same alignment through pushes; a v5z-style gate could read a θ column's
  parity this way, but in cells it does not beat today's XOR rows (rows of 8 cells replace rows of 4).

## 7. Negative results (each thought through, none built)

- **One commitment round** (`W` and `T`/`Q` under one root, saving a root, an answer and a claim: about 7,600 gas).
  The copy argument needs `α` after the witness. (a) In π2 the witness is a function of π1's stream, which π1's
  claims' payloads bind, so `α` could come from the seed: **unsound**. The payload ports pin a few cells only; with
  `α` known, errors `e_i ∈ K` with `Σ e_i/(α + ℓ_i) = 0` are three `K`-linear equations in millions of unknowns.
  (b) Subtree roots: leanPCS's leaves interleave the lanes, and SHAKE256 is not an EVM instruction. (c) Wiring with
  no challenge (shifts, or claims at permuted points): rotations are not affine in characteristic 2, and an
  increment on `k` bits is a sum of `k + 1` tensors, a claim each.
- **The frame as a channel.** Any claim's hash needs its root and answer in the contract's input (66 bytes into a
  136-byte block: no shared-state trick), so no root, answer or value can live in the frame alone.
- **Two row values in v5z** by pinning the claim's coordinate: the quadratic-solve attack of §4.
- **χ as a lookup.** `K³ → E`, `(x, c, d) ↦ x + Y c + Y² d`, is an injective fingerprint with no challenge (table
  entries are in `K`), and a four-entry table would give booleanity for free; but a logarithmic-derivative lookup
  needs multiplicities, which characteristic 2 reduces mod 2, and the vanishing product has degree 4.
- **Packing 64 bits a word** with a quotient PIOP: unpacking by Frobenius conjugates needs the domain inside a
  subfield (`GF(2^32)` for `2^22` points: two bits a word) and one claim per conjugate point. A sumcheck-based ring
  switch is 22 rounds, about 1 KB of calldata. A packed inner proof under a wrapper loses too: the wrapper's
  circuit is the inner verifier's Keccak-f (π1's has 107), more than the statement's 34.
- **Sumcheck messages inside the oracle.** Round `i`'s message is a function of the earlier challenges; committing
  all rounds before any challenge is committing the polynomial itself.
- **`Q` or `T` below 16 slots.** In idea 1 the honest `(H, q)` spans `8N` words (`q` is an `E` polynomial below `N`
  plus `(α + x)` times a `K` polynomial below `2N`), but kind, digit and two limb bits are four tensor bits, and no
  fixed basis of `E` turns the digit's weight `Z(t)` into a limb's. The half domain with virtual pushes needs three
  digits of `q`: eight super-slots, the same stack. A `K`-valued `h` through the norm of `α + ℓ` gives identities of
  degree `4N`.
- **Rows of 4 with virtual pushes**: about 9 positions a state bit a round, `N` stays `2^24`.
- **π1's three claims** (10,680 gas, no calldata): one per root at π1's point, which is drawn before π2's
  commitments; π2's point after them. They cannot meet.
- **Grinding a root** for zero bytes: any change of a word re-encodes its lane.

## 8. Ranking

| | idea | gas (the benchmarks' accounting) | prover, memory | risk |
|---|---|---|---|---|
| 1 | **§2 D8t** (rows of 8) | recursion 67,936 → about 57,000 (−16%); floor 55,648 | none | layout to count and audit |
| 2 | **§1 LC-VP** (π2 on the linear copy argument) | → 64,376, or 62,840 without `κ` (−5 to −7.5%) | −0.15 to −0.2 s; about −1.5 GB | low: v5z's argument, π2's layout proof |
| 3 | **§4 conic point** (v5z) | membership 37,312 → 35,776 (−4.1%) | none | low |
| 4 | **§3 v6** (membership on π2's machine) | 41,920–43,456 (+12 to +16%) | 1.08 → about 0.45 s; 2.4 → about 1.0 s on AVX2; 4.34 → about 1.5 GiB | the fit in `2^22`; Theorem 1's point |
| 5 | **§5 aligned regions** | makes §1 + §2 reach 52,088; 400 signatures pay the same | contract size constant | glue placement |
| 6 | §6 `root` from storage | −2,048 each | none | accounting only |

**Together.** Recursion: §1 + §2 + §5, **52,088** (−23.3%; 50,552 without `κ`, −25.6%), π2 about 0.2 s faster.
Membership: §4 alone, **35,776**; v6 is the other end of the trade (the 2 GiB target, one PIOP for both
benchmarks) and should be decided on its measured position count and timing, which the prototype of §3 gives in an
afternoon.

**Under the newer draft** (one statement per frame, no per-claim gas or frame bytes): §2 keeps −192 B, §4 −24 B;
§1's claim is then worth its hash's execution only, but its prover gain stays; v6's extra values cost the same
4,608–6,144, and its claims nothing.

**Order of work.** §4 (a day, self-contained); the position counts of §2 and §3 (`keccak8.rs`, no prover change);
§1 on the synthetic circuits; then §5 and the real circuit. The soundness sketches above are what a Lean port
would state: §1's residue argument is `V3.md` §2's with pushes in the numerator, §4's is one degree-2 polynomial in
`ρ`.
