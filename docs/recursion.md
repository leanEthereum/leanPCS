<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion: π2v12

π2 is a univariate quotient SNARK proving that π1-rec4's verifier ([`pi1.md`](pi1.md)), without its PCS openings,
accepts and outputs its three PCS claims, and computes their hashes `h40("leanPCS-claim", c)`. Its contract is the PIOP
contract of a leanPCS proof frame ([`frame.md`](frame.md)) and returns `pcs_statement` of π1's claims and π2's. Two
variants of π2's circuit, the same PIOP, the two recursion benchmarks: **recursion Slow-Prover/Low-Gas, D8t** (π2 in
D8t's rows of 8 at `N = 2^24`, the default) and **recursion Fast-Prover/High-Gas, S32** (π2 in S32's rows of 32 at
`2^23` with the block fold; `PI2_ROWS=32`, `compile::S32_LOG_WIDTH`, `verifier::Fold::Block`). Figures: `AGENTS.md`,
"Numbers". Code: `crates/leanvm/rec` (`circuit`: the compiler; `pi2`: the PIOP's prover, verifier, contract; `pipeline`;
`eval`).

## 1. π1's verifier as a graph
 π1's verifier, run on the recorder's symbol (`leanvm_statement::evm::record`), is a hash-consed graph: the stream's
reads; the chain (`Hash(state, from, to)`, [`pi1.md`](pi1.md) §4, a 40-byte state; `Low`, its low 192 bits; `Wide(hash,
k)`, challenge `k` of the rate); `E`'s `Add`, `Mul`, constants; bit fields of the row counts; the ring kernel; the
checks (against zero: nothing is inverted); the claims' words. This graph is what π2's circuit proves. `src/eval.rs`
evaluates every node on a real proof: on the committed vectors the graph writes exactly their claims, every check holds,
and a flipped stream byte breaks them. At 128 signatures: 60 chain hashes, 107 Keccak-f, a 9,296-byte
stream; the claims' three hashes (SHAKE256-320) add 17 Keccak-f (124 in π2's circuit; 126 at 400 signatures).

## 2. Virtual pushes

Every position `i` of the witness `w` (a `K`-word, `N = 2^m` positions on the Cantor subspace `V_m`, rows of `2^r`)
has a **pull** `(w(ω_i), ω_i)`, its value at its own tag, and a **push** `(P_v(ω_i), σ(ω_i))` to a position or to a tag
`τ_J` outside `V_m`. `P_v(ω_i)` is a forward (its own pull) or an **expression slot**: a polynomial `E_{b,k}` of degree
≤ 2 (`K` coefficients, a constant term allowed) in the `2^r` values of its row, chosen by the position's role `k` (its
low `r` bits) and its row's region block `b` (an aligned block of rows). So `P_v = w + Σ_{b,k} I_{b,k}(E_{b,k} − w)`,
`I_{b,k}` the indicator of a coset, `I = w_m / ((Z_{U_s}(x) + Z_{U_s}(c)) κ)`, degree `< N`.

- **What the copy argument gives**: every position's value is the push meant for it, so each value travels from its
  producing slot through forwards to one consumer whose push is an expression (its end).
- **The layout's invariant** (`Builder::finish`): a push is a formula of its row, not of its own pull, so every placed
  cell must be read by a formula of its row, every cell a live formula reads must be placed, and a value is placed at
  most once. Values without a slot end at **free ends** (unread pulls); slots with no consumer push junk; unused slots
  are dead self-loops.
- **Booleanity**: a free bit is a self-loop pushing `b²` to itself, so `b = b²`; every other value is a degree-2
  function of bits and limbs.
- **Holes and ports**: each public word `J` binds through one port, a hole of its producing row whose formula is the
  word's fingerprint, pushed to `τ_J`; no push reaches a hole, so a hole is zero. Fingerprints: three limbs (an element,
  a zero check) `L_0 + Y L_1 + Y² L_2`; four (π1's 32-byte public input) `(L_0 + Y L_1) + γ(L_2 + Y L_3)`; five (a
  40-byte root, a claim hash) `(L_0 + Y L_1 + Y² L_2) + γ(L_3 + Y L_4)`: injective on the limbs for all but one `γ`.
  π1's zero checks are ports of value 0, padded with constant-zero ports (`Source::Pad`) to an aligned coset: no term
  of the public side.

## 3. D8t: Keccak-f in rows of 8 (Slow-Prover/Low-Gas)

`circuit/keccak8.rs`. A round is two arrays of rows of 8, one per layer:

| region | rows a round | roles (pull: push) |
|---|---:|---|
| `keccak8/theta`, a θ column `(x, ·, z)` | 320 | 0–4 (`A_{j−1}[x, y, z]`): `b = c_y + c_7`, to the Χ row of `ρπ(x, y, z)`; 5, 6 (free ends): `C_j[x][z] = Σ_{y<5} c_y`, to two D slots; 7: `D_j[x][z]` |
| `keccak8/chi`, a χ row `(·, y', z')` | `64 · planes` | 0–4 (`b`): `χ_x = c_x + c_{x+2} + c_{x+1} c_{x+2}`, role 0 plus `c_7`; 5 (`C_j[x−1][z]`): `D_j[x][z] = c_5 + c_6`, to its Θ row's role 7; 6: spare (pushes 0); 7: ι's cell |
| `keccak8/d` | the last round's D values no Χ row holds | four D units |

Every Keccak value has fan-out one: `24 · 640 · 8 = 122,880` positions a permutation (121,344 for a digest). **ι**:
Χ role 0 pushes `χ_0 + c_7`, and cell 7 pulls a `one` slot where `RC_j[z']` is set at plane 0, else the row's own
role-6 push (0).

**Correctness** (for a witness whose every pull is its push; by induction on the rounds): (1) a Θ row's role 7 holds
the push of the Χ row (or `d` unit) whose role-5 formula is `c_5 + c_6` over the Θ rows `(x − 1, z)` and
`(x + 1, z − 1)`, each a column sum: `D_j[x][z] = C_j[x−1][z] + C_j[x+1][z−1]` exactly; (2) its roles 0–4 push
`A_{j−1} + D_j = b`, which `σ` sends through `ρπ`; a Χ row's roles push `χ ⊕ ι`: round `j`'s outputs are Keccak's
round function of its inputs as polynomials over `K`; (3) inputs are free bits, constants or earlier outputs, so every
value is a bit and the χ formula is `c_x ⊕ (¬c_{x+1} ∧ c_{x+2})`; (4) what no formula reads constrains nothing and is
never needed. **The last round makes only the lanes read** (the state's 5, or `5 + 3k` for a wide draw's challenge
`k`): rounds 0–22 are whole and each plane made reads only lanes of `A_22` that rounds 0–22 constrain; unmade planes
are never read (`Sponge` asserts it).

**Constants** without a setup column: the `one` region (every role's formula the constant 1; 4,096 rows), its rows
filled to a power of two; a `K` constant `c ∉ {0, 1}` packed from ones by the packer (`compile::konst`); `κ = 0`.

**Sponges** (`circuit/keccak.rs`): one fresh sponge a chain call (`Sponge::chain_lanes`, `evm_link::chain`: the 40-byte
state, the data and the padding `0x02 … 0x80` in the first block, zeros in the capacity); later blocks XOR into the
rate, a free bit at its state bit's own slot (`units::Bools::bit_fused`, 2 positions a bit); the state's five lanes
forwarded into the next call, its bytes `16 .. 40` packed into the challenge (`transcript::challenge_of`; a wide one
reads lanes
`2 + 3k … 4 + 3k` of the same output). **Claim hashes**: `Sponge::shake256_lanes` of `"leanPCS-claim"`'s word and the
claim's encoding, one SHAKE256 sponge (padding `0x1F … 0x80`; 770, 746 and 674 bytes at 128 signatures: 17 Keccak-f),
its first five lanes into a five-limb port `ClaimHash(j)`. **Glue** (`units.rs`): packings by Horner windows of 7 bits
and a top window of 3; `E` products and sums on `K`-limbs (`c₀ = a₀b₀ + a₁b₂ + a₂b₁`,
`c₁ = a₀b₁ + a₁b₀ + a₁b₂ + a₂b₁ + a₂b₂`, `c₂ = a₀b₂ + a₁b₁ + a₂b₀ + a₂b₂`), an operand that cannot end at its unit
copied first; free bits (a self-loop and a copy: 2 positions a bit); never-hashed reads (the batch's three end values)
as free cycles bound by the ports.

**Layout** (`layout.rs`): values placed at cells, `σ` derived, blocks padded (`layout::pad_counts`: a region of `c` rows
in `k` aligned blocks; the region whose next digit saves the most rows per added selector pair takes it, looking past
digits that save nothing). **Witness**: replayed per proof from a plan made once per circuit (`circuit::plan`, about
0.01 s), checked against the compiler's. **Fill**: at 128 signatures 15,647,720 positions of `2^24` (93.3%), at 400
15,910,144 (94.8%: 867,072 to spare), at 8 14,392,008; S32 6,217,504 / 6,756,032 / 6,875,072 of `2^23` at 8 / 128 /
400.

## 4. S32: Keccak-f in rows of 32 (Fast-Prover/High-Gas)

`circuit/keccak32.rs`: one row a slice `(·, ·, z)`, where χ of round `j` and θ of round `j + 1` meet.

| region | rows a permutation | cells (pulls) | roles (pushes) |
|---|---:|---|---|
| `keccak32/theta` | 64 (round 0's θ) | `x + 5y`: `A[x, y, z]`; `25 + x`: `C[x][z−1]` | `x + 5y`: `A[x, y] + Σ_{y'} A[x−1, y'] + C[x+1][z−1]` to round 0's row of `ρπ(x, y, z)`; `25 + x`: `C[x][z]` to slice `z + 1` |
| `keccak32/slice` | `23 · 64` | `x + 5y`: `B_j[x, y, z]`; `25 + x`: `C_{j+1}[x][z−1]`; 30: ι's bit | `x + 5y`: `χ[x, y] + Σ_{y'} χ[x−1, y'] + C_{j+1}[x+1][z−1]`; `25 + x`: `C_{j+1}[x][z] = Σ_y χ[x, y]` |
| `keccak32/chi` | `⌈64 · planes / 5⌉` (round 23) | five plane-rows `k`: `5k + x`; `25 + k`: ι's bit | `5k + x`: `χ_x` (+ ι) |

49,152 positions a permutation. **Correctness**, by induction on the rounds: round 0's θ row pulls the previous slice's
column sums and pushes `θ(A)[x, y, z]`, which `σ` sends through ρπ; a slice row pulls `B_j = ρπ(θ(A_{j−1}))` and ι's
bit (a `one` slot where `RC_j[z] = 1`, else a spare zero), so its `χ` is `A_j`, its roles `25 + x` push
`C_{j+1}[x][z]` and its roles `x + 5y` push `θ(A_j)`; the slices' chain is a cycle of rows, not of values.

**The block layout** (what the block fold of §6 needs: every product a formula reads is of two cells of one half of the
row, `0 .. 16` or `16 .. 32`). The table's cells are placed in the row by `keccak32::at`: plane-rows 0, 1, 2 (cells
`0 .. 15`) stay, cell 30 (ι, or a spare) goes to 15, plane-rows 3, 4 to `16 .. 26`, cells `25 .. 30` (the sums, or the
last round's ι bits) to `26 .. 31`, 31 stays. χ's products are inside a plane-row, so inside a half. The glue is D8t's
units; an `E` unit is an aligned block of 8 cells, four to a row (a unit of 6 at cells `12 .. 18` would straddle the
halves). S32 uses 6,217,632 positions of `2^23` at 8 signatures, 6,756,160 at 128, 6,875,200 at 400 (82.0%).

## 5. Public inputs and the claims hashed

The public inputs are π1's 32-byte public input (the frame's `msg`, a four-limb port) and each of π1's claim hashes
(five limbs), which π2's transcript carries first (`Read::Hash`) and the contract puts in the statement. The row counts
are not public (π1's transcript hashes them). In a hashed claim, `C1`'s and `C2`'s roots and answers are the stream's
bits, `F`'s are constants, the coordinates, values and plain round's challenge free bits packed and checked equal to
the elements. **Fallback**: as many claims are hashed as fit (`FIT_LOG_N`): the compiler starts from
`compile::hashed_claims(Rec4) = [0, 1, 2]` and, while the circuit does not fit, drops the last and compiles again; the
fit depends on the recorded graph alone, and the contract, prover and stream read the circuit's own list
(`Circuit::hashed`). A dropped claim's data (its root, distinct elements) go in π2's stream and the contract encodes and
hashes it before π2's three (`F`'s dropped at 128 signatures: 842 B, 58,888 gas, `dropped_claim_end_to_end`). The real
shapes hash all three.

## 6. π2's PIOP

**The linear copy argument with virtual pushes.** With `α, γ` drawn after `W`,

`h(x) = w(x)/(α + x) + (P_v(x) + κ(x))/(α + σ(x))` on `V`, and `Σ_V h = c(α) := Σ_J F_J/(α + τ_J)`

over the ports of nonzero public value `F_J`. The poles are `V ∪ T`, all distinct; the residue at `ℓ ∈ V` is
`w(ℓ) + push(σ⁻¹ ℓ)`, at `τ_J` the hole's push `+ F_J`: the sum is `c(α)` identically iff every pull is its push,
every hole zero and every port pushes its public value. No multiset argument, no committed `P`.

**The identity**, `D = (α + x)(α + σ)`: `Z q = h D + w(α + σ) + (P_v + κ)(α + x)`, `q` below `2N` with `P_v`
uncommitted. **The sum by the layout**: the prover commits `H = mul_x(h) = x h'`, `h' = h + c(α) L_0`,
`L_0 = Z/x`, `Σ_V h' = 0`; the verifier reads `h(t) = h'(t) + c(α) w_m(t)/t`.

**Commitments**: `W` (`w`, `2^m` words, basis `B`); the setup (`σ`'s `B` coefficients alone, `2^m` words; root and
answer are contract constants); `Q` (sixteen slots of `N`, `slot = b_0 + 2 b_1 + 4 limb`: `H` at `(0, 0)`, `q`'s
digits at `(1, 0)` and `(0, 1)`, `G` zero at `(1, 1)`, limbs 0..2, limb code 3 zero; the leading `11N` words
committed, novel basis).

**Transcript** `leanvm-rec-pi2v12` (S32: `leanvm-rec-pi2v12-block`), π1's chain with a 40-byte state ([`pi1.md`](pi1.md)
§4, `evm_link::chain`): the seed the chain's state of `NAME ‖ IV ‖ resolved claim`; π1's claim hashes (five big-endian
words each); `W`'s root and answer; `α, γ` (one hash, a wide draw of two: its rate's bytes `16 .. 40` and `40 .. 64`);
`Q`'s root and answer; `t`; then (D8t) the `2^r` fold values `w(t + ω_k)` and `σ(t)`, and `ρ` (S32: the block fold's
stream, below). The IV, a code constant: the chain's state of
`"leanvm-rec-iv-v7" ‖ π1's contract IV ‖ setup root ‖ its answer ‖ the circuit's digest ‖ log_n` (`prover::iv`; the
digest binds the rows' width, regions, blocks, formulas, `σ`: in S32, the block layout). The circuit's digest
(`Circuit::digest`) is a Keccak-256, and π1's contract IV takes leanVM's 32-byte program IV, so the IV binds the width,
the layout and the program at `2^128` collision resistance, not `2^160`. The contract computes the chain with EIP-8563's
`KECCAKF1600` (`evm_link::sponge::Sponge::with_domain`; the state kept in place between hashes, the data absorbed from
calldata, `leanvm_statement::evm::codegen::chain_code`).

**The verifier at `t`** (`pi2::verifier::reduce`): the digits; the row's cells from the fold values (siblings share a
product: `ω_{2k+1} = ω_{2k} + 1`); the groups' indicator fractions; `P_v(t) + κ(t) = v_0 + w_m A/B`; `c(α) = C_n/C_d`;
`R = c(α)(w_m/t) c_h + v_0(α + σ(t)) + (P_v(t) + κ(t))(α + t)`, `c_h = (α + t)(α + σ(t))`; `c_h h'(t) + w_m q(t) = R`
is the claim on `Q`. One inversion (`w_m Y_1 Y_2 B C_d c_h` nonzero required).

**π2's claims** (after π1's in the statement): `W` at `(ρ, ρ², ρ⁴, w_3, …, w_{m−1})`, value the row's fold (degree 7
in `ρ`); the setup at `t`'s digits, value `σ(t)` (the setup honest: exact, no challenge); `Q` at
`(u, z_0, z_1, y_0, y_1)`, the identity's value.

**S32's block fold** (`verifier::reduce_block`, `prover::block_fold`; transcript `leanvm-rec-pi2v12-block`). In rows
of 32 the 32 fold values cost 768 B; everything the identity reads of the cells is one number `Θ = X v_0 + Y A(v)`,
`X = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`, so `num_1 = w_m c_h C_n B + Θ`. The halves of the row are the
cosets `t + V_4` and `t + β_4 + V_4`, whose 16 cells each are linear in `b(X)_κ = ĝ(κ, X) = a_κ + X (a_κ + a_{κ+16})`
at `X = w_4` and `w_4 + 1` (`a` the fold values, `ĝ` the multilinear `W`'s claims evaluate at `(·, w_5, …)`). With
every product in one half (§4), `Θ = Θ⁽⁰⁾(b(w_4)) + Θ⁽¹⁾(b(w_4 + 1)) + Θᶜ`: a sum over the two points of a line.
With `u(μ)` the row's 32 cells made of `b(w_4 + μ)` (both halves from the same 16 values, each by its own subtree:
`verifier::block_cells`), `p = (1 + μ) u` on the first half and `μ u` on the second, `q = u`, and the formulas'
constants weighed `1 + μ` (`verifier::pushes_weighted`),

`P(μ) = X p_0 + Y A(p, q)` is a cubic with `P(0) + P(1) = Θ`

(at `μ = 0` the first half's cells are the true ones and the second half's terms vanish, at `μ = 1` the reverse, and
the constants' weights add to one). After `t` the stream is `P`'s four coefficients (`Θ = c_1 + c_2 + c_3`), a
challenge `x`, the 16 values `b(w_4 + x)`, then `ρ`: 20 values. The verifier evaluates `X p_0 + Y A(p, q)` at `μ = x`
from the 16 values and **solves `P(x) = X p_0 + Y A(p, q)` for `σ(t)`** (it is affine in it; `p_0 = 0` is rejected as
degenerate); `σ(t)` is not sent, the setup's claim asserts the solution. Claims: `W` at
`(ρ, ρ², ρ⁴, ρ⁸, w_4 + x, w_5, …)`, value the 16 values' fold (degree 15 in `ρ`), the setup, `Q`: six in the
statement. Indicators by runs (`verifier::IndicatorRun`): a group's pairs whose roles form a coset `k + R` sum to
`c_R/Z_R(X)` in `dim R` products. `Spec::with_fold` asserts the layout (`Spec::block_diagonal`).

## 7. Soundness

Bits are the worst case over every adversary and every number of calls `T`, as `−log₂ sup min(1, ε)/T`. Each
commitment's out-of-domain answer singles out one element of leanPCS's level-0 list ([`pcs.md`](pcs.md) §3), fixed
before the challenges drawn after the commitment enters the transcript: fix `W`'s and `Q`'s, and charge each round over
it alone. An adversary may name a commitment before asking its point: then the element is decided by coordinates drawn
later, and a coordinate making some list element fit an answer already named is an event of its own, `L/|E|` a
commitment and coordinate; a coordinate making two list elements agree, `C(L, 2)/|E|` (the Lean's `collBad`, `lateBad`).
The rounds below are a query's error (`params/leanvm_rec_params.py`): the rounds alone, not a security level.

1. **The values at `t`.** D8t: `W`'s claim binds the row's cells (degree 7 in `ρ`, `ρ` after them); the setup's
   claim makes `σ(t)` exact; `κ(t)` is the verifier's. S32: `ρ` is drawn after the 16 values and `W`'s claim is a
   polynomial identity of degree 15 in `ρ`, so the values are `b(w_4 + x)` of `W`'s list element but with `15/|E|`.
   Then the `σ(t)` the verifier solves for is the one for which the sent `P(x)` equals the true cubic's value at `x`;
   the setup's claim holds only if it is the true `σ(t)` (the setup is a fixed table), so the sent `P` agrees with the
   true cubic at `x`, drawn after it: `P` is the true cubic but with `3/|E|`, and `Θ = P(0) + P(1)` is the true `Θ`.
   One claim on `W`: no term for two claims by one table.
2. **The identity as polynomials** (`t`): times `c_h²` the claim reads `I(t) = 0` for
   `I = D² H + x Z D A + x² Z³ G + x D R`, fixed before `t`, degree `≤ 4N + 1`.
3. **The layout lemma**: at `x = 0` every term but `D² H` vanishes, so `H(0) = 0` (unless `α ∈ V ∪ T`); `h' = H/x`
   has degree `≤ N − 2` and `Σ_V h' = 0`; on `V`, `D h' = R`, i.e. `h D = w(α + σ) + (P_v + κ)(α + x)` with
   `Σ_V h = c(α)`. A layout weighing a free slot by `Z` against `H` would let a dishonest port through (`G` absorbing
   the sum's error); this one weighs `G` by `x² Z³` (the negative control `identity_relations` in `tests/pi2.rs`).
4. **The copy argument** (`α, γ`): if `w` is not a witness some residue is nonzero, and `F(α) = 0` has probability
   `≤ (N + J)/|E|`, plus `(N + J)/|E|` for `α ∈ V ∪ T` and `1/|E|` for `γ`. One hash draws both: its bad answers are
   those whose `α` is bad at every `γ`, and, at any other `α`, those whose `γ` is bad at it, so the errors add as for
   two hashes, and the round is one hash. The three-limb fingerprint is injective
   on `K`-valued limbs only, so `W`'s list element must be `K`-valued on `V`: it is, since leanPCS's leaves are
   `K`-words and at rate 1/2 an `E`-codeword within the proximity radius of a `K`-valued word agrees with it on more
   than `k` positions.

| round | error | D8t | S32 |
|---|---|---:|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/|E|` | 167.0 | 168.0 |
| `t`: `I`, degree `≤ 4N + 1` | `(4N + 1)/|E|` | **166.0** | **167.0** |
| S32: the block fold's round, degree 3 | `3/|E|` | | 190.4 |
| `ρ`: `W`'s fold (D8t, degree 7; S32, the half row, degree 15) | `7/|E|`, `15/|E|` | 189.2 | 188.1 |

Charged over the lists instead (`listHi`, `L_W L_Q` = 825 · 277 in D8t, 824 · 414 in S32), `t`'s round would be at
148.2 and 148.6 bits.

**π2's rounds: `2^-164.0` a query (D8t), `2^-165.0` (S32), over two words a commitment (the out-of-domain answer's
survivor in each of the word's two readings, as the Lean charges it, [`formal/README.md`](../formal/README.md)), with
the out-of-domain events; with the openings, `2^-160` a query charged once: 159.91 and 159.96 bits.** The circuit binds
Keccak-f[1600] exactly (§3, §4). **The composition**: off an `h40` collision the statement's claims are π1's three as
its verifier leaves them and π2's three ([`frame.md`](frame.md) §4); π2's knowledge soundness gives a π1 transcript on
which π1's verifier (its graph, the chain bit for bit) outputs them; the block proves them, and π1's soundness applies.
The errors add: π2's, and π1-rec4's as π2's circuit runs it, by its recorded graph. The graph differs from π1's verifier
only if `t` is a root of `Z_bad = (y_0 + X)(y_0 + p_0)`, of degree `2^(κ+1)` (`2^16` at 128 signatures; the Lean bounds
it by `2^17`), about `2^-174` a query. **The recursion's rounds**: 158.94 bits at 128 signatures in D8t, 158.96 in S32
(`params/`), π2's and π1's openings the limit. What the Lean proves is a reduction (`Security.Recursion`): a break is
π2's (`pi2Bound`: its rounds summed, `(2^29 + 2^18)/2^192` a call with two words a commitment (as above) and the
out-of-domain events, `3 · 2^-160` for the extraction of π2's own three openings (the frame's last three) and the
setups', and the collisions `(Q + 2^42)²/2^315`; **157.11 bits** in both folds), π1 broken by its recorded graph with
Keccak-f[1600] as its Fiat–Shamir, or an `h40` collision at Keccak-f[1600]; the last two are at a fixed function, and no
theorem bounds them. The first's random-permutation analogue is proved (`Security.Pi1.RecordedKnowledgeSoundness`,
`ksBound + hazardBound`, the rounds summed: **155.63 bits**), for programs whose last instruction is not a `JUMP`;
taking it for the π1 term is the Fiat–Shamir heuristic, as for π1 on its own
([`formal/README.md`](../formal/README.md)): the recursion at about 155.4 bits, the openings' extraction and the
collisions the limit. Both layers are random-oracle Fiat–Shamir over one chain with a 40-byte state, whose
collisions cost about one bit (π2 158.36 → 157.11 bits, [`formal/README.md`](../formal/README.md)); the statement's
`h40` (SHAKE256-320) at 160.0 bits.

**Completeness**: nonzero requirements (`t ∉ V`, `Y_1`, `Y_2`, `c_h`, `B`, `C_d`; S32 also `p_0 = (1 + x) u_0`), below
`2^-160` in all.

## 8. The contract, gas, capacity

The contract is the recorded Rust verifier compiled by `evm_link` (`pi2::contract`): input the resolved claim (`0x20 ‖
0x20 ‖ piop ‖ bytes(12) ‖ public input`, 66 B) and the transcript (D8t 464 B: π1's claim hashes 120, `W`'s and `Q`'s
commitments 128, the 8 fold values and `σ(t)` 216; S32 728 B, its 20 values 480); it reverts on another length, on
value, on lengths other than `32, 32`, on a nonempty `piop_key`; it returns `pcs_statement` of the six claims. Code:
10,188 B at 8 signatures, 10,573 at 128, 10,713 at 400 (D8t); 18,940 / 19,045 / 18,940 (S32), under EIP-170. D8t's
frames are floor-bound, 570 B and 41,480 gas at 8, 128 and 400 signatures alike; S32's 834 B are not: 59,865 gas at 8
and 400 signatures, 60,089 at 128 (the floor 58,376; at a PIOP address of 20 nonzero bytes: each zero byte of the claim
saves 12). On EIP-8563's `KECCAKF1600` (`evm_link::sponge::Sponge`: the chain's state kept in place, the message
absorbed from calldata), the transcript's chain takes 1,452 gas of execution in S32 and 936 in D8t (one hash for `α, γ`, its wide word copied
out of the sponge right after the permutation: `codegen`'s `WideWord`); the
statement (three claims written and hashed, the statement's `h40`) about 5,000.

**Capacity**: π2's `2^24` positions (S32's `2^23`) hold π1-rec4 at 400 signatures (94.8% in D8t); past it the
compiler drops claim hashes, the last first. `2^22` is out of reach (below one position a bit and round).

## 9. Tests
-  - `lib`: the sponges (`circuit::tests`): the chain's and SHAKE256's, their state and rate lanes on random inputs
  against `evm_link::chain` and SHAKE256, in D8t's and S32's rows (`sponges_on_random_inputs`,
  `s32_sponges_on_random_inputs`); SHAKE256-320 against known answers (in both widths) and at every length to 420 bytes
  and π1's claims' lengths (`shake320_known_answers`, `shake320_at_all_lengths`); the rows a permutation
  (`d8_rows_a_permutation`, `s32_rows_a_permutation`); indicators, `Q`'s slots, `mul_x`.
- `tests/circuit.rs` (real π1-rec4 proofs, D8t): `Circuit::check` holds, the public calls are the vector's
  claims, every digest and element is `eval::evaluate`'s, mutations caught, claims dropped last first at smaller
  bounds. `tests/circuit_audit.rs` (ignored; D8t and S32 at 8, 128, 400): the witness from the circuit's description
  alone by an independent evaluator, every role's formula against an independent transcription, targeted wrong
  pushes at every Keccak role rejected at their slot, the claim hashes `h40` of independently encoded claims on real,
  flipped and random streams. `tests/compile_rejects.rs`, `tests/witness_plan.rs`.
- `tests/d8t_attacks.rs`: the PIOP in D8t's rows against attacks on the Keccak regions (ι skipped, padding ones,
  constants, a raw change at every role).
- `tests/pi2.rs` (synthetic circuits of rows of 16, both folds; the block fold's on `synth::small_block`, its products
  in halves): honest claims hold and their openings verify; a broken copy, formula, hole or public element leaves a
  false claim; the copy sum from the layout and its negative control; `block_fold_rejects_a_false_theta` (a false
  `Θ`, a broken witness, both, every value after `t` changed: a false claim each); `P(0) + P(1) = Θ` against the
  cells' cube formula, with constants and γ in the factors, and a product across the halves breaking it and refused;
  the contract = the Rust verifier word for word, the degenerate `p_0 = 0` rejected by both.
- `tests/pi2_real.rs` (ignored; `PI2_VECTOR`, `PI2_ROWS`): `real_gas`; `real_end_to_end` and
  `dropped_claim_end_to_end`: π2's openings verified by `lean_pcs_verifier`, the contract's statement
  `pcs_statement` of exactly the claims the openings prove, `LEANPCS_VERIFIER` accepting with exactly its
  `limits.execution`, claims swapped, changed, missing or appended giving another statement, every calldata byte
  flipped at bits 0 and 7 rejected, the frame's attacks rejected; pinned (stream, roots, openings, bytecode, gas) at
  8 and 128 signatures for both widths. `tests/review_recursion.rs`: every false statement leaves a false claim on `Q`.
- `tests/pipeline.rs` (ignored): trace → π1 → π2, timed, its prints pinned ([`prover.md`](prover.md)).
