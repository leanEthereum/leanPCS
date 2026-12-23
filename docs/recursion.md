<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The recursion: π2v10

π2 is a univariate quotient SNARK proving that π1-rec4's verifier ([`pi1.md`](pi1.md)), without its PCS openings,
accepts and outputs its three PCS claims, and computes their hashes `h40("leanPCS-claim", c)`. Its contract is the
PIOP contract of a leanPCS proof frame ([`frame.md`](frame.md)) and returns `pcs_statement` of π1's claims and π2's.
Two variants of π2's circuit, the same PIOP: **2.a, D8t** (rows of 8 at `N = 2^24`, gas-optimized, the default) and
**2.b, S32** (rows of 32 at `2^23` with the sumcheck fold, prover-optimized; `PI2_ROWS=32`,
`compile::S32_LOG_WIDTH`, `verifier::Fold::Sumcheck`). Figures: `AGENTS.md`, "Numbers". Code: `crates/leanvm/rec`
(`circuit`: the compiler; `pi2`: the PIOP's prover, verifier, contract; `pipeline`; `eval`).

## 1. π1's verifier as a graph

π1's verifier, run on the recorder's symbol (`leanvm_statement::evm::record`), is a hash-consed graph: the stream's
reads; the Keccak-256 chain (`Hash(state, from, to)`; `Low`, its low 192 bits; `Narrow`, its low 160; `Wide(hash, k)`,
challenge `k` of the rate); `E`'s `Add`, `Mul`, constants; bit fields of the row counts; the ring kernel; the checks
(against zero: nothing is inverted); the claims' words. This graph is what π2's circuit proves. `src/eval.rs`
evaluates every node on a real proof: on the committed vectors the graph writes exactly their claims, every check
holds, and a flipped stream byte breaks them. At 128 signatures: 60 Keccak-256 calls, 107 Keccak-f, a 9,296-byte
stream; the claims' three hashes add 20 Keccak-f (127 in π2's circuit; 129 at 400 signatures).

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

## 3. D8t: Keccak-f in rows of 8 (2.a)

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
never needed. **The last round makes only the lanes read** (the digest's 4, or `4 + 3k` for a wide draw's challenge
`k`): rounds 0–22 are whole and each plane made reads only lanes of `A_22` that rounds 0–22 constrain; unmade planes
are never read (`Sponge` asserts it).

**Constants** without a setup column: the `one` region (every role's formula the constant 1; 4,096 rows), its rows
filled to a power of two; a `K` constant `c ∉ {0, 1}` packed from ones by the packer (`compile::konst`); `κ = 0`.

**Sponges** (`circuit/keccak.rs`): one fresh sponge a Keccak-256 call (the 32-byte state, the data and the padding in
the first block, zeros in the capacity); later blocks XOR into the rate, a free bit at its state bit's own slot
(`units::Bools::bit_fused`, 2 positions a bit); the digest's lanes forwarded into the next call and packed into the
challenge (`transcript::challenge_of`; a narrow one packs limb 2 from 32 bits; a wide one reads lanes `1 + 3k … 3 + 3k`
of the same output). **Claim hashes**: `Sponge::k320` of `"leanPCS-claim"`'s word and the claim's encoding, the two
Keccak-256 sharing every block but the last (751, 727 and 655 bytes at 128 signatures: 20 Keccak-f), into a five-limb
port `ClaimHash(j)`. **Glue** (`units.rs`): packings by Horner windows of 7 bits and a top window of 3; `E` products
and sums on `K`-limbs (`c₀ = a₀b₀ + a₁b₂ + a₂b₁`, `c₁ = a₀b₁ + a₁b₀ + a₁b₂ + a₂b₁ + a₂b₂`,
`c₂ = a₀b₂ + a₁b₁ + a₂b₀ + a₂b₂`), an operand that cannot end at its unit copied first; free bits (a self-loop and a
copy: 2 positions a bit); never-hashed reads (the batch's three end values) as free cycles bound by the ports.

**Layout** (`layout.rs`): values placed at cells, `σ` derived, blocks padded (`layout::pad_counts`: a region of `c` rows
in `k` aligned blocks; the region whose next digit saves the most rows per added selector pair takes it, looking past
digits that save nothing). **Witness**: replayed per proof from a plan made once per circuit (`circuit::plan`, about
0.01 s), checked against the compiler's. **Fill**: at 128 signatures 16,025,416 positions of `2^24` (95.5%), at 400
16,289,000 (97.1%), at 8 14,771,440.

## 4. S32: Keccak-f in rows of 32 (2.b)

`circuit/keccak32.rs`: one row a slice `(·, ·, z)`, where χ of round `j` and θ of round `j + 1` meet.

| region | rows a permutation | cells (pulls) | roles (pushes) |
|---|---:|---|---|
| `keccak32/theta` | 64 (round 0's θ) | `x + 5y`: `A[x, y, z]`; `25 + x`: `C[x][z−1]` | `x + 5y`: `A[x, y] + Σ_{y'} A[x−1, y'] + C[x+1][z−1]` to round 0's row of `ρπ(x, y, z)`; `25 + x`: `C[x][z]` to slice `z + 1` |
| `keccak32/slice` | `23 · 64` | `x + 5y`: `B_j[x, y, z]`; `25 + x`: `C_{j+1}[x][z−1]`; 30: ι's bit | `x + 5y`: `χ[x, y] + Σ_{y'} χ[x−1, y'] + C_{j+1}[x+1][z−1]`; `25 + x`: `C_{j+1}[x][z] = Σ_y χ[x, y]` |
| `keccak32/chi` | `⌈64 · planes / 5⌉` (round 23) | five plane-rows `k`: `5k + x`; `25 + k`: ι's bit | `5k + x`: `χ_x` (+ ι) |

49,152 positions a permutation. **Correctness**, by induction on the rounds: round 0's θ row pulls the previous slice's
column sums and pushes `θ(A)[x, y, z]`, which `σ` sends through ρπ; a slice row pulls `B_j = ρπ(θ(A_{j−1}))` and ι's
bit (a `one` slot where `RC_j[z] = 1`, else a spare zero), so its `χ` is `A_j`, its roles `25 + x` push
`C_{j+1}[x][z]` and its roles `x + 5y` push `θ(A_j)`; the slices' chain is a cycle of rows, not of values. The glue is
D8t's units, four to a row. 6,359,168 positions of `2^23` at 8 signatures.

## 5. Public inputs and the claims hashed

The public inputs are π1's 32-byte public input (the frame's `msg`, a four-limb port) and each of π1's claim hashes
(five limbs), which π2's transcript carries first (`Read::Hash`) and the contract puts in the statement. The row counts
are not public (π1's transcript hashes them). In a hashed claim, `C1`'s and `C2`'s roots and answers are the stream's
bits, `F`'s are constants, the coordinates, values and plain round's challenge free bits packed and checked equal to
the elements. **Fallback**: as many claims are hashed as fit (`FIT_LOG_N`): the compiler starts from
`compile::hashed_claims(Rec4) = [0, 1, 2]` and, while the circuit does not fit, drops the last and compiles again; the
fit depends on the recorded graph alone, and the contract, prover and stream read the circuit's own list
(`Circuit::hashed`). A dropped claim's data (its root, distinct elements, narrow challenges as their low 20 bytes) go
in π2's stream and the contract encodes and hashes it before π2's three (`F`'s dropped at 128 signatures: 794 B,
55,816 gas, `dropped_claim_end_to_end`). The real shapes hash all three.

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

**Transcript** `leanvm-rec-pi2v10` (2.b: `leanvm-rec-pi2v10-sumcheck`): the seed `keccak256(NAME ‖ IV ‖ resolved
claim)`; π1's claim hashes (five big-endian words each); `W`'s root and answer; `α, γ`; `Q`'s root and answer; `t`;
then (D8t) the `2^r` fold values `w(t + ω_k)` and `σ(t)`, and `ρ`. The IV, a code constant:
`keccak("leanvm-rec-iv-v4" ‖ π1's contract IV ‖ setup root ‖ its answer ‖ the circuit's digest ‖ log_n)`
(`prover::iv`; the digest binds the rows' width, regions, blocks, formulas, `σ`).

**The verifier at `t`** (`pi2::verifier::reduce`): the digits; the row's cells from the fold values (siblings share a
product: `ω_{2k+1} = ω_{2k} + 1`); the groups' indicator fractions; `P_v(t) + κ(t) = v_0 + w_m A/B`; `c(α) = C_n/C_d`;
`R = c(α)(w_m/t) c_h + v_0(α + σ(t)) + (P_v(t) + κ(t))(α + t)`, `c_h = (α + t)(α + σ(t))`; `c_h h'(t) + w_m q(t) = R`
is the claim on `Q`. One inversion (`w_m Y_1 Y_2 B C_d c_h` nonzero required).

**π2's claims** (after π1's in the statement): `W` at `(ρ, ρ², ρ⁴, w_3, …, w_{m−1})`, value the row's fold (degree 7
in `ρ`); the setup at `t`'s digits, value `σ(t)` (the setup honest: exact, no challenge); `Q` at
`(u, z_0, z_1, y_0, y_1)`, the identity's value.

**2.b's sumcheck fold** (`verifier::reduce_sumcheck`, `prover::sumcheck_fold`). In rows of 32 the 32 fold values cost
768 B; everything the identity reads of the cells is one number `Θ = X v_0 + Y A(v)`,
`X = t C_d B (σ(t) + t)`, `Y = t C_d w_m (α + t)`, so `num_1 = w_m c_h C_n B + Θ`. In the fold values
(`a_k = ĝ(k)`, `ĝ` the multilinear `W`'s claims evaluate at `(·, w_5, …)`), `Θ` is a quadratic form; the stream
after `t` is a sumcheck of `F(k_1, k_2) = M'(k_1, k_2) a_{k_1} a_{k_2} + L'(k_1) a_{k_1}[k_2 = 0] + Θ_0[k_1 = k_2 = 0]`
over `{0,1}^{10}`, every round of degree 2 (round 0 sends `c_0, c_1, c_2` and defines `Θ = c_1 + c_2`, the others
`c_0, c_2`), then `g_i = ĝ(r_i)/eq(0, r_i)` for the point's halves. The last round's check reads the pushes' fraction
with its atoms substituted (`verifier::pushes_bilinear`) and is affine in `σ(t)`, which is **solved for**, not sent;
the setup's claim asserts the solution. Claims: `W` at `(r_1, w_5, …)`, the setup, `Q`, `W` at `(r_2, w_5, …)`: seven
in the statement. Indicators by runs (`verifier::IndicatorRun`): a group's pairs whose roles form a coset `k + R` sum
to `c_R/Z_R(X)` in `dim R` products.

**An option: the sumcheck fold with one claim on `W`** (`Fold::SumcheckOne`, `Spec::with_sumcheck_fold`;
`PI2_FOLD=one` in the tests and benchmarks; transcript `leanvm-rec-pi2v10-sumcheck-one`; not 2.b, whose proofs are
unchanged; [`notes/x6h-agg.md`](../notes/x6h-agg.md)).
The first five rounds bind `k_2` to `r_2`; what is left to sum is linear in the `a_{k_1}`, with `ĝ(r_2)` its only other
unknown. The prover sends `g_2 = ĝ(r_2)/eq(0, r_2)` there (not at the end), the verifier draws `λ` and adds `λ ĝ(r_2)`
to the running sum, and the last five rounds run on `F(k_1, r_2) + λ eq(r_2, k_1) a_{k_1}`
(`Σ_k eq(r_2, k) a_k = ĝ(r_2)`): they prove the claim at `r_2` with the sum. The last round's check gains
`λ eq(r_1, r_2) ĝ(r_1)` and is solved for `σ(t)` as before. The same 23 values, so the same 906 B and 62,984 gas
(PIOP 39,243; 18,392 B of code at 8 signatures); **claims: `W` at `(r_1, w_5, …)`, the setup, `Q`: six in the
statement**, one opening fewer for the prover and for the aggregation. Soundness, for `W`'s list element `ĝ`: a false
`Θ` leaves a false sum after five rounds (`10/|E|`); then a false `g_2` makes the batched sum false but for one `λ`
(`1/|E|`), a true one leaves it false; the last five rounds (`10/|E|`) end in `W`'s claim: `21/|E|` over `L_W L_Q`,
169.2 bits, and no term for two claims on one table. π2 stays at 148.62 bits (`params/leanvm_rec_params.py`).

## 7. Soundness

As `Q/ε` at `Q = 2^64`, leanPCS's lists `listHi` (`params/leanvm_rec_params.py`). Fix `W`'s and `Q`'s list elements.

1. **The values at `t`.** D8t: `W`'s claim binds the row's cells (degree 7 in `ρ`, `ρ` after them); the setup's
   claim makes `σ(t)` exact; `κ(t)` is the verifier's. 2.b: the sumcheck's 10 rounds show the `Θ` used is the list
   element's (`20/|E|`), given the last round with `g_i e_i = ĝ(r_i)`, which `W`'s two claims assert; they must be
   answered by one list member, which leanPCS's out-of-domain answer gives ([`pcs.md`](pcs.md) §3; without it the
   `t` round's union over `L_W² L_Q` would give 138.9 bits). Solving for `σ(t)` changes nothing: the verifier accepts
   iff the check that reads `σ(t)` would with the true value, and the honest setup's claim holds iff the solution is it.
2. **The identity as polynomials** (`t`): times `c_h²` the claim reads `I(t) = 0` for
   `I = D² H + x Z D A + x² Z³ G + x D R`, fixed before `t`, degree `≤ 4N + 1`.
3. **The layout lemma**: at `x = 0` every term but `D² H` vanishes, so `H(0) = 0` (unless `α ∈ V ∪ T`); `h' = H/x`
   has degree `≤ N − 2` and `Σ_V h' = 0`; on `V`, `D h' = R`, i.e. `h D = w(α + σ) + (P_v + κ)(α + x)` with
   `Σ_V h = c(α)`. A layout weighing a free slot by `Z` against `H` would let a dishonest port through (`G` absorbing
   the sum's error); this one weighs `G` by `x² Z³` (the negative control `identity_relations` in `tests/pi2.rs`).
4. **The copy argument** (`α, γ`): if `w` is not a witness some residue is nonzero, and `F(α) = 0` has probability
   `≤ (N + J)/|E|`, plus `(N + J)/|E|` for `α ∈ V ∪ T` and `1/|E|` for `γ`. The three-limb fingerprint is injective
   on `K`-valued limbs only, so `W`'s list element must be `K`-valued on `V`: it is, since leanPCS's leaves are
   `K`-words and at rate 1/2 an `E`-codeword within the proximity radius of a `K`-valued word agrees with it on more
   than `k` positions.

| round | error | D8t (`L_W` 825, `L_Q` 277) | S32 2.b (`L_W` 824, `L_Q` 414) |
|---|---|---:|---:|
| copy argument `(α, γ)` | `(2N + 2J + 1)/|E|` over `L_W` | 157.3 | 158.3 |
| `t`: `I`, degree `≤ 4N + 1` | over `L_W L_Q` | **148.2** | **148.6** |
| `ρ`: `W`'s fold (D8t, degree 7) / the sumcheck (2.b, `20/|E|`) | over `L_W L_Q` | 171.4 | 169.3 |
| 2.b: `W`'s two claims by one table | `C(L_W, 2) n/|E|` | | ≈169.1 |

**π2: 148.20 bits (D8t), 148.62 (S32).** The circuit binds Keccak-f[1600] exactly (§3, §4). **The composition**:
off an `h40` collision the statement's claims are π1's three as its verifier leaves them and π2's three
([`frame.md`](frame.md) §4); π2's knowledge soundness gives a π1 transcript on which π1's verifier (its graph,
Keccak-256 bit for bit) outputs them; the block proves them, and π1's soundness applies. The errors add (π2's, π1-rec4's
and the recorded graph's merge hazard, `2^16/|E|` a query): **the recursion is π1-rec4's 139.61 bits** at 128
signatures (137.63 at 8, 140.77 at 400), π1's narrow batch the limit. Both layers are random-oracle Fiat–Shamir over
Keccak-256 at 128 bits; the statement at 160.

**Completeness**: nonzero requirements (`t ∉ V`, `Y_1`, `Y_2`, `c_h`, `B`, `C_d`; 2.b also `p̂_0`, `e_1 e_2`), below
`2^-160` in all.

## 8. The contract, gas, capacity

The contract is the recorded Rust verifier compiled by `evm_link` (`pi2::contract`): input the resolved claim
(`0x20 ‖ 0x20 ‖ piop ‖ bytes(12) ‖ public input`, 66 B) and the transcript (D8t 464 B: π1's claim hashes 120, `W`'s
and `Q`'s commitments 128, the 8 fold values and `σ(t)` 216; 2.b 800 B); it reverts on another length, on value, on
lengths other than `32, 32`, on a nonempty `piop_key`; it returns `pcs_statement` of the six (2.b: seven) claims. Code:
8,584 B at 8 signatures, 9,787 at 128, 10,102 at 400 (D8t); 18,586 / 18,691 (2.b), under EIP-170. Every frame is
floor-bound: 570 B and 41,480 gas (D8t), 906 B and 62,984 (2.b), at 8, 128 and 400 signatures alike.

**Capacity**: π2's `2^24` positions (S32's `2^23`) hold π1-rec4 at 400 signatures (97.1% in D8t); past it the
compiler drops claim hashes, the last first. `2^22` is out of reach (below one position a bit and round).

## 9. Tests

- `lib`: the sponge in both widths (Keccak-256 at every length, wide-draw lanes, `K320` at every length, rows a
  permutation), indicators, `Q`'s slots, `mul_x`.
- `tests/circuit.rs` (real π1-rec4 proofs, D8t): `Circuit::check` holds, the public calls are the vector's
  claims, every digest and element is `eval::evaluate`'s, mutations caught, claims dropped last first at smaller
  bounds. `tests/circuit_audit.rs` (ignored; D8t and S32 at 8, 128, 400): the witness from the circuit's description
  alone by an independent evaluator, every role's formula against an independent transcription, targeted wrong
  pushes at every Keccak role rejected at their slot, the claim hashes `h40` of independently encoded claims on real,
  flipped and random streams. `tests/compile_rejects.rs`, `tests/witness_plan.rs`.
- `tests/d8t_attacks.rs`: the PIOP in D8t's rows against attacks on the Keccak regions (ι skipped, padding ones,
  constants, a raw change at every role).
- `tests/pi2.rs` (synthetic circuits, both folds): honest claims hold and their openings verify; a broken copy,
  formula, hole or public element leaves a false claim; the copy sum from the layout and its negative control;
  `sumcheck_fold_rejects_a_false_theta`; the contract = the Rust verifier word for word. The one-claim option:
  `small_d16v_sumcheck_one`, `contract_d16v_sumcheck_one`, `sumcheck_one_rejects_a_false_folded_claim` (a prover
  sending a false `ĝ(r_2)`, or a false `Θ` and the `ĝ(r_2)` that absorbs its error, is accepted with `W`'s claim
  false; a false `Θ` alone; every value after `t` changed).
- `tests/pi2_real.rs` (ignored; `PI2_VECTOR`, `PI2_ROWS`): `real_gas`; `real_end_to_end` and
  `dropped_claim_end_to_end`: π2's openings verified by `lean_pcs_verifier`, the contract's statement
  `pcs_statement` of exactly the claims the openings prove, `LEANPCS_VERIFIER` accepting with exactly its
  `limits.execution`, claims swapped, changed, missing or appended giving another statement, every calldata byte
  flipped at bits 0 and 7 rejected, the frame's attacks rejected; pinned (stream, roots, openings, bytecode, gas) at
  8 and 128 signatures for both widths. `tests/review_recursion.rs`: every false statement leaves a false claim on `Q`.
- `tests/pipeline.rs` (ignored): trace → π1 → π2, timed, its prints pinned ([`prover.md`](prover.md)).
