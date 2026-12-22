# Night note `mgas`: the membership proof's on-chain gas

Goal: cut the ZK Merkle membership proof's (v5z) gas, 37,312 on the base branch `night-opt`, without slowing the
prover by more than ~5% on 8 AVX2 cores, keeping zero knowledge and ~128-bit soundness. Result: **v5c, 35,776 gas
(−1,536, −4.1%), the prover unchanged** (AVX2 8 P-cores 2.312 s against 2.313 s, 4.34 GiB both). The rest of this
note explains where the gas goes, why the family the proof belongs to has little more to give, and the dead ends.

**Status (2026-12-21).** v5c's protocol is current: since the proof-frame model it is the PIOP of membership **v5d**
(`eipfaithful.md`: a frame of 386 B, 29,704 gas). The gas figures here (37,312, 35,776) are of the frame-of-claims
model with per-claim payloads and `pcs_gas = 5,000 + 1,000` a claim (then 27,656 with `listhash.md`), all history.

## 1. Where the 337 bytes and the three claims come from (base)

The transaction is floor-bound: `gas = max(standard, floor)`, `floor = 64 · (calldata + frame) + pcs_gas`,
`pcs_gas = 5,000 + 1,000 · claims`, the frame of PCS claims `1 + 40 · claims` bytes. So a calldata byte costs 64, a
claim `40 · 64 + 1,000 = 3,560`, a revealed element of `E` (24 B) 1,536, a commitment in calldata (root 40 B and
out-of-domain answer 24 B) 4,096 plus its claim.

| bytes | what | why |
|---|---|---|
| `0..32` | `y` | statement (a Keccak-256 output) |
| `32..64` | `root` | statement (the Merkle root) |
| `64..104` | `W`'s root | the witness commitment (`ũ, ṽ` in the masked layout, `2^26` words); the transcript absorbs it before `α`; the witness claim's bytes need it |
| `104..144` | `T`'s root | the quotient commitment (`q`, `P = y h` in the kernel layout, `2^28` words), after `α` |
| `144..168` | `W`'s out-of-domain answer | the PCS claim's format (binds the root to one table) |
| `168..192` | `T`'s out-of-domain answer | the same |
| `192..288` | `X, C, Y, V` | the row values at `s`: `ũ(s), ũ(s+1), ṽ(s), ṽ(s+1)`, which the identity reads (`XC` in the gate, `X`, `Y` in the copy terms) |
| `288..336` | `next_u, next_v` | the index's `σ_u(s), σ_v(s)`: the copy argument's denominators `D_u D_v` |
| `336` | the frame's index | which frame of the transaction holds the PCS claims |

The three claims: **witness** (on `W`, a random rank-one combination of `X, C, Y, V`: they must be bound because the
verifier uses them), **wiring** (on the circuit's fixed commitment, `(1 + r) next_u + r next_v`), **copy** (on `T`,
the one value the verifier derives from the identity: `rest(s)`). A claim's value is always computed by the
contract, which hashes the claim (`K320`) and compares it with the frame's payload; so every value the verifier uses
must be in calldata or derived, and one polynomial identity derives one value (`T`'s).

Base: `64 · (337 + 121) + 8,000 = 37,312` = fixed 9,224 (statement, frame index and header, 5,000) + `W` 7,656 + `T`
7,656 + the index's claim 3,560 + six revealed elements 9,216.

## 2. v5c: three row values instead of four (built, commit `6becb659`)

**The observation.** The gate `V = Y + C + X C` reads `Y` and `V` only through `S = V + Y`; the copy argument reads,
at `s`, the two cells its term pairs at a point. v5z pairs `ũ(y)` with `ṽ(y)`, i.e. `X` with `Y`, so it needs `Y`
apart from `V`: four values. Pair instead **`ũ(y)` with `ṽ(y + 1)`** (still a bijection of the cells onto the copy
sum's terms, since `y ↦ y + 1` permutes `T'`) and place a row's cells so that this slot holds the gate's two factors:

  `X = ũ(y)`, `Y = ṽ(y)`, `C = ṽ(y + 1)`, `V = ũ(y + 1)`  (`y = point(2r)`, `half::cell_at`, `half::column`).

The copy argument now reads `X = ũ(s)` and `C = ṽ(s + 1)` (the factors of the product), the gate also `S = ũ(s + 1)
+ ṽ(s)`: three values. **Can one rank-one claim on `W` bind exactly these three?** The claim reads `W` at
`(c_0, p_1 .. p_{h-1}, c_23)` (coordinate 0 the line through `s` and `s + 1`, coordinate 23 `ũ` or `ṽ`). With
`t' = c_0/(1 + c_0)` and `τ = s + t'`, it reads `(1 + c_0) N' {(1 + c_23)[(1 + τ) X + τ V] + c_23 [(1 + τ) Y + τ C]}`.
It is a function of `X, C, S` alone iff `Y` and `V` have the same coefficient: `c_23 = τ`. On that curve (a conic of
the Segre quadric, nondegenerate because the "unread" direction `Y = V` pairs cells at different points *and*
different columns: in v5z's placement it paired two cells at the same point, a degenerate pair of lines) the claim
reads

  **`N' [(1 + t^2) X + t^2 C + (t + t^2) S] / (1 + t + s)`**,  at `c_23 = t`, `c_0 = (t + s)/(1 + t + s)`,

`t` drawn after the revealed values. In the basis `(1, t, t^2)` the three coefficients are `(1,0,1), (0,0,1), (0,1,1)`:
independent, so a wrong revealed triple `Δ ≠ 0` makes a nonzero quadratic in `t`, true for two `t` at most:
**binding error `≤ 2/|E|`** (and `1 + t + s = 0`, which the verifier rejects as degenerate, `1/|E|`). The superseded
full-domain protocol (`PROTOCOL.md`) used the same kind of conic for `X, C, V + Y`; v5z had lost it on the half domain.

**Everything else follows.**

- The identity: `Z' q = h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y^3 [(Z'/Z_{P'})(ũ + v) D_v + Z_{R'+1} G]`, `ṽ⁺(y) =
  ṽ(y + 1)`, `S_v = y + 1 + γ + σ_v`, `D_v = (α + y + 1 + γ)(α + σ_v)`, `σ_v(y)` the successor's label of the
  `ṽ`-cell at `y + 1`; `G(y) = ṽ(y) + ũ(y + 1) + ṽ(y + 1) + ũ(y) ṽ(y + 1)`. At `s`: `rest = X S_u D_v + C S_v D_u +
  Y^3 [...]`, `G(s) = S + C + X C`.
- The index commits `σ_u` and the shifted `σ_v` (same size); `E_3 = σ_u + σ_v + 1 + γ`.
- The pins sit at `ũ`-positions on `R' + 1` (where `Z_{R'+1}` kills the gate term): now `V` cells. The anchors become
  `(0, 0, c)` for every public word and constant (`circuit.rs`): the pin fixes `V_k`, the anchor's gate gives
  `C_k = V_k` (for the zero constant: `V = z^2` on the zero cycle, so `z = 0`), and `C_k` is on the value's cycle.
  `pinned_cell(k) = 4k + 3`, the pins' points unchanged (`point(2k + 1)`).
- The prover: `ṽ(y + 1)` on the coset is lane `l ^ 1` (one `xor_lanes(1)`), the labels read through `cell_at`; no
  extra work. Transcript `membership-v5c` (same length as `membership-v5z`); stream `W, α, T, s, X, C, S, next_u,
  next_v, t, r` (11 scalars).

**Measured** (`cargo test --release -p evm -- --ignored --nocapture gas_report`, AMD EPYC 9355P):

| | v5z (base) | v5c |
|---|---|---|
| calldata | 337 B | **313 B** |
| execution | 16,305 | 16,215 |
| standard | 31,597 | 31,123 |
| floor = gas | 37,312 | **35,776** |
| code | 4,977 B | 4,904 B |
| prover, AVX2 (Core Ultra 7 265, 8 P-cores, `taskset -c 0-7`, x86-64-v3+GFNI+VPCLMUL, medians of 5 interleaved) | 2.313 s | 2.312 s |
| prover, AVX-512 (EPYC 9355P, 8 cores, `taskset -c 0-7`, medians of 5 interleaved) | 1.039 s | 1.039 s |
| peak memory | 4.34 GiB | 4.34 GiB |

(The Core Ultra's load average was 3–4.6 during the A/B: the two columns are comparable, not absolute.)

### 2.1 Soundness (v5c), as V5Z.md §3 with these changes

1. **The witness claim** binds `X, C, S` to the extracted `ũ*, ṽ*`: `≤ 2/|E|` over `t` (above). The wiring claim binds
   `next_u, next_v` (`1/|E|`), unchanged.
2. **The copy claim**: `I = y Z' q* + (D_u D_v) P* + y · rest`, `deg I ≤ 4n'`: `≤ 4n'/|E|`, unchanged.
3. **The sum by the layout**: unchanged.
4. **The copy round.** `Σ_{T'} h* = A(α) + Y^3 B(α)` with `A = Σ_c (w(c) + w(σ⁻¹c))/(α + ℓ(c))` (each cell is in
   exactly one slot), and `B = Σ_r ε_r / (D(X_r) D(C_r)) + Σ_k π_k / D(V_k)`: a row's term now owns its `X` and `C`
   cells' edges, a pin its `V` cell's (`half::edges`, `half::owner`). The pole condition (P5z) with these owners holds
   on the membership circuit: `half::peel` resolves all `4,194,315` terms (`315,700` first at a double pole; 631,389
   double-pole labels, against 639,867 in v5z), `half::seeded` agrees, and `Index::new` asserts it. So `B ≡ 0` forces
   every gate and pin error to zero (the anchors' argument above gives the public values). Error `≤ (2n + d)/|E| ≈
   2^-167`.

The terms are those of v5z at the same sizes, so **the bound is v5z's: about 126 bits as `Q/ε`**, the transcript and
PIOP the limit (the openings at `2^-160` a verifier message). For the Lean: `Statement5`'s placement, the witness
claim's conic, (P5z) with the new owners (`Kc5Deployed.p5z_deployed` proves it by structure for v5z; the structural
argument changes: a produced value's cycle is seeded by its unowned `V` cell, a constant's by the readers' unowned
`Y` cells or its anchor's chain), the pins on `V`, the anchors' gate.

### 2.2 Zero knowledge (v5c)

- **The revealed values** `(X, C, S)` are uniform on `E^3` given the statement, by the padding rows. A padding row `r`
  holds `X, C, Y` uniform, `V = Y + C (1 + X)`, at `ũ[2r] = X, ṽ[2r] = Y, ṽ[2r+1] = C, ũ[2r+1] = V`. With `a, b =
  L_{2r}(s), L_{2r+1}(s)` and `L_j(s + 1) = L_{j⊕1}(s)`: a `C` word moves `(X, C, S)` by `((1 + X_r) b, a, (1 + X_r)
  a + b)` (affine given the `X` and `Y` words), a `Y` word by `(b, b, 0)`. Over the 315,689 rows' `C` words the map is
  onto `E^3` (rank 9 over `K`) for `s ∉ K` but for `X` words in a set of probability `≈ |K|^{9 − rows}`: checked
  exactly at full size (`tests/v5z_hiding.rs`, `revealed_values_are_uniform_on_membership`, rank 9 and the closed
  forms against the prover, `revealed_values_are_uniform_by_the_padding_rows`). This is **simpler than v5z's** two-
  stage argument (`V5Z_HIDING.md`: `(X, C, Y + V)` by the `C` words, then `Y` by the `Y` words): one stage. `ε_rev`
  is of the same form, `≤ 2^-128` (the `s ∈ K` term) plus a negligible rank term.
- **`W`'s opening**: Theorem 1 of `ZK_PLAIN_WHIR.md` with the claim point `(c_0, p_1 .. p_{h-1}, t, h = 1, a = 0)`
  drawn after the commitment. `t` is uniform and `c_0 = (t + s)/(1 + t + s)` uniform on `E \ {1}`, but the two are now
  tied; Theorem 1's bad coins (`MaskBad`, (N1)–(N5)) are conditions of genericity on the point, which a point on this
  curve meets with the same probabilities as an independent one except where the curve meets `K`-rational sets
  (`t ∈ K` or `c_0 ∈ K`, `2 · 2^-128` more). To redo in Lean: `N2Claims` at the conic point. The openings' rows are
  checked nonzero in all 64 lanes (`the_openings_rows_carry_the_masks`, `v5z_level0_coins`).
- **`T`'s opening**: unchanged (Theorem 5, the claim's point of the same form).
- **Each masked commitment opened once**: unchanged (`verifier::open`).

So zero knowledge is v5z's bound (about `2^-86.6 + Q · 2^-119` on leanPCS, as asserted in `V5Z160.md` §5).

## 3. Why the family has little more to give

`#revealed ≥ #values the verifier uses − #identities`, and every claim value is either derived (one identity: `T`'s)
or a random combination of revealed values. After v5c: `X, C, S` (the gate's product needs `X, C`; `S` enters
linearly but must be bound), `next_u, next_v` (bilinear in the identity), two out-of-domain answers (the PCS format),
two roots, three claims. The cost model then gives 35,776; the next items are each fixed by a structural reason:

- **Two prover commitments** (`W` before `α`, `T` after): a copy argument with `α` known before `W` is unsound (one
  linear equation in the prover's free cells); a wiring-free arithmetization (an AIR) would need Keccak's θ/ρ/π as
  uniform shifts of the additive domain, which they are not, and a stacked single claim on `[W; T]` either reveals
  `T`'s partial evaluations along every coordinate `W`'s batching uses or doubles the table per private coordinate
  (`2^31` words for v5z's coordinates).
- **The index's claim** (3,560 + 3,072 for `next_u, next_v`): see §4.1; the wiring is not succinct at this layout.
- **Two wiring values**: `σ_v = σ_u + const` would need `σ` to commute with the slot-mate involution (a τ-symmetric
  cycle structure); χ reads each input three times with different slot-mates, which contradicts it (§4.3).
- **Out-of-domain answers**: the ood point is `n` independent hashes of the root (`lean_pcs_verifier::ood_point`),
  never a structured PIOP point, and its value enters the claim's bytes.

The ideas agent's floor for the family, 34,176, assumes the full domain's one wiring value (4 revealed values): §4.5.

## 4. Dead ends and smaller options

### 4.1 A wiring the verifier evaluates (no index claim): not at this size

Measured against the cost: −6,632 gas (the claim and `next_u, next_v`) for an EVM evaluation of `σ_u(s), σ_v(s)`
costing less than about 10,000 gas of execution (the floor then falls to 30,680 and the standard, now 31,123 − 4,600,
takes the rest). The tool: for an affine piece `σ(y) = M(y) + m_0` on a coset `y_0 + U`, `M` a linearized
polynomial of degree `< |U|`,

  `Σ_{u ∈ U} σ(y_0 + u) / (s + y_0 + u) = (M(s) + m_0) · c_U / (Z_U(s) + Z_U(y_0))`

(power sums of an affine subspace vanish below degree `|U| − 1`; `c_U` the constant derivative of `Z_U`), so the
interpolant at `s` is `Z'(s)/c` times a sum over pieces, each about `dim U` multiplications and a share of one batched
inversion. A piece family repeated over the rounds and the permutations is one piece when the high coordinates
encode (round, permutation) affinely (an LFSR for "next round"). But:

- ρ's rotations: `z ↦ z + c mod 64` is not affine on any binary encoding (no element of `AGL(6, 2)` has a 64-cycle;
  re-encoding a lane by its own rotation fixes one reader, but χ reads five lanes of different rotations in one
  row), so each lane pair is about 6–7 carry pieces: several hundred pieces a round, about 10–30 `FIELD_MUL` each,
  i.e. 30,000–100,000 gas;
- the structure needs power-of-two blocks: 4,800 rows a round → `2^13`, 24 rounds → `2^5`, 34 permutations → `2^6`:
  `2^24` rows against today's `2^22` (92.5% full), four times the prover.

(`PROTOCOL.md`'s "Rejected alternatives" reached the same conclusion with a coarser count; the ideas agent too.)

### 4.2 One prover commitment

Above (§3). Also checked: making `W`'s claim the out-of-domain point (it comes before `α`, so before `s`), or `T`'s
claim the ood point (a point of independent coordinates, never `(p_k(s), limb weights, a = 0, digit, kind)`).

### 4.3 One wiring value

- `σ_v = σ_u + γ'` for all slots: `σ` must commute with the slot-mate map. For a χ row, `X = a[x+1]` and `C =
  a[x+2]` would make the cycles of `a[x+1]` and `a[x+2]` twins, but `a[x+1]` is also the `C` of row `x − 1`, whose
  mate is `a[x]`. Copy rows could decouple it, at a row cost the circuit (92.5% of `2^22`) has no room for.
- `σ_v = σ_u + δ` with `δ` succinct: with the cycle order `V_θ → C_{x−2} → X_{x−1} → Y_x`, the χ rows' `X, C` slots
  get `δ = γ` exactly (`succ(X_r) = Y_{r+1}`, `succ(C_r) = X_{r+1}`), but the `V, Y` slots and the XOR rows do not.

### 4.4 Small options, not taken

- **The frame's index byte** (−64): the contract could find the PCS frame (scan, or a fixed position) instead of
  reading its index. Tried and reverted (`fscan.md`); moot since the proof frame.
- **The statement's 64 bytes**: in an application the root is the calling contract's storage and the call to the
  verifier is not transaction calldata; the benchmark calls the verifier directly.

### 4.5 The full domain again, with the conic (4 revealed values)

The superseded protocol's shape (one cell a point, one wiring value, the conic on `X, C, V + Y`) with v5z's masks:
34,240 gas (−1,536 more than v5c), but `T` at `2^29` words for the partner lanes (`ZK_PLAIN_WHIR.md` §9), about
+50–70% prover. Not wanted.

### 4.6 Review

An independent adversarial review of `6becb659` (soundness, zero knowledge, contract = verifier, code; full-size
ignored tests rerun) found no critical or major protocol issue: the conic's binding (`ΔX + ΔS t + (ΔX + ΔC +
ΔS) t^2`), the copy sum's slots, `B`'s owners and the anchors, the prover/verifier/contract agreement and the revealed
values' rank were re-derived. Its major finding is that the docs and the Lean still describe v5z (status notes added
to `AGENTS.md`, `V5Z.md`, `V5Z160.md`; the Lean-facing outputs `dump_v5z_circuit`, `v5z_statement_vectors`, `lean5.rs`,
`dump_circuit` now write v5c's circuit and stream ahead of the Lean). Fixed from its minor findings: the pole test's
swapped variant (now `Y <-> C`, the two `ṽ`-cells), `record.rs`'s comment. Also noted: the zero-knowledge argument
needs no extra `2 · 2^-128` for the tied claim point (only (N2), on in-lane coordinates, concerns the point).

## 5. Next (as of the run)

- **A prover idea the protocol allows** (built the same night as the pruned masks, `mmask.md`): `W`'s masked layout (`2^26` words for
  `2^24`) fills the `h = 0` halves and the 32 `a = 1` lanes with uniform words, but Theorem 1's construction
  (`ZK_PLAIN_WHIR.md` Lemma 3) uses less: the rows need each lane's `h = 0` half of degree `≥ |Q|` only (stage 2
  interpolates degree `< |Q|`), the out-of-domain answer one more coefficient (stage 3), and `f_1` with its six round
  polynomials about 6 · 3 `K`-dimensions across the `a = 1` lanes (stage 1: three lanes for `f_1`'s data half, the
  freedom `N'_α` for the five values of (P)). A layout with short `h = 0` halves (as `T`'s sparse runs) and a few dense
  `a = 1` lanes, the rest zero, would encode about 35 of 64 lanes and keep zero lanes compact. To prove before use:
  the theorem for that support (the Lean's `MaskBad` and `MaskKer` hypotheses change).

- The Lean side of v5c (§2.1, §2.2): `Statement5`'s placement and identity, the conic claim, (P5z) with the new owners,
  the anchors, `N2Claims` at the conic point, the one-stage `ε_rev` (since done on the previous PCS's model, with
  v5z's full masks: `AGENTS.md`, "Lean, v5c").
- `V5Z.md`, `V5Z160.md`, `V5Z_HIDING.md`, `V5Z_POLES.md` and `AGENTS.md`'s numbers to move to v5c (done at the merge).
