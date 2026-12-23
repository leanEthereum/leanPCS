<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `x6h-arith`: two Keccak-f permutations a cell — π2 at `2^23` positions with 2.a's gas

An exploration (branch `x6h-arith`, base `zk-with-basic-WHIR` `7e391f8e`): a cheaper arithmetization of Keccak-f in
π2. Result: **D8t's rows with two permutations packed in every cell** (`GF(4) ⊂ K`, a χ of degree 3), behind an
option, proved end to end on the real 8-signature proof. 2.a and 2.b are unchanged (their pins pass).

## 0. Result (8 signatures, `keccak8_rec4`; `PI2_PACKED=1` in `tests/pi2_real.rs`)

| | 2.a (D8t) | 2.b (S32 + fold) | **packed D8t** |
|---|---:|---:|---:|
| positions a Keccak-f | 122,880 | 49,152 | **64,164** (61,440 + packing) |
| π2's circuit | 14,771,440 of `2^24` | 6,359,168 of `2^23` | **7,974,720 of `2^23`** (95.1%) |
| `W` / `Q` (variables) | 24 / 28 | 23 / 27 | **23 / 27** |
| proof frame | 570 B | 906 B | **570 B** |
| PIOP execution | 19,206 | 39,777 | **22,902** |
| standard / floor: **paid gas** | 35,554 / **41,480** | 61,501 / **62,984** | 39,250 / **41,480** |
| contract code | 8,584 B | 18,586 B | 10,352 B |
| PCS claims (openings to aggregate) | 6 | 7 | **6** |
| π2's soundness (`Q/ε`, `listHi`) | 148.20 | 148.62 | **148.62** |
| π2 alone, `real_end_to_end` (§5) | TIME_D8T | TIME_S32 | **TIME_PACKED** |

The gas is 2.a's to the unit (the floor binds, 64 · 570 + 5,000). Status: the circuit, π2's prover, verifier and
contract run end to end on the real proof (openings verified, the contract's statement the six claims', every
calldata byte flipped rejected); the prover's new steps are a first version (§5); the per-proof witness plan, the
low-memory mode and the pipeline do not take the option yet (§7).

## 1. The idea: bits packed across permutations, and a degree-3 AND

`x5h-s64` showed that one cell a state bit and round is a floor (≥ 38,400 positions a Keccak-f) for rows of degree 2.
A cell is a word of `K = GF(2^64)` and holds one bit. Packing bits of *one* state in a cell breaks on ρπ (the 25
rotations differ); packing **the same bit of two independent permutations** `A`, `B` does not: θ, ρ, π, ι act on both
alike. With `ω² + ω + 1 = 0` (`GF(4) ⊂ K`), a cell is `a = a_A ω + a_B`; XOR is `K`'s addition; ι adds `ω²` (both
bits). Only χ's AND is not linear, and the componentwise AND of two packed cells is

`Σ_{i,j ∈ {0,1}} c_ij a^{2^i} b^{2^j}` (`GF(2)`-bilinear), of degree `max (2^i + 2^j)`.

- **Degree 2 is impossible** (only `c_00 ab`: the field's product has no zero divisors).
- **With the same packing on both sides the degree is 4** (`c_11 = 1`).
- **With the two instances swapped on the output the degree is 3**: the coefficient of `a²b²` for inputs packed on
  `(s_0, s_1)` and the output on `(e_0, e_1)` is `e_0 v_0² + e_1 v_1²` with `v_i = 1 / (s_i (s_0 + s_1))`, zero iff
  `e_0 / e_1 = (s_0 / s_1)²`; for `e = λ (s_1, s_0)` this is `(s_0 / s_1)³ = 1`: exactly `GF(4)`. Then

  `swap_and(a, b) = a_A b_A + ω a_B b_B = ω ab + ω² ab (a + b)`, `swap(a) = ω a²`,
  `χ'(a, b, c) = swap(a) + swap_and(b + ω², c) = ω (a + c)² + ω bc + ω² bc (b + c)`.

The formula is symmetric in the instances, so every round applies the same one: the packing alternates and 24 rounds
give back the input's. Packing `k` instances costs degree `≥ 2^{k-1} + 1` after the best output twist (3 conditions
on `k` output scalars): a quotient word a bit `3 (d + 1) / k` is 9 at `(k, d) = (1, 2)`, **6 at `(2, 3)`**, 6 at
`(3, 5)`, 7.5 at `(4, 9)`. Two instances at degree 3 is the optimum, and `W` halves.

`circuit/pack4.rs`: the identities on every input of `GF(4)`, and Keccak-f on two random states in packed cells
against the reference.

## 2. The circuit (`circuit/keccak8p.rs`, `compile::pi2_packed`)

D8t's Θ and `d` rows unchanged (sums); a Χ row's roles 0–4 push `χ'` (role 0 plus `ω² c_7`, ι); a `pack` row makes
`ω c_{2k} + c_{2k+1}` from two bits; an `unpack` row makes `c + c²` and `ω² c + ω c²` (the two bits) from a cell. A
pair of permutations takes D8t's rows of one. **Correctness**: D8t's induction on cells of `GF(4)`: packed inputs are
`GF(4)`-combinations of bits (free bits, constants, earlier outputs), every formula has its coefficients in `GF(4)`
and is, on `GF(4)`, the operation on both instances (the exhaustive test); unpacked outputs are bits.

**The sponge pairs consecutive permutations** (`keccak::Template::D8p`). The second's input depends on the first's
output, and a packed cell cannot be computed before both inputs: the first's output bits are *reserved* values whose
words are given (the permutation run natively on its input's words; `Builder::reserve`, `word`, `bind`) and bound to
the pair's `unpack` slots once the second's input is known. This is a device of the witness's computation only: the
circuit is the same, and the given words are checked as every pull is (`Circuit::check`, the copy argument). A
permutation left alone runs with the zero state.

| π1-rec4's verifier, every claim hashed | D8t | packed |
|---|---:|---:|
| 8 signatures (117 Keccak-f) | 14,771,440 (`2^24`) | **7,974,720 (`2^23`, 95.1%)** |
| 128 signatures (127) | 16,025,416 (`2^24`) | 8,655,392: **3.2% over `2^23`** |
| 400 signatures (129) | 16,289,000 (`2^24`) | 8,799,936: 4.9% over `2^23` |

At 8 signatures: 7,507,152 Keccak positions, of which packing 150,992 and unpacking 136,192, and one permutation
without a partner (61K). At 128 and 400 the circuit misses `2^23` by 267K and 411K positions; packing and unpacking
are 307K and 311K there. Keeping a multi-block sponge's state packed from one block to the next (pairing chains, not
consecutive permutations: about 7.5K positions a chained pair saved, some 30 of them) and taking a cell whose first
bit is the constant zero without a `pack` slot should bring 128 signatures under; else the last claim's hash is
dropped as today (55.8K gas). Not done.

Tests: `keccak8p::tests` (pairs of Keccak-256, every pull its push, changes caught), `tests/circuit.rs`
`keccak_rec4_8_packed` (the real proof: the circuit holds, the claims' hashes are the vector's, digests and elements
the independent evaluator's, changes caught; `keccak_rec4_128_400_packed`, ignored, the counts above).

## 3. π2's PIOP on a cubic formula

A formula may have products of three linear forms (`pi2::circuit::Formula::cubics`; `adapt` writes `χ'` with two
products and one cubic). Then `q = (h D + w (α + σ) + (P_v + κ)(α + x)) / Z` is below `3N`, not `2N`. `Q`'s sixteen
slots stay (`2^27` at `N = 2^23`), but the claim on `Q` weighs the four slots of a limb by `1, a, b, ab`: a third
digit of `q` in the old zero slot `G` would need the weight `x Z³ / D`, and `ab = x² Z³ / D²` is not it. The slots are
instead **`H`, `A`, `C`, `B` with**

`D H + x Z A + Z² D C + x Z³ B = x R`, i.e. `q = A + Z² B + (Z D / x) C`,

weights `1`, `a = t w_m / c_h`, `b = w_m²`, `ab` (`verifier::quotient_claim`: `Y_2 = 1 + w_m²`, the value without its
factor `c_h`; three lines). No more calldata, no more claims.

**The prover** (`prover::quotient_on_extension`, `cubic_slots`): `q` on three cosets of `V` (on coset `j`,
`q = r_0 + z_j r_1 + z_j² r_2` below `N`: the cosets' own coefficients, then the digits by Lagrange in `Z`); then with
`L = Z / x` and a constant `c`: `A = r_0 + c L`, `B = r_2 + B'`, `x Z B' + D C = x r_1 + c`, so `C = (x r_1 + c) / D`
on `V` and `B' = (x r_1 + c + D C) / (x Z)`, a polynomial iff `N = x r_1 + c + D C` has `N'(0) = 0`, which fixes `c`
by sums over `V` (`f'(0) = Σ_{v ≠ 0} f(v) / v + κ f(0)`). 16 transforms of `N`; checked equal to a first version that
finds `c` on a coset (`PI2_SLOTS_CHECK`).

## 4. Soundness

`params/leanvm_rec_params.py` ("an exploration"). π2v10's argument (`docs/recursion.md` §7) with two changes.

1. **The identity at `t`**: times `c_h`, the claim reads `I(t) = 0` for `I = D H + x Z A + Z² D C + x Z³ B + x R`,
   `x R = c(α) Z D + x (w (α + σ) + (P_v + κ)(α + x))`, fixed before `t`, of degree `≤ 4N` (`x Z³ B`; the cubic push
   under its indicator gives `4N − 2`): `4N / |E|` over `L_W L_Q` (824 · 414 at `2^23`, `2^27`): **148.6 bits**.
2. **The layout lemma**: at `x = 0`, `Z(0) = 0` kills every term but `D H`, so `H(0) = 0` (`α ∉ V ∪ T`), `H = x h'`,
   `Σ_V h' = 0`. Dividing by `x`: `D h' + R = Z (A + Z² B + (Z / x) D C)`, a polynomial multiple of `Z`: so
   `D h' = R` **at every point of `V`, 0 included**, whatever `A`, `B`, `C` hold. This is π2v10's conclusion (`h D =
   w (α + σ) + (P_v + κ)(α + x)` on `V` with `Σ_V h = c(α)`), and its steps 3–4 follow unchanged. `C`'s weight `Z² D`
   has no factor `x`, but `Z²` vanishes twice at 0, which is what the lemma needs (a slot weighing `Z` alone against
   `H` would not do).
3. The copy argument `(2N + 2J + 1) / |E|` over `L_W`: 158.3; `ρ`, `W`'s fold of degree 7: 170.8.

**π2: 148.62 bits; the recursion stays π1-rec4's 137.63 at 8 signatures.** No new assumption: the circuit binds
Keccak-f[1600] exactly on both instances (§2), cells are in `GF(4)` by the formulas, and `W`'s list element is
`K`-valued as before. Not reviewed independently; not in Lean.

Tests: `tests/packed.rs` (a small packed circuit with a port: honest claims hold, openings verify, the contract is
the verifier word for word; each fold value and `σ(t)` changed, and 256 changed cells over every Keccak region's
roles — the other elements of `GF(4)` and a word outside it — each leave a false claim); `tests/pi2_real.rs` with
`PI2_PACKED=1` (the real proof, end to end as for 2.a, not pinned).

## 5. Prover (measured)

`real_end_to_end` at 8 signatures (one cold proof a process, `Memory::Fast`, 8 threads, `taskset -c 0-7`, Intel Core
Ultra 7 265, a shared and loaded machine: FIVE interleaved runs, the median; π2's proof + its three or four
openings):

TIMING_TABLE

The packed prover halves `W`, `h`, `Q`'s commitment and the openings (D8t's 1.1 s of them become 0.65 s), keeps the
quotient's points (`3N` at `2^23` against `2N` at `2^24`) and adds the slots' step (0.29 s in this first version:
scalar `E` arithmetic and fresh buffers; 1 / D on `V` is computed again though `h` had it). So today it is
**PACKED_VS_D8T against 2.a at the same gas**; with the slots' step at about 0.1 s (SIMD lanes as `h_on_v`'s, 1 / D
kept from `h`, a cubic form for the χ groups' numerators as the quadratic one) about −20%. It does not reach 2.b's
prover (the quotient pass is the same work a state bit): **the point is 2.a's gas with fewer openings' bytes and
half of 2.a's `W` and `Q`**, not 2.b's time.

Not measured: the pipeline (π1 + π2, warm, low memory: the witness plan and `Memory::Low` do not take the option),
the aggregation (six openings at 23, 23, 27 variables against 2.a's 24, 24, 28: the same count, shorter paths), peak
memory in the low-memory mode (in `Memory::Fast`: 5.1 GB against D8t's 6.8 GB), phones.

## 6. What was counted and set aside

- **Lanes as `K` words** (64 bits a cell): ρ is a linearized polynomial of degree up to `2^63`, or Frobenius chains
  in a normal basis (356 squarings a round); χ needs the 64 component values at `t` (1.5 KB of calldata) or a
  sumcheck (`x5h-gkr`: ≥ 94K gas). Dead at this gas.
- **Subfield packing of bits of one state** (pairs `z`, `z + 32`): ρ's rotations swap the pair's order lane by lane;
  the swap is `ω a²`, but mixed with χ it costs degree 4 or more cells. Two instances avoid it.
- **Product cells** (`bc` as a cell, to stay at degree 2): 3.2 positions a bit and round, D8t's own. Degree × cells
  is conserved: only the quotient's layout gains.
- **S32's rows packed** (`2^22`): fits (about 3.2M positions), but the sumcheck fold of a cubic form takes 15 rounds
  and three claims on `W` (about 1,170 B, 80K gas), or 32 fold values (78K); the prover would gain about 20% on
  2.b. Not built.
- **Lookups for χ**: a second logarithmic-derivative column (`3N` more words in `Q`); no gain over degree 3.

## 7. Remaining

1. The witness plan (`circuit::plan`) for the packed sponge (the first permutation's output as a native Keccak-f of
   replayed words, or two passes), then the pipeline, `Memory::Low`, files, phones.
2. The prover's slots step and the χ groups' numerators (§5).
3. 128 and 400 signatures under `2^23` (§2).
4. An independent adversarial review (the layout lemma with `C`'s weight, the reserved values, the contract), the
   pins, then the Lean.

## 8. Commits

`19d618c6` the algebra; `1ce705e1` the gadget; `8913c9f1` the real circuit; `8954eef4` π2's PIOP on cubic formulas,
end to end; `f24766a3`, `29b50ae5` the prover's slots and three cosets; `4696013d` `tests/packed.rs`.
