<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `x6h-arith`: two Keccak-f permutations a cell — π2 at `2^23` positions with 2.a's gas

An exploration (branch `x6h-arith`, base `zk-with-basic-WHIR` `7e391f8e`): a cheaper arithmetization of Keccak-f in
π2. Result: **D8t's rows with two permutations packed in every cell** (`GF(4) ⊂ K`, a χ of degree 3), behind an
option, proved end to end on the real 8-signature proof. 2.a and 2.b are unchanged (their pins pass).

## 0. Result (8 signatures, `keccak8_rec4`; `PI2_PACKED=1` in `tests/pi2_real.rs`)

| | 2.a (D8t) | 2.b (S32 + fold) | **packed D8t** |
|---|---:|---:|---:|
| positions a Keccak-f | 122,880 | 49,152 | **64,164** (61,440, the packing, the odd one's partner), and 1,630 of checks |
| π2's circuit | 14,771,440 of `2^24` | 6,359,168 of `2^23` | **8,165,400 of `2^23`** (97.3%) |
| `W` / `Q` (variables) | 24 / 28 | 23 / 27 | **23 / 27** |
| proof frame | 570 B | 906 B | **570 B** |
| PIOP execution | 19,206 | 39,777 | **24,050** |
| standard / floor: **paid gas** | 35,554 / **41,480** | 61,501 / **62,984** | 40,398 / **41,480** |
| contract code | 8,584 B | 18,586 B | 10,887 B |
| PCS claims (openings to aggregate) | 6 | 7 | **6** |
| π2's soundness (`Q/ε`, `listHi`) | 148.20 | 148.62 | **148.62** |
| π2 alone, proof + openings (§5), Core Ultra: cold / warm | 1.51 / 1.41 s | 0.86 / 0.81 s | **1.26 / 1.21 s (−17% / −14% on 2.a)** |
| the same on the Ryzen, warm (before the checks of §2) | 1.98 s | 1.13 s | **1.83 s (−7% on 2.a)** |

The gas is 2.a's to the unit (the floor binds, 64 · 570 + 5,000; the standard side is 1,082 below it). Status: the
circuit, π2's prover, verifier and contract run end to end on the real proof (openings verified, the contract's
statement the six claims', every calldata byte flipped rejected), in `Memory::Fast` and `Memory::Low`; one
independent review, which found a soundness gap in the circuit, fixed since (§2, §4). **Limits**: the per-proof
witness plan does not take the option, so the pipeline, the aggregation and phones were not run (§7); **at 128 and
400 signatures the packed circuit does not fit `2^23`** (§2), so the gain is the benchmark's (8 signatures) only.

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
give back the input's. Packing `k` instances costs degree `2^{k-1} + 1` at best (the output's `k` scalars kill
`k − 1` of the top coefficients; whether such a twist chains from round to round was not looked at beyond `k = 2`):
`Q`'s words a state bit, `3 (d + 1) / k`, are 9 at `(k, d) = (1, 2)`, **6 at `(2, 3)`**, 6 at `(3, 5)`, 7.5 at
`(4, 9)`. Two instances at degree 3 is the optimum, and `W` halves.

`circuit/pack4.rs`: the identities on every input of `GF(4)`, and Keccak-f on two random states in packed cells
against the reference.

## 2. The circuit (`circuit/keccak8p.rs`, `compile::pi2_packed`)

D8t's Θ and `d` rows unchanged (sums); a Χ row's roles 0–4 push `χ'` (role 0 plus `ω² c_7`, ι); a `pack` row makes
`ω c_{2k} + c_{2k+1}` from two bits; an `unpack` row makes `c + c²` and `ω² c + ω c²` (the two bits) from a cell. A
pair of permutations takes D8t's rows of one. **Correctness**: if a pair's packed inputs are `GF(4)`-combinations of
bits, its cells stay in `GF(4)` (every formula has its coefficients there) and each formula is, on `GF(4)`, the
operation on both instances (the exhaustive test); unpacked outputs are then bits, and Keccak-f's of the inputs.

**The sponge pairs consecutive permutations** (`keccak::Template::D8p`). The second's input depends on the first's
output, and a packed cell cannot be computed before both inputs: the first's output bits are *reserved* values whose
words are given (the permutation run natively on its input's words; `Builder::reserve`, `word`, `bind`) and bound to
the pair's `unpack` slots once the second's input is known. This is a device of the witness's computation only: the
circuit is the same, and the given words are checked as every pull is (`Circuit::check`, the copy argument). A
permutation left alone runs with the zero state.

**The second permutation's input bits are checked** (a fix found in review, §4). In a pair `(A, B)` of consecutive
permutations, `B`'s input depends on `A`'s output, which is unpacked from the pair's own cells: a loop of
constraints, on which "the inputs are bits" is no induction. (A cell `ω u + v` with `v` no bit unpacks to `u + v² +
v`; an independent review exhibited solutions outside the bits for a toy system of this shape over `GF(256)`. For
the real circuit such a solution is a fixed point of 24 packed rounds in at least 256 unknowns of `K`: no attack is
known, but it would have been an assumption.) So every input bit of `B` that is a value pushes `c² + c` from its
`pack` slot's other role to a **zero port**, three a port. Then `B`'s bits are bits whatever they depend on, `A`'s
are by induction on the pairs (they depend on earlier pairs alone), and the correctness above applies pair by pair.
At 8 signatures: 71,505 checked bits, 23,835 ports (190,680 positions, 2.3% of the circuit). A port of seven limbs
(powers of `γ` up to 2) would take 1.14 positions a check instead of 2.67.

| π1-rec4's verifier, every claim hashed | D8t | packed |
|---|---:|---:|
| 8 signatures (117 Keccak-f) | 14,771,440 (`2^24`) | **8,165,400 (`2^23`, 97.3%)** |
| 128 signatures (127) | 16,025,416 (`2^24`) | 8,864,376: **5.7% over `2^23`** |
| 400 signatures (129) | 16,289,000 (`2^24`) | 8,991,512: 7.2% over `2^23` |

At 8 signatures: 7,507,152 Keccak positions, of which packing 150,992 and unpacking 136,192, and one permutation
without a partner (61K), and the checks' ports 190,680. **At 128 and 400 signatures the circuit misses `2^23` by
476K and 603K positions** (packing, unpacking and checks are about 0.5M there): as it is, the option gains nothing
at the reference workload (the circuit is at `2^24`, half empty) unless the last claim's hash is dropped as today
(55.8K gas). What would bring 128 signatures under: a multi-block sponge's state kept packed from one block to the
next (pairing chains, not consecutive permutations: no unpacking, packing or check of the 1,600 state bits of a
chained pair), denser check ports, a cell whose first bit is the constant zero taken without a `pack` slot. Not
done, and not sized exactly.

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
`L = Z / x` (all ones in the novel basis) and a constant `c`: `A = r_0 + c L`, `B = r_2 + B'`, `x Z B' + D C = x r_1 +
c`, so `C = (x r_1 + c) / D` on `V` (`1 / D` there is `h`'s) and `B' = (x r_1 + c + D C) / (x Z)`, a polynomial iff
`N = x r_1 + c + D C` has `N'(0) = 0`, which fixes `c` by sums over `V` (`f'(0) = Σ_{v ≠ 0} f(v) / v + κ f(0)`). 15
transforms of `N` (`σ` on the cosets kept by the setup), eight points a vector; checked equal to a first version
that finds `c` on a coset (`PI2_SLOTS_CHECK`, set by `tests/packed.rs`).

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
Keccak-f[1600] exactly on both instances (§2: with the second permutations' input bits checked), and `W`'s list
element is `K`-valued as before. The ports are now `J` = 23,927 (the model takes `2^15`): nothing moves.

**Reviewed once, independently** (2026-12-23, by reading and a toy experiment): the layout lemma, the verifier's
algebra, `adapt`'s factoring, the digest and the deployed paths found sound; **the loop of a pair found unsound as
first written** (no booleanity on it), fixed as §2 says, the fix not reviewed again. Not reviewed: the prover's new
steps (completeness only), the contract's bytes. Not in Lean.

Tests: `tests/packed.rs` (a small packed circuit with a port: honest claims hold, openings verify, the contract is
the verifier word for word; each fold value and `σ(t)` changed, and 256 changed cells over every Keccak region's
roles — the other elements of `GF(4)` and a word outside it — each leave a false claim; another statement on the
honest witness leaves a false claim on `Q`); `tests/pi2_real.rs` with
`PI2_PACKED=1` (the real proof, end to end as for 2.a, not pinned).

## 5. Prover (measured)

`tests/pi2_real.rs`'s `real_end_to_end` at 8 signatures: **π2 alone** (its proof and its three or four openings), one
cold proof a process, `Memory::Fast`, 8 threads (`taskset -c 0-7`), Intel Core Ultra 7 265, a shared machine under
load (5 to 7): five interleaved rounds under the benchmark lock. The phases are a quiet round's (the fifth).

**With the checks of §2** (the final circuit, 8,165,400 positions; three interleaved rounds, warm, `PI2_WARM=5`): 2.a
1.410, 1.410, 1.491 s; 2.b 0.804, 0.808, 0.850 s; **packed 1.209, 1.187, 1.237 s: −14%, −16%, −17%** (a first, cold proof:
1.257 s against 1.517, −17%). Every figure below this paragraph was measured before the checks were added
(7,974,720 positions, 127 selector pairs instead of 142): the packed column moved by 0.02 s at most since.

| seconds | 2.a (D8t, `2^24`) | 2.b (S32, `2^23`) | **packed D8t (`2^23`)** |
|---|---:|---:|---:|
| `W`: transform, commit | 0.10 | 0.04 | 0.04 |
| `h` on `V`, its coefficients | 0.12 | 0.06 | 0.08 |
| `q`: its values, its digits | 0.38 (`2N`) | 0.25 | 0.36 (three cosets of `N`) |
| the cubic slots `A`, `C`, `B` | | | 0.22 |
| `Q`: commitment | 0.56 | 0.28 | 0.34 |
| openings | 0.355 (3) | 0.227 (4) | 0.203 (3) |
| **π2, the quiet rounds (4, 5)** | **1.515, 1.512** | **0.862, 0.862** | **1.244, 1.246** |
| the five rounds | 1.684, 1.707, 1.668, 1.515, 1.512 | 0.953, 0.962, 0.863, 0.862, 0.862 | 1.361, 1.377, 1.232, 1.244, 1.246 |
| peak RSS (this test, `Memory::Fast`) | 6.76 GB | 3.36 GB | 5.06 GB |

**Packed against 2.a, round by round: −19%, −19%, −26%, −18%, −18%** at the same paid gas. Against 2.b it is 44%
slower (and 34% cheaper in gas).

**Warm** (`PI2_WARM=5`: five more proofs with their openings in the process, the median; three interleaved rounds):
2.a 1.405, 1.409, 1.381 s (proof 1.05 + openings 0.355); 2.b 0.804, 0.807, 0.848 s; **packed 1.189, 1.189, 1.245 s**
(0.99 + 0.20; the third round disturbed): **−15% on 2.a** (peak RSS 5.3 GB against 7.0 and 3.5).

**On the AMD Ryzen 7 PRO 8700GE** (AVX-512; the same test, warm, three interleaved rounds, the machine under load 8
to 10): 2.a 1.975, 2.143, 1.972 s; 2.b 1.094, 1.125, 1.153 s; **packed 1.923, 1.808, 1.830 s: −3%, −16%, −7%**. Its
transforms are slower against its hashing (2.a's quotient pass is 0.69 s there), and the packed prover makes more of
them (in transforms of `2^23` words: 36 in the quotient and the slots, against 2.a's equivalent of 28): its proof
takes 2.a's time (1.59 s against 1.53) and the gain is the openings' (0.24 s against 0.44).

**`Memory::Low`** (`PI2_MEMORY=low`, the pipeline's default mode) takes the option as it is: the same test passes
(the claims, the openings, the contract; 2.a and 2.b pinned in this mode too). One cold proof on the Ryzen: 2.a
1.85 + 0.50 = 2.35 s at 4.28 GB of peak RSS, **packed 1.76 + 0.28 = 2.03 s (−13%) at 3.42 GB (−20%)**, 2.b 0.96 + 0.29 =
1.25 s at 2.14 GB (the test keeps the compiler's tables, so its peaks are above the pipeline's). The warm rounds in
this mode were run on a machine too loaded to read (other jobs).

The packed prover halves `W`, `h`, `Q`'s commitment and the openings (D8t's 1.13 s of them become 0.66 s on the Core
Ultra). The quotient pass does not shrink (three cosets of `2^23` with the cubic groups cost D8t's two cosets of
`2^24`: the work a state bit is the same), and the slots' step adds 0.22 s (15 transforms of `N` and three passes).
So the gain on π2 is **15 to 18% on the Core Ultra and about 7% on the Ryzen**, not 2.b's 40%: the point is 2.a's
gas with half of 2.a's `W` and `Q`. What is left to take: a cubic form for the χ groups' numerators (as the quadratic
one), buffers reused, the low-memory mode's layout; the slots' 15 transforms look inherent to slots whose weights
are a product (one of `H`'s row must be divided by `D` against `x Z`).

**Estimates, not measured**: the pipeline (π1 + π2, warm, low memory) is 1.959 s for 2.a on the Core Ultra, of which
π2 about 1.75: with −15% on π2, about **1.70 s** (2.b: 1.195 s); on the Ryzen, 2.a's 2.536 s would become about
2.4 s. With the aggregation (six openings, at 23, 23, 27 variables against 2.a's 24, 24, 28: about 2.a's 0.89 s) on
the Ryzen: about **3.3 s** end to end against 2.a's 3.43 and 2.b's 2.44. The witness plan and `Memory::Low` do not
take the option (§7), so neither the pipeline nor a phone was run. On phones the encode and the trees' hashing
dominate (`docs/prover.md`), which is where the packing gains (`W`, `Q` and the openings halved): the gain there
may be nearer the Core Ultra's or above; unknown until run.

## 6. What was counted and set aside

- **Lanes as `K` words** (64 bits a cell): ρ is a linearized polynomial of degree up to `2^63`, or Frobenius chains
  in a normal basis (356 squarings a round); χ needs the 64 component values at `t` (1.5 KB of calldata) or a
  sumcheck (`x5h-gkr`: ≥ 94K gas). Dead at this gas.
- **Subfield packing of bits of one state** (pairs `z`, `z + 32`): ρ's rotations swap the pair's order lane by lane;
  the swap is `ω a²`, but mixed with χ it costs degree 4 or more cells. Two instances avoid it.
- **Product cells** (`bc` as a cell, to stay at degree 2): 3.2 positions a bit and round, D8t's own. Degree × cells
  is conserved: only the quotient's layout gains.
- **S32's rows packed** (`2^22`): would fit (about 3.7M positions, estimated), but the sumcheck fold of a cubic form
  takes 15 rounds and three claims on `W` (about 1,170 B, 80K gas), or 32 fold values (78K); by this note's
  measures the prover would gain 15 to 20% on 2.b. Not built.
- **Lookups for χ**: a second logarithmic-derivative column (`3N` more words in `Q`); no gain over degree 3.

## 7. Remaining

1. The witness plan (`circuit::plan`) for the packed sponge (the first permutation's output as a native Keccak-f of
   replayed words, or two passes), then the pipeline, `Memory::Low`, files, phones.
2. The prover's slots step and the χ groups' numerators (§5); the low-memory mode.

3. 128 and 400 signatures under `2^23` (§2).
4. A second adversarial review (the fix of §2, the prover, the contract), the pins, then the Lean.

## 8. Commits

`19d618c6` the algebra; `1ce705e1` the gadget; `8913c9f1` the real circuit; `8954eef4` π2's PIOP on cubic formulas,
end to end; `4696013d` `tests/packed.rs`; `f24766a3`, `29b50ae5`, `2a0eefff`, `a5be09ca`, `621ebe04` the prover's slots
(the constant from sums over `V`, three cosets, eight lanes, `σ` kept); `ebf3ae0e` the second input's bits checked
(the soundness fix).
