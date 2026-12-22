<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night note `mtsplit`: can the quotient table `T` be halved?

Goal (the night's brief): halve `T`, the membership proof's quotient table (`2^28` words: about three quarters of
the prover's hashing and its memory peak), **without adding gas** (v5c then: 313 B, 3 claims, 35,776 gas; today v5d's frame, `eipfaithful.md`), keeping zero
knowledge and about 126-bit soundness.

**Result: not without adding gas or a new zero-knowledge theorem.** Section 1 shows why `T` is `2^28`, as a product
of three independent lower bounds of the present design; section 2 goes through every direction found (the brief's
and others), each with the obstacle that stops it; section 3 says what would have to give. On the way, a prover
change the quotient's structure allows (section 4): **`E_0 .. E_2` no longer kept**, the `b` correction made on
`q`'s values with a closed-form coefficient extraction: peak **3.56 → 3.18 GiB**, the same proofs, time +0.5% (Core Ultra 7 265).

Notation as [`../membership/V5Z.md`](../membership/V5Z.md) and [`mgas.md`](mgas.md) (v5c): `K = GF(2^64)`,
`E = K[Y]/(Y^3 + Y + 1)`, `n' = 2^23` points of `T'`, `R'` the rows, `D = D_u D_v`, `ζ = Z' y`.

## 1. Why `T` is `2^28`

`T`'s size is (the `E`-coefficient positions its claim reads, over coordinates whose weight depends on `s`) × (the
`K`-slots a position takes). Each factor has a reason.

### 1.1 The data: `3n'` coefficients of `E`

The identity `Z' q = h D + N` (`N` the numerators, gate and pins), `Σ_{T'} h = 0`:

- `deg D = 2n'`: `D = (α + y)(α + σ_u)(α + y + 1 + γ)(α + σ_v)` with `σ_u`, `σ_v` of degree `n' − 1`. **The degree is
  forced by the calldata**: the verifier evaluates `D(s)` and the numerators `S_u D_v`, `S_v D_u` from the two
  revealed wiring values `σ_u(s)`, `σ_v(s)`; any lower-degree stand-in for `D` on `T'` (an interpolant, `deg < n'`)
  is a different polynomial off `T'`, whose value at `s` the verifier does not have. (A wiring polynomial of lower
  degree would need a wiring permutation of low degree on `T'`; the circuit's is generic, `mgas.md` §4.1.)
- So `deg(h D) = 3n'`, `deg N = 3n'` (`ũ S_u D_v`; the gate term `Z_{R'+1} G` is `2.5n'`), `deg q = 2n'` (two digits
  `A_0`, `A_1`), and `h` (`P = y h`) is `n'` more: **`3n'` positions**, rounded to `4n'` (the kind and digit bits;
  the fourth quadrant holds only `B_1 = b`).
- No other split helps: `Z' q + D h` determines `(q, h)` uniquely in degrees `< 2n'` and `< n'` (the map is a
  bijection onto degree `< 3n'`, `Z'` and `D` coprime), and **the only claim-invisible shift** of `(q, P)` within
  those degrees is `b (D, ζ)` (`Z' Δq + (D/y) ΔP ≡ 0` forces `D | Δq`): one `E`-dimension, which the `b` correction
  already spends on `q`'s coefficient `n'`.

### 1.2 The masks: three fixed-weight coordinates, `8` slots a position

Zero knowledge over plain WHIR (`ZK_PLAIN_WHIR.md` §9, Theorem 5) needs, for the claim's coordinates:

- an **in-lane** kernel, invisible to the claim, for the opened rows: the limb bits (`E` as 3 `K`-limbs in 4 slots,
  one relation `κ`);
- a **partner** at the first variable WHIR folds, also invisible to the claim, to cancel `f_1` modulo `E κ` and the
  claim's six round polynomials: the lane bit `a` (claim coordinate `0`).

A coordinate is usable only if its claim weight is known when `T` is committed (before `s`). `T`'s claim reads the
coefficient bits, the digit and the kind with weights that depend on `s` (and `α`): only the limb bits and `a` are
fixed. And **a fixed-weight coordinate carries no data**: two polynomials read with fixed relative weights are one
polynomial (the claim sees their combination only). Moreover the masks invisible to every claim of `T`'s form are
exactly the `κ`-masks: a mask read at `P(s)` for every `s` contributes `Z'(s) M_q(s) + (D(s)/s) M_P(s)`, zero for
all `s` only if `M_q = M_P = 0` as polynomials over `E` (the shift above aside). So, per position, `8` slots (`2`
limb bits and `a`) of which the claim sees `3` `K`-dimensions: capacity `3/8`. A layout with two fixed bits leaves a
kernel of dimension `1` per 4 slots, which cannot both mask each lane's rows and give the partner its `3` dimensions
(`ZK_PLAIN_WHIR.md` §5, "The limbs instead of `a`").

### 1.3 Together

`T = 8 × 4n' K`-words `= 2^28`. Halving needs `2n'` positions (§1.1 broken) or capacity `3/4` (§1.2 broken).

## 2. The directions, one by one

| direction | what it would give | why it fails (or costs) |
|---|---|---|
| **The digit as the third fixed coordinate** (no `a`; `mprov.md`) | `T` at `2^27`: coefficient bits and kind `s`-dependent, limbs and digit fixed | the claim then reads `(1 + p) A_0(s) + p A_1(s)` for a constant `p`, the verifier needs `A_0(s) + ζ(s) A_1(s)`: one more value (`A_1(s)`), which no claim binds (a revealed `A_1(s)` absorbs any error) |
| **Coefficient bit 0 as the fixed coordinate** (read `s` and `s + 1` together, as the witness claim does) | a fixed coordinate that is a *data* coordinate of every polynomial, so no capacity lost | at a fixed bit-0 coordinate the claim reads `a F(s) + b F(s+1)` for every polynomial `F` in `T`, so the verifier needs the identity at `s` and `s + 1` combined with one ratio for all quadrants. With the digit polynomial `Z'` instead of `Z' y` (`Z'(s+1) = Z'(s)`), `q`'s two digits pass; the kind's ratio `D(s)/s` against `D(s+1)/(s+1)` does not (it would need `D(y+1)/(y+1) = D(y)/y`, i.e. the wiring's labels pair-invariant). And `ζ = Z'` itself breaks soundness: a cheating `B_1` then moves `Σ_{T'} h` by `Z'_lin B_1(0)` (`ζ = Z' y` is what makes `B_1` harmless, V5Z §3) |
| **Interpolated denominators** (`D`, `S_u D_v`, `S_v D_u` replaced by their interpolants on `T'`, `deg < n'`) | identity degree `2n'`, `deg q < n'`: `2n'` positions | the verifier needs the interpolant of `σ_u σ_v` at `s` (one more revealed value, **+1,536 gas**, and the index doubles), and the gate `Z_{R'+1}(y) ũ(y) ṽ(y+1)` stays at `2.5n'` (`deg q = 1.5n'`, positions `2.5n'`, still `2^28`) |
| **A selector-free gate** (the gate symmetric under `y ↔ y + 1`, so that it holds on all of `T'`) | removes the `0.5n'` of the selector | χ (`out = a + c + b c`) is not invariant under any pairing of its four cells into `ũ`- and `ṽ`-pairs swapped together (checked for the three pairings); a symmetric form `out' = a' + b c` needs `a' = a + c` as an extra XOR row per χ (`+1600` rows a round: the circuit, `92.5%` of `2^22` rows, has no room) |
| **Four cells a point** (quarter domain, one gate a point, no selector) | gate degree `2n''` | `deg Π D_j` stays `≈ n` (each `σ_j` of degree `n/4`): `q` of `n` positions plus `h` of `n/4`, `1.25 n → 2n` after rounding; and four wiring values revealed (`+3,072` gas) |
| **Move part of `q` into `W`'s unused space** (`W` is `2^26` for `2^24` data words) | `T` smaller by the moved part | `W` is committed before `α`; `q` and `h` depend on `α` non-polynomially (`h = N/D` on `T'`). The `α`-free parts (the gate's quotient, `K`-valued, `1.5n'`) are not what makes `T` large (`h D` is `3n'` by itself) |
| **`W` into `T`'s unused slots** (`mprov.md`) | one commitment and claim fewer | `T`'s claim reads `ũ` at `s` only; `ũ(s + 1)` unbound (`mprov.md`) |
| **Commit a product column in `W`** (lower the identity's degree) | the gate linear | the product must then be checked: a quotient of `1.5n'` again, in `W` (`W` at `2^27`), and `T`'s `h D` stays `3n'` |
| **A sumcheck-free fold of the digit's weight into the point** | the digit fixed | the claim point is one point over `T`'s bits; the digit's weight `ζ(s)` is a function of `s`, and fixing it means evaluating at `s` with `Ŵ_23(s)` fixed: a coset of `T'` (`2^23` points), no entropy |
| **Drop `a`, hide with the padding rows' randomness** (`T` at `2^27`, κ-masks only) | `T` at `2^27`, `1.13–1.25 s` measured on the previous PCS (`V5Z.md`) | level 0's round polynomials then reveal six partial evaluations of the data (one a round, `S_i(1 + z_i)`, the one out-of-domain point's part can't cover it), and `f_1` is the fold of the data, not zero: WHIR's later levels see it. With the limb bits at the top of the in-lane index (as now) they are level 1's lane bits, so level 1's rows show the four limb lanes apart (three combinations of the data a row and coefficient group: about `12 · 72` values of `E`); at the bottom (in-lane at level 1), `f_2 = fold(f_1)` keeps a data part no `κ`-mask can cancel. The padding rows' randomness reaches `q` (not `h`: at the padding rows `S = 0` and the gate holds, so `h = 0` there), about `950,000` `K`-dimensions; a proof would need a rank theorem over WHIR's query sets (discrete, not open to Schwartz–Zippel) for every level. Not a theorem we can write tonight |

## 3. What would have to give

- **+1,536 gas** (one revealed value, the interpolant of `σ_u σ_v`) **and** a selector-free gate (a circuit change
  costing rows): then `q` of `n'`, `T` at `2^27`. The gas is excluded by the brief.
- **A new zero-knowledge theorem for WHIR**: `T` masked by `κ` alone (in-lane, invisible to every claim of its
  form), the level-0 round polynomials' six leaks and `f_1`'s later levels covered by the witness's own randomness.
  `ZK_PLAIN_WHIR.md`'s construction makes `f_1 = 0` (so WHIR's later levels never matter); without `a` that is
  impossible and every level must be analysed. A research item, not a night's.
- **A different arithmetization** with a quotient table of `2n'` positions: the denominators' degree is the root
  (`§1.1`), so a copy argument whose verifier-side terms are of degree `n'` with two revealed wiring values. None
  known.

### 3.1 The one lead: halve the circuit instead (nets in the copy argument)

An independent brainstorm (a subagent given the problem and the failed directions above, no code) reached the same
verdict for `n' = 2^23` (by a Bézout count: `Z' a + D b = N` has its small solution unique, positions `n' + deg D`)
and one way around it: **halve the domain**, `n' = 2^22`, which halves `W`, `T` and the index together, with the
verifier, its five revealed values and three claims unchanged in form.

- The copy term `Σ_c w(c) (1/(α + own(c)) + 1/(α + ptr(c)))` has, at each label `ℓ`, the residue `w(cell ℓ) + Σ_{ptr(c)
  = ℓ} w(c)`. With `ptr` a permutation, every residue pairs two cells (copies). **With `ptr` any function, a label's
  "net" is a `K`-linear (XOR) relation of any size, for free**: the identity, the verifier and the contract are the
  same polynomials (`S_u = y + σ_u` etc., `σ` no longer a permutation); soundness's step 4 reads "every net sums to
  zero" instead of "copies"; a cell no one points to and pointing to itself is a free zero.
- Rows would then be needed for χ's ANDs only, and for fan-out: each cell lies in two nets at most (its own, the one
  it points to), so a value used in several XORs needs copy rows (`X = 0`: `V = Y + C`, whose `Y` and `C` pointers
  are two more uses). θ (`A' = A ⊕ D`, `D = P_{x−1} ⊕ P_{x+1}`, `P` the column parities) needs `D` five times and
  `P` twice; the brainstorm's count is about `0.6` copy rows per AND.
- **Budget**: `2^21` rows against `34 · 24 · 1,600 = 1,305,600` ANDs leaves `0.6` rows per AND, minus the anchors,
  pins and statement rows and a few dozen padding rows (`V5Z_HIDING.md`'s rank argument needs about ten rows, not the
  315,689 the present layout happens to have). **At the edge**: it fits only with a θ gadget near `0.55` rows per AND.
- What it needs besides: a circuit compiler for nets, the pole condition (P5z) redone for nets (`B ≡ 0` must still
  force every gate error), the padding rows' and the revealed values' uniformity at `2^21` rows. The decisive first
  step is a row count of one Keccak-f round under "two nets a cell, rows only for χ and fan-out" (not done tonight).
  If it fits, it is the largest prover gain available to the membership proof (every table halved, about `−45%` of
  the prover), with the gas unchanged.

The brainstorm's other directions, all dead under the constraints: `E = GF(2^128)` for `T` (two limbs; about 103
bits at `s`, and no in-lane kernel left), `K`-valued helpers by norms (the denominators' degree triples), the
identity's degree-1 fractions removed in closed form (needs `ũ(α)`, more openings), no quotient (a zerocheck by
sumcheck: tens of revealed values), a symmetric gate (on bits it forces a swap, no AND).

## 4. Kept: the `b` correction on `q`'s values (`33ba5476`)

`mprov.md` listed two quotient-side memory items: `σ` on the coset per proof (`−256 MiB`) and `E_0 .. E_2` dropped
(`−384 MiB`).

**`E_0 .. E_2` dropped.** The `b` correction adds `b D` to `q` (`b` making `q`'s coefficient `n'` vanish), which
needed `D`'s coefficients (`Σ α^k E_k`, `E_0 .. E_2` kept in the index, `2n'` words each). Now `b` is found from
the coefficients `n'` of `q` and of `D`, read off their values on the quotient's coset, and `b D` is added to `q`'s
values before their one interpolation. The coefficient `n'` of `f` (`deg f < 2n'`, novel basis) is

  `f_{n'} = Σ_{y ∈ half 0} f(y) ℓ_0 / y + Σ_{y ∈ half 1} f(y) ℓ_1 / y`:

with `w = X_{n'} = Ŵ_{m−1}`, the coset's vanishing polynomial is `a (w^2 + w) + 1` (Cantor basis), the Lagrange
polynomial of `y` is `a R_y (w + w(y) + 1) / Z_A'` with `R_y = (w(x) + w(y))/(x + y)` of degree `< n'`, so its
coefficient `n'` (its quotient by `w` at `0`) is `a R_y(0)/Z_A' = w(y)/(w' y)`, `w` constant on each half
(`Index::coefficient_weights`, calibrated on `X_{n'}` itself and tested against the interpolation). `1/y` comes from
the pins' block inversion (`Z'/(y Z_{P'})` inverted once, then `ρ` and `1/y` by one product each). The index keeps
the denominator's three scalars. Proofs unchanged (digest `131bcb9b…`, `proofs_are_pinned`, full-size completeness).

| | base (`ea5a574b`) | `33ba5476` |
|---|---:|---:|
| Core Ultra 7 265 (AVX2, 8 P-cores), medians of four interleaved | 2.095 s | 2.106 s (+0.5%) |
| EPYC 9355P (AVX-512, `taskset -c 0-7`), medians of three interleaved | 1.059 s | 1.068 s (+0.9%) |
| peak memory (both) | 3.56 GiB | **3.18 GiB** |

The time is `q`'s second pass (`b D` added to the values, `D` made again from `σ` on the coset: `q` 175 → 205 ms on
the Core Ultra) less the `b` section's mixed sums (46 → 33 ms). The peak is now at `T`'s commitment (3.18 GiB), then `T`'s
opening (2.9): `mprov.md`'s "T's first sweep in halves" was the next step down (in `crates/whir`, since removed: `nowhir.md`).

**`σ` on the coset per proof: rejected (measured).** Two more columns in each half's forward transforms: `q`'s span
`175 → 207 ms` on the Core Ultra (`+32 ms`, `1.5%`) for `256 MiB`; fusing them into the columns' transform saves nothing (the
transforms are bound per column). With `D`'s coefficients made per proof instead (an inverse transform of three
more columns, `+45 ms`) the two together cost `+85 ms` (`+4%`) for `0.54 GiB`: the values-domain correction above
gets most of the memory for almost no time.
