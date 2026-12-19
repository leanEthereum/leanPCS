<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# Night note `mxor`: XOR nets in the copy argument, to fit the membership circuit in `2^21` rows?

The lead ([`mtsplit.md`](mtsplit.md) §3.1): let the copy argument's pointers be any function instead of a
permutation, so each label's residue becomes a free XOR relation. Rows would then be needed only for χ's ANDs and
for fan-out, and the circuit might fit `2^21` rows, which halves `W`, `T` and the index with the gas unchanged.

**Verdict: no, not as stated, and not cheaply in the corrected form.**

1. **As stated it gives nothing** (§1, a theorem). With the present identity (each cell's own label is its own
   position, injective), a function `σ` forces every cell that is not on a cycle of `σ` to zero. The copy argument
   then expresses exactly what a permutation expresses: no XOR relation at all.
2. **The corrected form** (§2) needs a non-injective own-label map `τ`: a cell `c` lies in the nets `τ(c)` and
   `σ(c)`. The verifier must evaluate `τ` at `s`. A committed `τ` doubles `deg(D_u D_v)`, so `T` does not shrink,
   and it adds two revealed values (+3,072 gas). So `τ` must be a fixed polynomial of degree 1 or 2, and that only
   allows fixed pairings of cells (§2.3).
3. **The row count** (§3, a verified counter). Even in the unconstrained model (any two nets a cell, which the
   cheap verifier cannot have), the best gadget found gives **2,063,324 rows: 98.4% of `2^21`**. It fits by 33,828
   rows, and only when the last round is pruned to the digest's four lanes. Without pruning it is about 2.11 M, which
   does not fit. A budget identity (§2.4) explains why it is tight: θ uses exactly the XOR capacity of the χ rows
   (2 per AND), so every port lost to locality costs a third of an extra row.
4. **With a cheap `τ`** (a pairing), the gadget must also respect the pairing. Nothing found fits, and the
   unconstrained count leaves only 0.026 rows per AND of slack. **The idea is not worth implementing.** §4 has the
   one search that could still change this verdict, and what an implementation would need.

Notation as in [`../membership/V5Z.md`](../membership/V5Z.md): `K = GF(2^64)`, cells `X, Y, C, V` of a row with the
gate `V = Y + C + X·C`, `R` rows, `n = 4R` cells.

## 1. Function pointers with injective own labels: nothing new

The copy part of `Σ_{T'} h` is `A(α) = Σ_c w(c) [1/(α + ℓ(c)) + 1/(α + σ(c))]`, where `ℓ` is the cell's own label
(a bijection of the cells onto the labels) and `σ(c)` its pointer. Its residue at the label `ℓ(x)` is

  `w(x) + Σ_{c : σ(c) = ℓ(x)} w(c)`,

so `A ≡ 0` iff every **net** `{x} ∪ σ⁻¹(x)` sums to zero (a cell with `σ(c) = ℓ(c)` appears twice and cancels).

**Theorem.** If `ℓ` is injective and `σ` is any function from cells to labels, then `A ≡ 0` iff `w` is constant on
every cycle of the functional graph `x ↦ ℓ⁻¹σ(x)` and zero on every other cell (a pointer to a label outside `ℓ`'s
image only adds a net `σ⁻¹(ℓ) = 0` and makes it worse).

*Proof.* Read the nets as a graph: the vertices are the labels, and cell `c` is the edge `{ℓ(c), σ(c)}`. A vertex
equation says that the edges at it sum to zero, so `A ≡ 0` iff `w` lies in the cycle space (over the
characteristic-2 field `K`, the kernel of the incidence map is the cycle space). Every vertex `ℓ(x)` owns exactly one
edge, `x`'s. So each connected component has as many edges as vertices: it is unicyclic, and its cycle space has
dimension 1, carried by the component's cycle. Tree edges are 0, and the cycle's edges share one value. ∎

So "each label's residue is a free XOR relation" holds label by label, but every cell heads its own net: a leaf is
forced to zero, and the zeros propagate up the trees. Gates cannot help, because `A ≡ 0` is separated from the
gates' part `B` by `Y^3` (V5Z §3, step 4).

## 2. The corrected form: a non-injective own label `τ`

### 2.1 The identity

Replace the own label `y` (`y + γ` for `ṽ`) by public maps `τ_u(y)`, `τ_v(y)`:

  `S_u = τ_u + σ_u`, `D_u = (α + τ_u)(α + σ_u)` (likewise `v`); `A(α) = Σ_c w(c) [1/(α + τ(c)) + 1/(α + σ(c))]`.

The residue at a label `λ` is `Σ_{τ(c) = λ} w(c) + Σ_{σ(c) = λ} w(c)`, and a cell with `τ(c) = σ(c)` cancels. So
`A ≡ 0` iff **every net sums to zero**, where a net is any set of cells and each cell lies in exactly two nets (or
in none). The degree count changes too. With `V` the labels used, the nets have rank `V − (components)`, and the
gates (`R` equations) must leave exactly the `I` inputs free, so `V = 3R − I + comps`. The own labels must therefore
merge about a quarter of the cells (`V ≈ 3R` against `n = 4R`). An injective `τ` gives `V ≥ 4R`, which is §1 again.

What the verifier needs: `τ_u(s)`, `τ_v(s)` (for `S`, `D` and the copy claim's kind coordinate), nothing else. The
contract's form is unchanged: same claims, same revealed values, same transcript shape.

### 2.2 Soundness, sketched

- **Copies (`A ≡ 0`)**: every net holds. As before (V5Z §3), with the `4n'/|E|` Schwartz–Zippel term, and `α` not a
  label.
- **Gates and pins (`B ≡ 0`)**: [`V5Z_POLES.md`](../membership/V5Z_POLES.md)'s peeling over the cells' two edge ends
  becomes peeling over the nets. A row's term has poles at its two owned cells' `τ` and `σ` labels. Shared labels
  create more double poles, and a net shared by several rows' owned cells gives more than two terms at one label. The
  condition (P5z) must be restated as "the peeling over nets ends with every term" and evaluated on the circuit. It
  is not automatic: a net owned by `k > 2` terms needs `k − 1` of them peeled first.
- **The circuit**: nets and gates must have the honest assignment as their unique solution. For the gadget of §3
  this holds by a triangular order (§3.2). It is checked on honest values only by the counter, not by a rank
  computation.

### 2.3 What `τ` the verifier can afford

- **A committed `τ`** (two more index columns): `τ(s)` revealed and bound by the index claim, which is +2 elements of
  `E`, +48 B, **+3,072 gas**. Worse, `D_u D_v = (α + τ_u)(α + σ_u)(α + τ_v)(α + σ_v)` then has degree `4n'`
  instead of `2n'`. `T`'s positions become `n' + 4n' = 5n'` against today's `3n'`, so `T` at `n' = 2^22` is `2^28`
  again. **The halving is lost where it matters most** (`T` is about three quarters of the prover's hashing).
- **A fixed `τ` of degree ≤ 2** (the verifier pays a few multiplications, the identity's degrees grow by `O(1)`):
  - `τ_v(y) = y + c`, `c ∈ T'`: `ṽ(y)` shares its own net with `ũ(y + c)`. With free row placement this pairs the
    rows by the involution `r ↔ r ⊕ c`, with nets `{Y_r, X_{r'}}`, `{V_r, C_{r'}}`, `{Y_{r'}, X_r}`, `{V_{r'}, C_r}`.
    With `c = 0` the pairs are `{X, Y}`, `{C, V}` inside a row; with `c = 1` they are `{Y, C}`, `{V, X}`.
  - `τ(y) = y^2 + y` (kernel `{0, 1}` in the Cantor basis, `β_0 = 1`) on `ũ`, on `ṽ` (with an offset), or on both:
    the pairs `{X, C}` and/or `{Y, V}` of a row.

  Every own net is then one such pair plus any pointers, the other nets being pure hubs (labels outside `τ`'s
  image). **The gadget must put each pair in a common net.** §3's gadget does not: for example, no χ row's `V` shares
  a net with its own `X` or with a row it can be paired with by an involution, since `x ↦ x − 2` on `Z_5` has no
  involutive form. Fitting it would take relay cells, that is, rows.
- The pairing options are not free either. With `{Y, V}` sharing a net (`τ_v = y^2 + y + γ'`), the gate turns that
  net into "the pointers into it sum to `p`". This wastes one unit of the budget below a row, which is fatal on its
  own (§2.4).

### 2.4 The budget: θ uses exactly the χ rows' XOR capacity

Count degrees in the net graph (vertices = nets, edges = cells): `Σ_v deg v = 8R`, and `V = 3R − I + comps`, so

  **`Σ_v (deg v − 2) = 2R − 2(comps − I)`**.

A net of size `k` does `k − 2` two-input XORs, a copy (`k = 2`) none. So the circuit has **2 XORs of capacity per
row**, whatever the structure. Keccak's linear layer needs, per round, 1,280 XORs (the column parities), 320 (`D`)
and 1,600 (`a + D`); χ's own `b ⊕ AND` is absorbed by the gate (`V = Y + p`, `Y` a copy of `b`). That is **3,200 =
2 × 1,600**: exactly the χ rows' capacity, with no slack. Every port that cannot be used where it is (a dead port, a
value out of uses) must be paid by extra rows. An extra row brings `+2`, or `+3` when its gate does a useful XOR
(`X = 0`: `V = Y + C`). So `aux ≥ waste / 3`.

Locality makes waste unavoidable in the gadgets tried. Each `b` value must sit in two cells (`X` of row `x − 1`,
`C` of row `x − 2`), each `D_x` reaches five lanes, and each `P_x` reaches two `D`s. A cell defined by a net has one
spare port, and only a gate-defined cell (`V`) has two.

## 3. The row count (`mxor/count_nets.py`, run on h4)

### 3.1 The model and the check

The counter builds the whole membership statement: `y = H(x | 0x11..)`, the leaf `H(x | 0x22..)`, 32 levels of
selection and hashing, the 8 public words' packing and the anchors. It uses the **unconstrained** model (each cell
in exactly two arbitrary nets, dead ports in one root net whose equation is implied). On random witnesses it checks
that **every net and every gate holds on the honest values, every cell is in exactly two nets, the root net holds,
and the three kinds of digests equal Keccak-256** (a reference Keccak in the script, checked on `keccak256("")`).
The packing rows (over `K`) are counted, not evaluated.

### 3.2 The gadget (per round `k`, column `(x, z)`)

- **χ rows** at `(x, y, z)`: `X` and `C` hold `b[x+1]`, `b[x+2]`. They are the two holders of each `b`: the first
  holder is defined by a net, the second copies it. `Y = b[x][y]` for lane 0 and `Y = b[x][y] + D_x(z)` for lanes
  1–4, so `V = a` (lane 0, up to ι) and `V = a + D = b'` (lanes 1–4).
- **θ row** `(0, P_{x−1}(z), P_{x+1}(z−1), D_x(z))`. Its gate does the `D` XOR. `P` is defined in a `Y` cell by the
  net of the column's five `V` (lane 0 gives `a`, lanes 1–4 `a + D`, so four `D`s cancel, plus ι). Its copy into
  another θ row's `C` costs one port. `X` is a pendant zero.
- **Next holders**: lanes 1–4 copy `V`, lane 0 takes `V + D` (+ ι).
- **D's five uses** (four `Y` nets, lane 0's target) against the θ row's two ports, so **two fan-out rows** `(0, D,
  0, D)` a column.
- Before round 0: `P` from the input bits, each target `:= a + D` (five uses of `D`). Last round: only the digest's
  256 χ rows (lanes 0..3 of plane 0), `Y = b`, `V = a`.
- Merkle level: one χ-type row a bit (`keep` chained through the `X` cells, `differ` a net, `Y` = node) gives
  `left`. One `X = 0` row gives `right = left + differ`. A `x` bit (used by two hashes) takes one fan-out row.
- The triangular order (uniqueness): given `b^k` in the holders, `p` is known. `Y` (from `b` and `D`) and `D` (from
  the θ row's `P`s, which read `V = Y + p`) look circular. But the `P` net reads four `(a + D)` and one `a`, so its
  value does not depend on the `D` cell's value. `P`, then `D`, then `Y`, `V` and the next holders follow in order.

**A first gadget failed (kept as a negative result).** It put `Y = D` in all five lanes, chained through the `Y`
cells as free copies, with `V = D + p` and `b' = b + V`. It is one port short in every lane. Each `b'` must be
defined in two holders (one fresh definition needing `b` and `V`, one copy), plus the next `P` net, from two holder
spares and two `V` ports. `V`'s second port carries `D + p`, which is the wrong value.

### 3.3 Result

`python3 -I count_nets.py --levels 32` (h4, 5 s):

| rows | count | per Keccak-f |
|---|---:|---:|
| χ (23 full rounds + 256 in the last) | 1,259,904 | 37,056 |
| θ (`D` rows, 24 a permutation × 320) | 261,120 | 7,680 |
| fan-out (`D`: 2 a column a round; `x`; the constant 1) | 516,920 | ≈ 15,200 |
| selection (2 a bit a level) | 16,384 | |
| inputs, packing, anchors | 8,996 | |
| **total** | **2,063,324** | **98.4% of `2^21`**, 1.58 a Keccak AND |

This fits by **33,828 rows**, which is enough for the padding rows' rank argument
([`V5Z_HIDING.md`](../membership/V5Z_HIDING.md) needs about a dozen). It does so only with the last round pruned
(−45,696 rows). Unpruned, the same gadget needs about 2,109,000 rows and does not fit. Each column carries 3 extra
rows for 5 ANDs (0.6 a AND), which is the brainstorm's estimate.

## 4. Why not, and what could still change it

- **In the model the verifier can afford, it does not fit.** The 1.6% margin above is for arbitrary net
  membership, which needs a committed `τ`, and that loses `T`'s halving (§2.3). A degree-≤2 `τ` forces fixed pairs
  per own net. §3's gadget violates them in almost every net, and repairing that takes relay cells. The margin is
  0.026 extra rows per AND, about 3.5% of the gadget's 0.6, so the repair would have to be essentially free.
- **The only open door**: a gadget whose waste is far below §3's (about 12 dead ports a column, 3.15 M root ports in all), found by a search
  (SAT or ILP) over one round's port assignment under one of the five pairing options. The budget (§2.4) allows
  waste down to zero in principle, so the lower bound is not proved. No gadget tried came close: the `{Y, C}, {V, X}`
  pairing (`τ_v = y + 1`) gives a free in-row copy `Y = C` and puts the product in the `{V, X}` net, but it leaves
  `V`'s pointer dead (one wasted unit a row, about 0.33 extra rows a AND by the budget) before `D`'s fan-out is even
  paid. I would not spend more night time on it.
- **If such a gadget were found**, the implementation would need:
  - the compiler: nets with own pairs, the identity with `τ`'s fixed polynomial, the contract evaluating `τ(s)`;
  - (P5z) restated over nets and evaluated;
  - the masks at the new sizes: `W` `2^25`, `T` `2^27`, the index `2^23`, `T`'s sparse mask runs unchanged in
    form;
  - the padding rows: the 2^21-row circuit's spare rows instead of 315,689, still far above the dozen the rank
    argument needs.

  The gain is the brainstorm's estimate (every table halved, about −45% prover time and memory), not measured.
