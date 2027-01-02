<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# π1 of a stock leanVM proof

π1 proves that the stock leanVM verifier accepts a proof U of a fixed program for a 32-byte public input. In PLONK
terms π1 is a proof of one fixed circuit. The circuit has advice cells, one custom gate, a table of Keccak-f[1600] calls,
fixed cells, public cells, copy constraints and shuffles. The Keccak-f calls are proved by the packed χ argument.
The copy constraints and the shuffles are proved by one linear (logarithmic-derivative) argument. π1 commits three
leanPCS tables and leaves one point claim on each. π2 proves π1's verifier without its openings
([`recursion.md`](recursion.md)).

The circuit of the leanVM verifier is in [`verifier_circuit.md`](verifier_circuit.md). Code is in
`crates/leanvm/rec_1` (the circuit type, the setup, the prover and the verifier of π1) and
`crates/leanvm/verifier_circuit` (the circuit and its witness from U).

## 1. Statement and public values

| symbol | meaning |
|---|---|
| `P` | the program, its stacked bytecode of `2^L` words |
| `S` | the range of the setup, each height class `(log_memory, h_0 … h_5, log_inv_rate)` that the stock verifier admits with a stack of at most `2^32` words ([`verifier_circuit.md`](verifier_circuit.md) §4) |
| `I` | the 32-byte public input, and `P_k`, `k < 4`, its bytes `8k .. 8k + 8` as a big-endian word |
| `U` | a proof of execution for leanVM's verifier at `179bd99f`, which the pipeline makes with `dispatch::TieredProver::prove` |
| `p_bc, v_bc` | the bytecode point in `E^L` and its value, at the end of U's verification |

The relation of one setup `(P, S)` is

```
R(I) = { U : verify_execution(P, I, U) accepts and the class of U is in S }
```

with `verify_execution` the checked entry point of leanVM's verifier at `179bd99f` (`leanvm_verifier`, `lib.rs`). π1 is
an argument of knowledge
for `R`. The extractor gives the bytes of U.

The circuit has `4 + 3(L + 1)` public cells, in this order.

1. `P_0 … P_3`, from the statement. They are the four limbs of π2's port for the public input.
2. The three limbs of each of the `L` coordinates of `p_bc`, limb `c0` first.
3. The three limbs of `v_bc`.

π1 has one public port for each `P_k` (a word port) and one for each coordinate of `p_bc` and for `v_bc` (an element
port whose three cells form one element of `E`). This gives `4 + L + 1` ports. π1's stream sends `p_bc` and `v_bc`. The
bytecode block of the fixed table `F` (§7) checks them. One setup holds each class of `S`. The recursion benchmark
proves leanVM's unified aggregation guest at `179bd99f`, a program of `2^19` instructions (`L = 23`), with
`log_inv_rate = 1` at 8 signatures.

## 2. Fields, domains and encodings

| symbol | meaning |
|---|---|
| `K` | `GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `g = x` |
| `E` | `K[y]/(y^3 + y + 1)`, an element `e_0 + y e_1 + y^2 e_2` with limbs `e_i ∈ K` |
| `β_k`, `ω_i` | the Cantor basis of `K` and `ω_i = Σ_k i_k β_k` |
| `V_r` | `{ω_i : i < 2^r}` |
| `w_r` | the subspace polynomial of `V_r`, `w_0 = X`, `w_(r+1) = w_r^2 + w_r` |
| `B_k` | the basis `Π_(l<r) (w_l if k_l else 1 + w_l)` of the polynomials of degree `< 2^r` |
| `y_l` | the `GF(2)`-linear polynomial of degree `≤ 2^(r−1)` with `y_l(ω_i) = i_l` for `i < 2^r` |

- A column of `2^r` rows is committed as its coefficients `ĉ_k` in basis `B`. Its polynomial is
  `f(t) = Σ_k ĉ_k B_k(t)`, and `f(t)` is the multilinear extension of `ĉ` at `(w_0(t), …, w_(r−1)(t))`. So a read of
  `f` at any point `t ∈ E` is one multilinear claim on the commitment. The values of `f` on `V_r` are in `K`.
- A column committed as values is read at `t` as `ṽ(y(t))`, `y = (y_0, …, y_(r−1))`. Its degree in `t` is at most
  `r 2^(r−1)`.
- An aligned coset `o + V_r` of a longer column has its own polynomial of degree `< 2^r`. Its read at `t` is one claim
  at the mixed point `(w_(<r)(t) + w_(<r)(o), w_(≥r)(o))`.
- `w_r` is linearised and its derivative is 1. So for a polynomial `f` of degree `< 2^r` and `z ∉ V_r`

  ```
  Σ_(x ∈ V_r) f(x) = Σ_k ĉ_k                          (every B_k is monic of degree 2^r − 1)
  Σ_(x ∈ V_r) f(x) / (z + x) = f(z) / w_r(z)          (partial fractions)
  ```

  The first sum is a read with weight 1 on each coefficient. The second is one read of `f` at `z`.

## 3. The circuit

| symbol | meaning |
|---|---|
| `N_K`, `h` | the Keccak-f calls and the height of the raw lanes, `2^h ≥ N_K`, `h ≥ 8` (16 packs) |
| `N_G`, `G` | the gates and the gate table height, `2^G ≥ N_G` and `(h − 2) 2^(h−1) < 2^G` |
| `p` | the pack table height, `2^p ≥` the packed element nodes |
| `κ` | the constant block height, `2^κ ≥` the constant nodes |
| `m` | the height of one half of the record table, `2^m ≥` the records of all shuffles, `m ≥ 1` |

### 3.1 The circuit type

The type is `leanvm_rec_1::circuit::Circuit`. A circuit has these parts.

- A cell holds a word of `K`. An operand of a gate is an element of `E` given by the cells of its three limbs.
- A gate `Gate { a, b, c, d }` states `d = a b + c` over `E`.
- A Keccak-f call `Permutation { input, output }` has 25 cells on each side and states
  `output = Keccak-f[1600](input)`.
- A constant pins a cell to a word of `K`.
- The public cells hold the public values, in the order of §1.
- A shuffle `Shuffle { from: Vec<[Ext; 2]>, to: Vec<[Ext; 2]> }` states that `to` is a permutation of `from`. A
  record is two operands. The two lists have equal length.
- Two uses of one cell are a copy constraint. They state that the values are equal.

`Circuit::check` evaluates each part on a witness.

### 3.2 Nodes

π1 checks copies on elements of `E`, not on single limbs. A node is a value that a copy cycle carries.

- A constant node is a pinned cell, with the value `(k, 0, 0)`, or an operand whose three cells are pinned. Two uses
  with one value are one node.
- A word node is a cell that is not pinned and that a Keccak call, a word port, a word operand of a gate or a limb of a
  packed element uses. A word operand of a gate is `(c, z, z')` with `z` and `z'` pinned to 0.
- An element node is any other operand of a gate, each operand of a record and each element port. Two operands with
  the same three cells are one node. An operand of a record or an element port is never a word node.

An element node is packed if one of its cells has another use as a word, a pin, a limb of another element node or a
second limb of the same node. A packed node gets one row of the pack table (§3.3), which holds its three limbs as words
and the element `c_0 + y c_1 + y^2 c_2` as one more use. A pack costs no gate. Each gate row has a mask bit in `F` for
each operand that is a word operand. A masked operand has zero high limbs (§5.1). So each word node holds a value in
`K`, the limbs of each element node are the values of its cells, and the compiled tables hold a witness of the circuit
if and only if the circuit has one.

### 3.3 The tables

| table | rows | a row holds | in |
|---|---|---|---|
| Keccak | `2^h` | one Keccak-f call, its 25 input and 25 output lanes `Raw(l)`, `l < 50`; the tables of `B` (§5.2) hold its first rows | `C1` |
| gate | `2^G` | one gate, operands `a, b, c, d`, each three limb columns | `C1` |
| pack | `2^p` | one packed element node, its limbs in three columns `c_0, c_1, c_2` | `C1` |
| constants | `2^κ` | one constant node, its value in three limb columns | `F` |
| records | `2^(m+1)` | rows `< 2^m` the `from` lists of the shuffles, rows `≥ 2^m` the `to` lists | `C1`, `F` |
| ordinals | `2^m` | the push tag `ord` of each second-half record | `C1` |
| public | `4 + L + 1` ports | one public value | the verifier |

Call `i` of the circuit is row `i` of the Keccak table. A padding row of the tables of `B` holds Keccak-f of the zero
state, and a row past them is zero. Gate `i` is
row `i` of the gate table. A padding row is zero. Shuffle `ℓ` takes the rows `[o_ℓ, o_ℓ + n_ℓ)` of each half, in list
order. A padding record has the shuffle number `ℓ_pad`, one more than the last, and fields zero. The record table has
two field operands `f_0, f_1`, and `F` has its shuffle column `lev`.

### 3.4 Positions, tags and the wiring

Each use of a node is a position. The blocks of positions are placed largest first, each aligned to its size. They
are, in this order, the four operand blocks of the gate table (`2^G` each), the 50 lane blocks of the Keccak table
(`2^h` each), the four blocks of the pack table (`c_0`, `c_1`, `c_2` and the element, `2^p` each), the constant block
(`2^κ`), the `f_0` and `f_1` blocks of the record table (`2^(m+1)` each), the shuffle block (`2^m`, §6.3) and the public
block (`2^⌈log2(L + 5)⌉`, ports `0 … L + 4`). The first 61 are the copy blocks. Position `P`
has the tag `ω_P`. A block at offset `o` of size `2^r` has the tags `ω_o + V_r`.

`σ` maps each position to the next use of its node, in increasing order of position, the last to the first. A position
with no node is a fixed point, `σ(P) = P`. The padding rows and the unused lanes are fixed points. `F` holds
`ω_(σ(P))` for each position of a copy block. The verifier holds the `σ` of the ports.

## 4. Commitments

| commitment | when | content |
|---|---|---|
| `F` | setup | `σ` of each copy block, the constant values, the 4 mask columns, `lev`, the stacked bytecode |
| `C1` | first | `B(0) … B(4)` of each table, `Raw(0) … Raw(49)`, `Lane(0) … Lane(49)`, the 12 limb columns of the gate table, `c_0, c_1, c_2` of the pack table, the 6 limb columns of `f_0`, `f_1`, `ord` |
| `C2` | after `α, ζ, γ, u, v` | `b_X`, `q_X` for each copy block `X`, `b_T`, `q_T` for the shuffle, `Q_W`, each in `E` as three limb columns |

`S_c = 4 · 2^G + 50 · 2^h + 4 · 2^p + 2^κ + 2 · 2^(m+1)` is the number of positions of the copy
blocks. The table gives the formulas for each commitment, with the occupied words and padded variable counts of the
unified aggregation guest.

| Stack | Occupied words | Words at capacity 32 | Variables |
|---|---|---:|---:|
| `C1` | `Σ_t 5 · 2^(d_t)` (packed states) + `64 · 2^h` (raw slots) + `50 · 2^h` (lane columns) + `12 · 2^G + 3 · 2^p + 6 · 2^(m+1) + 2^m` | 31,834,112 | 25 |
| `C2` | `6 S_c` (copy blocks) + `6 · 2^m` (shuffle) + `3 · 2^G` (gate quotient) | 15,636,480 | 24 |
| `F` | `S_c` (wiring) + `3 · 2^κ` (constants) + `4 · 2^G` (masks) + `2^(m+1)` (shuffle numbers) + `2^L` (bytecode) | 11,931,648 | 24 |

At capacity 32 the circuit of the unified aggregation guest has 10,292 Keccak-f calls. One circuit serves each
run of the guest up to the capacity. Its heights are `h = 14`, `G = 18`, `p = 17`, `κ = 10`, `m = 14` and `L = 23`.
[Verifier circuit counts](verifier_circuit.md#7-counts)

The columns of `B` of the tables take the first `R` words of `C1` and `Raw` the next `64 · 2^h`, as in §5.2 (50
lanes used). Every other column takes the next free span aligned to its size, largest first. The three limbs of an `E` column are three such
columns. The bytecode block of `F` is aligned at the offset `o_bc`. No weight reads an unused word. `n_X` is the
variable count of stack `X`, at least 16 (leanPCS), and `s = max(3, max_X n_X − d)` with `d` the row variables of
the main table.

## 5. Constraints

### 5.1 The gate table and `Q_W`

| symbol | meaning |
|---|---|
| `a_i, b_i, c_i, d_i` | the limb columns of the operands on `V_G`, and `a = a_0 + y a_1 + y^2 a_2` |
| `sel_a, sel_b, sel_c, sel_d` | the mask columns of `F` on `V_G` |
| `γ` | the batching challenge of `Q_W` |

The relations on their domains are

```
gate (1)       a b + c + d                              on V_G
mask (8)       sel_X X_1,  sel_X X_2      X ∈ {a, b, c, d}  on V_G
lane (50)      Lane(l) + Raw(l)(y)                       on V_h, l < 50
I_0(t) = Σ_k γ^k (w_G(t) / w_(r_k)(t)) M_k(t) + w_G(t) Q_W(t)
```

`Q_W` has `2^G` coefficients. A lane relation has degree at most `h 2^(h−1)` in `t`. The setup takes `G` with
`(h − 2) 2^(h−1) < 2^G`, so that its part of `Q_W` fits. The 59 relations are in the order above. The prover computes
the gate and the masks on `β_G + V_G`, where `w_G` is 1, and the 50 lane relations batched by `γ` on `β_G + V_e`,
`2^e > (h − 2) 2^(h−1)`, one coset of `V_h` at a time, where `w_h` is one constant.

### 5.2 The Keccak table with packed χ

| symbol | meaning |
|---|---|
| `p < P = 2^(h−4)` | a pack of 16 rows, row `16p + i` is instance `i` of pack `p` |
| `t = (f_t, P_t, Q_t)` | a table of `B`: the `P_t` packs from pack `f_t`, in pages of `Q_t` packs, `d_t = log2(P_t) + 13` row variables |
| `f'_t` | the first of the `P_t/16` nested packs of a table `t` of one page that has them |
| `e_0 … e_15`, `ε`, `Dec` | the embedding words `RMFE_EMBED`, `ε(b) = Σ b_i e_i`, `Dec(q) = Σ_i parity(q ∧ RMFE_PROJECT[i]) e_i` |
| `φ`, `ψ` | `φ(a) = a^2` on `E` and `ψ = φ^191` its inverse |
| `μ_z` | the trace-dual basis of `(1, g, …, g^63)`, so bit `z` of `q ∈ K` is `Tr(μ_z q)` |
| `u, v` | the challenges of the transition test |

The constants `RMFE_EMBED`, `RMFE_PROJECT` are those of the stock verifier at leanVM `179bd99f`
(`leanvm_verifier::keccak`).
`Dec(ε(b) ε(b')) = ε(b ∧ b')` for all `b, b'`, and `ε` is injective. `RC`, `RHO` and `PI` are those of
leanVM's `primitives::hash`. The crate `crates/leanvm/packed_chi` holds the argument, and π1 holds the place of its
columns in `C1` and the rounds that it shares with the bus.

#### Placement

Lane `l = x + 5y`, bit `z < 64`, round `j = j_0 + 8 j_1` with `j_0 < 8`, `j_1 < 3`. The plane is
`pl = j_0 + 8(y + 5 j_1) < 120`. Pack `p = f_t + p_l` of table `t`, `p_l = p' + Q_t g` with `p' < Q_t`, has
`B_j[x, y, z]` at word `o_t + x 2^(d_t) + p' + Q_t (z + 64 pl) + 2^(d_t) g Q_t / P_t` of `C1`. The planes `120 … 127`
hold the nested packs of a table that has them, and have weight zero in the other tables. The tables follow one another
from word 0, `o_t = Σ_(t' < t) 5 · 2^(d_t')`, and `R` is the end of
the last. `Raw(l)` starts at `R + l · 2^h`, one word a row. `Raw(l)` is the input lane `l` for `l < 25` and the output
lane `l − 25` otherwise. The ports `50 … 63` have weight zero.

Let `M = 2^⌊log2 max(16, ⌈N_K/16⌉)⌋`, with `⌈N_K/16⌉` the packs of the calls (`Packs::for_calls`).
A circuit whose packs fit in `M` has one table of `P = M` packs in one page. A circuit with `M ≥ 64` whose packs do
not fit in `M` but fit in `M + M/4 + M/64` has `P = 2M`, a main table of `M` packs in four pages and an overflow table
of one page of `M/4` packs from pack `M`. If its packs do not fit in `M + M/4`, the overflow table also holds `M/64`
nested packs from pack `f'_t = M + M/4`. Another circuit has one table of `P = 2M` packs in one page. With two tables
the page number is
the top two row variables of the main table, and the overflow table has `d − 2` row variables.

The rule is greedy and keeps the committed words of the tables near the calls. The main table is the largest power
of two of packs at or below the packs of the calls, so each of its packs is used. The rest goes to the smallest place
that holds it. The first such place is a second table of one page. The second is the last plane group of that table,
because Keccak-f uses 15 of the 16 plane groups of a pack. The last is a main table of twice the size. The bound
`M ≥ 64` keeps a page at 16 packs or more, which the prover's vector width needs.

The rule has two limits that the argument does not need. The second table is one page of the main table, `M/4` packs,
because the terminal is written for that shape. The last plane group of the main table holds no nested packs. A third
table or another size of the second table needs a new terminal, and each new terminal adds gates to π2. So a change
of the rule is compared against the pins of `crates/leanvm/rec_2/tests/pi1.rs`. Such a change moves
`Packs::for_calls` and the terminal in `crates/leanvm/packed_chi`, `Spec.Pi1.Keccak.Packs.forCalls` in
`formal/Spec/Pi1/Setup.lean` with the proofs of the packed χ layer, and the guard `Test.Capacity.layout_packs`.

A table of one page uses the planes `0 … 119` of each pack. Nested pack `e < P_t/16` of table `t` keeps its bit `z`
and its round `j_0`, and its plane group `g = y + 5 j_1 < 15` selects the pack of the table. Its `B_j[x, y, z]` is at
word `o_t + x 2^(d_t) + (e + g P_t/16) + P_t (z + 64 (120 + j_0))` of `C1`, the planes `120 … 127` of the table's pack
`e + g P_t/16`. The packs `15 P_t/16 … P_t − 1` of the table have no nested words there. A nested pack is constrained
as any other pack, with the weight `u^(f'_t + e)` in the transition test.

The unified aggregation guest has 10,292 calls, so 644 packs, `M = 512`, `P = 1,024`, `d = 22`, a main table of 512
packs, an overflow table of 128 packs from pack 512 at word `5 · 2^22`, and 8 nested packs from pack 640. The tables
hold 10,368 calls, and `R` is `25 · 2^20`.

#### One Keccak-f

For each pack `p`, indices of `x` modulo 5 and of `z` modulo 64,

```
A_(−1)[l, z] = Σ_i bit_z(Raw(l)[16p + i]) e_i            O[l, z] = Σ_i bit_z(Raw(25 + l)[16p + i]) e_i
θ(A)[x, y, z] = A[x, y, z] + Col[x − 1, z] + Col[x + 1, z − 1],   Col[x, z] = Σ_y A[x, y, z]
B_j[π(l), z + rot_l] = θ(A_(j−1))[l, z]                                                     j < 24
A_j[x, y, z] = B_j[x, y, z] + B_j[x + 2, y, z] + Dec(B_j[x + 1, y, z] B_j[x + 2, y, z]) + [x = y = 0] RC_j[z] ε(1^16)
O = A_23
```

`res_j(l, z, p)` is the residual of equation `j`, the two sides added, with `res_24 = O + A_23`. Only `B` and `Raw`
are committed. A pack that no table holds has only `res_0 = θ(A_(−1))` and `res_24 = O`, so its raw rows are zero.

#### The transition test

`wt_j(l, z, p) = u^p v^(l + 25z + 1600j)` for `j ≤ 24`, and the claim is
`Σ_(j, l, z, p) wt_j res_j = 0`. With `(θᵀwt)[x, y, z] = wt[x, y, z] + Σ_y' wt[x + 1, y', z] + Σ_y' wt[x − 1, y', z + 1]`,
`H_j = θᵀ wt_(j+1)` for `j < 23` and `H_23 = wt_24`. Collected by committed word,

| term | weight |
|---|---|
| `B_j[x, y, z]` | `L_j[x, y, z] = H_j[x, y, z] + H_j[x − 2, y, z] + wt_j(l, z − rot_l, p)`, `l = π⁻¹(x, y)` |
| `Dec(B_j[x+1] B_j[x+2])` at `(x, y, z)` | `H_j[x, y, z]` |
| `A_(−1)[l, z]`, `O[l, z]` | `(θᵀ wt_0)[l, z]`, `wt_24[l, z]` |
| the constant | `C_ι = ε(1^16) Σ_p Σ_(j<24) Σ_(z ∈ RC_j) H_j[0, 0, z, p]`, `p` over the packs of the tables and their nested packs |

#### The Frobenius form

A `GF(2)`-linear map `M : K → E` is `M(q) = Σ_(k<64) ψ^k(m_k(M) q)`, with
`m_k(M) = Σ_z μ_z φ^k(M(g^z))`. The claim is `C_ι = Σ_(k<64) ψ^k(t_k)`, with

```
t_k = [k = 0] Σ L_j B_j
    + Σ φ^k(H_j[x, y, z, p]) m_k(Dec) B_j[x + 1, y, z] B_j[x + 2, y, z]
    + Σ_(l<25, i, p) (Σ_z μ_z φ^k((θᵀ wt_0)[l, z, p])) φ^k(e_i) Raw(l)[16p + i]
    + Σ_(l<25, i, p) (Σ_z μ_z φ^k(wt_24[l, z, p])) φ^k(e_i) Raw(25 + l)[16p + i]
```

#### The six folds

For `n = 32, 16, 8, 4, 2, 1` the prover sends `msg_n = Σ_(k<n) ψ^k(t_(k+n))` in a shared round (§9, step 4) and the
verifier draws `λ_n` in the same call.

```
ν ← ν + ψ^n(msg_n) + λ_n msg_n        ν starts at C_ι
t_k ← t_k + φ^k(λ_n) t_(k+n)          k < n, the prover only
```

After the folds the claim is `ν = Σ_k f_k t_k`, `f_0 = 1`, `f_(k+n) = f_k φ^k(λ_n)`, that is

```
ν = Σ_t Σ_(row, x<5) L_t,x(row) B_t(x)[row] + Σ_row W_port(row) C1[R + row] + Σ_t Σ_(row, x<5) H'_t,x(row) B_t(x+1)[row] B_t(x+2)[row]
H'_t,x = Σ_k f_k m_k(Dec) φ^k(H_t,x)
B_t(x)[row] = C1[o_t + (x mod 5) 2^(d_t) + row],   row < 2^(d_t)
```

#### The terminal

For each table `t` the verifier evaluates `lin_x = L̃_x(r)` and `edge_x = H̃'_x(r)` at its row point
`r = (r_0 … r_(d_t−1))`, and `W̃_port(r)`, by the products below, with `ϑ_k = φ^k(v^25)` and `J_k = φ^k(v^1600)`. The
pack coordinates are the `log2(Q_t)` first and the `log2(P_t/Q_t)` last, `r_z` is the six after the first, and the
pack moment has the factor `φ^k(u)^(f_t)`.

```
pack moment         Σ_p eq(c, p) φ^k(u)^(f_t + p) = φ^k(u)^(f_t) Π_(i<log2 P_t) (1 + c_i (1 + u^(2^(k+i)))),   c = (r_(<log2 Q_t), r_(d_t − log2(P_t/Q_t)..d_t))
bit moment          Bit_k = Π_(i<6) (1 + r_z,i (1 + ϑ_k^(2^i)))
cyclic shift        Σ_z eq(r_z, z) ϑ_k^((z+1) mod 64) = ϑ_k Bit_k + eq_63(r_z) (1 + ϑ_k^64)
rotation, k = 0     Rot_0 = Rot_64 = Bit_0,   Rot_c = ϑ_0 Rot_(c+1) + eq_c(r_z) (1 + ϑ_0^64)
raw moment          Θ(ϑ) = μ_63 ((ϑ + g)^63 + (ϑ + g)^3 + ϑ^2 + ϑ g + g^2 + 1)
shifted raw moment  Θ'(ϑ) = g Θ(ϑ) + μ_63 (ϑ + ϑ^3 + ϑ^4)
embedding moment    Σ_(i<16) eq(r_(<4), i) φ^k(e_i)
round factor        Σ_(j_0<8) eq_(j_0) J_k^(j_0) · Σ_(j_1<3) eq_(y + 5 j_1) J_k^(8 j_1)
```

`μ_63 = 1/(g^2 + 1)`. For `W_port` the coordinates are 4 for `i`, `h − 4` for `p`, 6 for the port `l < 64`, and the
others up to the first cover (§9, step 6) have the factor `Π (1 + r_i)`. For the fold factor `f_k` the verifier sums the
lane
moment `Σ_l eq(r_lane, l) φ^k(v)^(l mod 25)`, with `r_lane` the six lane coordinates, over aligned runs of lanes,
`[0, 16)`, `[16, 24)`, `24` of the input and `25`, `[26, 28)`, `[28, 32)`, `[32, 48)`, `[48, 50)` of the output, each
run one moment of `φ^k(v)` (`raw_terminal`). In Lean, `runTerminal_eq` and `terminalEq` show that these runs and
products
give the multilinear extensions of the dense weights.

For a table with nested packs, write its row point as `r = (r_e, r_g, r_zj, r_pl)`, with `log2(P_t) − 4`, 4, 9 and 4
coordinates. They are those of the nested pack `e`, of the group `g` in the pack `e + g P_t/16`, of the bit `z` and
the round `j_0`, and of the plane group of the table, which is 15 at a nested word. Then `lin_x` and `edge_x` are the
sum of two parts. The first is the table's own, as above.
The second is that of a table of one page of the `P_t/16` nested packs from pack `f'_t` at the point `(r_e, r_zj, r_g)`,
times `eq(r_pl, 15) = Π_(i<4) r_pl,i`.

## 6. The copy argument and the shuffle

| symbol | meaning |
|---|---|
| `α` | the pole challenge |
| `ζ` | the record challenge |
| `X`, `o_X`, `r_X` | a copy block, its offset and its height |
| `V_X` | the value polynomial of `X` (an operand `a`, a lane `Lane(l)`, a pack limb `c_i` or `c_0 + y c_1 + y^2 c_2`, a constant column, `f_0`, `f_1`) |

In PLONK terms this is the copy argument with `σ` in fixed columns. It is the linear form of π2
([`recursion.md`](recursion.md) §6). Position `P` pulls its value at its own tag and pushes it to the tag `ω_(σ(P))`.

```
Σ_P w(P) / (α + ω_P) + Σ_P w(P) / (α + ω_(σ(P))) = Σ_k res_k / (α + ω_k),   res_k = w(k) + w(σ⁻¹(k))
```

Every residue is zero if and only if each cycle carries one value (`Pi1.Statement.CopySound`).

### 6.1 One copy block

The prover commits `b_X` and `q_X` of degree `< 2^(r_X)` with

```
b_X(X) (α + σ_X(X)) + V_X(X) = w_(r_X)(X) q_X(X)
```

So `b_X(x) = V_X(x)/(α + σ_X(x))` on the block, and the block's pushes sum to `Σ_k b̂_X,k`. Its pulls sum to
`V_X(α + ω_(o_X)) / w_(r_X)(α + ω_(o_X))`. Both are reads. The prover computes `q_X` on `β_r + V_r`, where `w_r` is 1.

### 6.2 Public ports

Port `j < L + 5` has the tag `τ_j = ω_(o_pub + j)`, the public value `pub_j` (`P_j` for `j < 4`, then the coordinates of
`p_bc` and `v_bc`, each one element of `E`) and the push tag `σ_j`. Its two terms are
`pub_j / (α + τ_j) + pub_j / (α + σ_j)`. `c_pub` is their sum.

### 6.3 The shuffle

Record `x` of the table has the field form `N(x) = 1 + ζ lev(x) + ζ^2 f_0(x) + ζ^3 f_1(x)`. The first half pulls
`N` at the shuffle tags `ω_(o_sh) + V_m`. The second half pushes `N` at the tags `ord`, a column of `2^m` words of `C1`
that no copy block holds.

```
b_T(X) (α + ord(X)) + N_T(X) = w_m(X) q_T(X)          N_T the second half, read as a coset
pulls  N_S(α + ω_(o_sh)) / w_m(α + ω_(o_sh))           N_S the first half, read as a coset
pushes Σ_k b̂_T,k
```

The residue at a shuffle tag is `N(x) + Σ_(y : ord(y) = ω_(o_sh) + x) N(y)`, a polynomial of degree 3 in `ζ`. Its
constant coefficient is `1 + #{y : ord(y) = ω_(o_sh) + x}`, so each of the `2^m` shuffle tags takes an odd number of
the `2^m` pushes. So each takes exactly one, and no push is left for a copy tag or for a value outside the tags. The
other coefficients then give equal shuffle number and fields. This is the multiset check in characteristic 2. `ord`
needs no range gate.

### 6.4 The global identity

```
I_glob = Σ_X [ V_X(α + ω_(o_X)) / w_(r_X)(α + ω_(o_X)) + Σ_k b̂_X,k ]
       + N_S(α + ω_(o_sh)) / w_m(α + ω_(o_sh)) + Σ_k b̂_T,k + c_pub = 0
```

The verifier multiplies `I_glob` by the product `D` of its `62 + 2(L + 5)` denominators, each term's coefficient the
product of the other denominators. So it has no inverse. `D I_glob` is a fixed affine form of reads after `α`. It joins
the identities at `t` (§9, step 3) as one term.

## 7. The fixed table and the bytecode term

`F` is committed once for `(P, S)`. Its root, `IV_π1` and the ports' tags `σ_j` are constants of π1's verifier. π2's
circuit records that verifier, and π2's IV binds `IV_π1`. A stock circuit records its program IV and the bytes of its
range when the verifier circuit is built.
Before committing `F`, `Setup::new` checks the range bytes and compares the stock IV of the supplied bytecode
with the recorded program IV. The committed words bind the bytecode. The digest of the wiring and the range
bytes enter `IV_π1`. Trust in the deployed setup requires reproducing its fixed root, IV and port tags.
The test `a_stock_proof_has_a_pi1_proof` compares these values for a class recorded with and without a proof.

`F` holds the stacked bytecode of `P` at `o_bc`, word `i` at `o_bc + i`, in the order of upstream `Bytecode::new` (the
values on the hypercube, least significant bit first). Upstream's last check `BytecodeValue` is
`v_bc = Σ_i eq(p_bc, i) bc_i`. π1 adds it to the joint claim with the challenge `ρ`.

```
target += ρ^4 v_bc          W_F(o_bc + i) += ρ^4 eq(p_bc, i),   i < 2^L
```

The verifier pays `eq(p_bc, r_(<L))` and the factor of the offset bits. `p_bc` and `v_bc` arrive with `C1`'s root,
before `α` and `ρ`.

`IV_π1` is the chain's state of `"leanVM-middle-iv" ‖ F's root ‖ range bytes ‖ circuit digest`. The range bytes are
the bytes of the low class, the bytes of the high class and the capacity. The bytes of a class are `log_memory`, the six
log heights and `log_inv_rate`. Each number is four bytes big-endian. The circuit digest is Keccak-256 of
an injective serialization of the circuit, so the binding of `IV_π1` to the circuit is at `2^128`. The seed therefore depends on the program and range of the setup.

## 8. Transcript

The chain is that of π2 and of the membership proof (`evm_link::chain`, [`frame.md`](frame.md) §4). It is the sponge
on Keccak-f[1600] with 24 rounds, rate 136, the domain byte `0x02` and a 40-byte state. A scalar is 24 bytes, a root
40 bytes. A call absorbs the state and the `b` bytes since the last draw and costs `⌊(40 + b)/136⌋ + 1` Keccak-f. A
wide draw takes challenge `k` from the bytes `16 + 24k .. 40 + 24k` of the rate. A sumcheck round sends `c_0, c_2` (and
`c_3` for a cubic), `c_1` follows from the target.

| call | absorbs (bytes after the state) | Keccak-f | draws |
|---|---|---:|---|
| seed | `"leanVM-middle-v1"`, `IV_π1`, `I` (88) | 1 | none |
| after `C1` | `C1`'s root, `p_bc`, `v_bc` (`40 + 24(L + 1)`, 616 at `L = 23`) | 5 | `α, ζ, γ, u, v` (wide) |
| after `C2` | `C2`'s root (40) | 1 | `t, η` (wide) |
| shared round `n = 32 … 1` | the bus round's `c_0, c_2` and `msg_n` (72) | 6 | `r_b,j`, `λ_n` (wide) |
| left factors | `a_0, a_1` (48) | 1 | `ρ` |
| cubic round `j < d` | `c_0, c_2, c_3` (72) | `d` | `r_j` |
| cover of table `t`, after round `d_t − 1` | `B̂_0, B̂_2, B̂_4` (72) | 1 | `ξ_t` |
| slot round `k < s` | `c_0, c_2` (48) | `s` | `r_(d+k)` |
| values | `C1(r)`, `C2(r)`, `F(r)` (72) | 0 | none, the claims bind them |

At capacity 32 the unified aggregation guest has `h = 14`, `L = 23`, `d = 22` and `s = 3`.
π1 sends 3,080 bytes. Its 37 chain calls take 41 Keccak-f permutations. Hashing the three opening claims
takes another 16 permutations, giving 57 in π2. A claim on `n` variables costs
`1 + ⌊(98 + 24n)/136⌋` permutations.

## 9. The verifier

The verifier is generic over the scalar, so that π2 records it (`verifier::verify`). It runs these steps.

1. It reads `C1`'s root, `p_bc` and `v_bc` and draws `α, ζ, γ, u, v`. The chain starts at the seed of §8.
2. It reads `C2`'s root and draws `t, η`.
3. It forms the identities at `t`, in this order.

   ```
   I_0                 the Q_W batch of §5.1
   I_X, X in order     b_X(t) (α + σ_X(t)) + V_X(t) + w_(r_X)(t) q_X(t)
   I_T                 b_T(t) (α + ord(t)) + N_T(t) + w_m(t) q_T(t)
   D I_glob            §6.4
   Σ_i η^i I_i = 0
   ```

   Each term is a product of two affine forms of reads, or an affine form. They give the pairs `(X_s, Y_s)` in a
   fixed order, starting with the gate (`a(t)`, `b(t)`), one for each mask (`sel_X(t)`, `γ^k X_1(t) + γ^(k+1) X_2(t)`), one for each
   copy block (`σ_X(t)`, `η^i b_X(t)`), the shuffle (`ord(t)`, `η^i b_T(t)`), and the last (every affine term, `1`).
   The verifier pads these 68 pairs to 128 with zero pairs. The claim is `Σ_s X_s Y_s = 0`, with `X̃, Ỹ` multilinear in the seven bits of
   `s`, low first.
4. It runs six quadratic rounds on the low six bits of `s` from the target 0, at `r_b = (r_b,1 … r_b,6)`. Each round
   also runs one fold of §5.2 and updates `ν`. `L_bus` is the target of these rounds after round six. It reads
   `a_0 = X̃(r_b, 0)` and `a_1 = X̃(r_b, 1)` and draws `ρ`. The remaining claim is
   `L_bus = a_0 Ỹ(r_b, 0) + a_1 Ỹ(r_b, 1)`. The form `ρ X̃(r_b, 0) + ρ^2 X̃(r_b, 1) + ρ^3 (a_0 Ỹ(r_b, 0) + a_1 Ỹ(r_b, 1))`
   is affine in reads. Its constant `κ_0` goes to the target and each read's coefficient to a weight. A read
   `coef · col(pt)` of a column at offset `o` puts `coef · eq(pt, i)` on the word `o + i`, and a limb `j` of an `E` value
   has the factor `y^j` in `coef`.
5. The joint claim on the stack index `row + 2^d σ`, `row < 2^d`, `σ < 2^s`, is

   ```
   ν + ρ a_0 + ρ^2 a_1 + ρ^3 L_bus + ρ^4 v_bc + κ_0
     = Σ_(row, σ) Σ_(Γ ∈ {C1, C2, F}) W_Γ(row, σ) Γ(row, σ)
       + Σ_t Σ_(row < 2^(d_t)) Σ_(x<5) H'_t,x(row) C1(o_t + ((x + 1) mod 5) 2^(d_t) + row) C1(o_t + ((x + 2) mod 5) 2^(d_t) + row)
   W_C1 = Σ_t L_t,x on column x of table t + W_port on Raw + Ω_C1,   W_C2 = Ω_C2,   W_F = Ω_F + ρ^4 eq(p_bc, ·)
   ```

   with `Ω_Γ` the weights of step 4. A shorter stack is extended by zero, and so are its weights.
6. It runs `d` cubic rounds on the row variables. After round `d_t − 1` of each table `t` (the overflow table first)
   it runs the cover of `t`: it reads `B̂_0, B̂_2, B̂_4`, the claimed `C1(o_t + 2i 2^(d_t) + r)`, and draws `ξ_t`. The
   weights `sw` of `C1` on the variables not bound start at the first cover `m` as zero with
   `sw_(R / 2^m) = W̃_port(r)`, and each later round folds them, `sw'_i = sw_2i + r_j (sw_2i + sw_2i+1)`. With
   `a = o_t / 2^(d_t)` and `(known, other) = (2, 1), (2, 3), (4, 3), (4, 0), (0, 1)` for `x = 0 … 4` the cover sets

   ```
   sw_(a+x) ← sw_(a+x) + lin_t,x                                x < 5
   sw_(a+other(x)) ← sw_(a+other(x)) + edge_t,x B̂_known(x)      x < 5
   sw_(a+2i) ← sw_(a+2i) + ξ_t^(i+1),   target ← target + ξ_t^(i+1) B̂_2i        i < 3
   ```

   With one table this is one cover after the last round, `sw_σ = lin_σ (σ < 5)`, `W̃_port(r) (σ = 5)`.

7. It runs `s` quadratic rounds on the slot variables. It reads `C1(r_(<n_C1))`, `C2(r_(<n_C2))`, `F(r_(<n_F))` and
   checks

   ```
   target = Σ_Γ W̃_Γ(r) · Γ(r_(<n_Γ)) · Π_(n_Γ ≤ i < d+s) (1 + r_i)
   W̃_C1(r) = Σ_σ eq(r_(d..d+s), σ) sw_σ + Ω̃_C1(r),   W̃_C2(r) = Ω̃_C2(r),
   W̃_F(r) = Ω̃_F(r) + ρ^4 eq(p_bc, r_(<L)) eq(bits(o_bc / 2^L), r_(L..d+s))
   ```

   Each `Ω̃_Γ` and the bytecode term are the multilinear extensions of the weights extended by zero to `d + s`
   variables. A read of a column of `v` variables at offset `o` has the factor `Π_(v ≤ i < d+s) eq(bit_i(o), r_i)`.
   The verifier computes `eq(pt, r)` once for each point and this factor once for each column.
8. It checks that the stream ends there and leaves one point claim on each of `C1`, `C2`, `F`, in this order. A claim
   is the root, the point `r_(<n_Γ)` and the value. Each claim is a PCS claim of [`pcs.md`](pcs.md) §1, so π2's
   statement, the frame and the leanPCS interface take the three claims as they take any claim.

The final check of step 7 is the only check. Each other step only updates the target. So the verdict means something
only with the three openings. The recorder shares equal subexpressions in the packed terminal and in the
reads of step 3.
The products of the other denominators give the coefficients of `I_glob` without division.

## 10. The prover

`crates/leanvm/rec_1/src/prover.rs` runs these phases.

1. Once for each setup, `Setup::new` compiles the circuit to the tables of §3, builds `σ`, the masks and `lev`, and
   commits `F`.
2. `verifier_circuit::build` replays U and gives a word for each cell. `Tables::new` writes `Raw` and transposes 64
   packs at a time into `B(0) … B(4)`, fills the pack table and the record table, and matches each second-half record
   to a first-half record of its value for `ord`.
3. It writes `Lane`, the gate limbs, the pack limbs, the record columns and `ord` in basis `B` by the additive NTT. It
   commits `C1`.
4. It forms the seed, absorbs the first call and draws `α, ζ, γ, u, v`.
5. For each copy block it computes `b_X = V_X / (α + σ_X)` on the block by batch inversion, and `q_X` on
   `β_r + V_r`. It does the same for the shuffle. It builds `Q_W` (§5.1) and commits `C2`.
6. It computes each read's tile sums and value, the pairs, the bit sums of `B` and the Frobenius form, and runs the six
   shared rounds with the folds. The first row round's χ message comes from the bit sums and the nested packs' rows, the
   next
   `min(4, log2(Q_t) − 3)` read the committed words, the later ones fold a table. The nested packs of a table are rows
   of their own, folded with the
   table's rows. When only the four group variables of the table are left, they take the place of its last row
   group, which Keccak-f leaves empty. The reads' part uses 128-word tiles, first on each read's tile for
   the first seven rounds, then on each stack's tiles folded once. The cover of each table follows its last row round.
   Then the slot rounds and the values.
7. It makes one leanPCS opening for each claim.

The low-memory profile keeps no codeword of `C1` or `F`, and no profile keeps a codeword of `C2`. The files profile is
the low-memory profile with the words of `C1`, `C2` and `F` in file mappings in the system's temporary directory. The
proof is the same in each profile.

## 11. Soundness

Each challenge's error is a Schwartz–Zippel bound over the one table that each commitment binds at leanPCS's level 0
(the setup honest, [`pcs.md`](pcs.md) §3). A wide query is charged the sum of its challenges' errors.
`|E| = 2^192`. The numerators are those of the Lean definition `Pi1.Statement.pi1Error`.

| query | identity it tests | error numerator | capacity 32 |
|---|---|---|---:|
| after `C1`, `ζ` | each residue as a polynomial in `ζ` | 3 | 3 |
| `α` | `Σ_k res_k/(α + ω_k)`, cleared, and the poles, the tags and the values of `ord` | `2N − 1` | 4,982,839 |
| `γ` | `Σ_k γ^k (w_G/w_(r_k)) M_k ≡ 0 mod w_G` | 58 | 58 |
| `u, v` | the transition test, distinct monomials | `P − 1 + 39,999` | 41,022 |
| | the call | | 5,023,922 |
| after `C2`, `t, η` | `Σ_i η^i I_i(t) = 0` as a polynomial in `(t, η)` | `2^(max(G, m+1) + 2) + n_I − 1` | 1,048,639 |
| shared round, 6 | the bus round, and the fold `δ + ψ^n(Δ) + λ_n Δ` | 3 each | 18 |
| `ρ` | `δ + ρ(…) + ρ^2(…) + ρ^3(…) + ρ^4 (v_bc + Σ eq(p_bc, i) bc_i)` | 4 | 4 |
| cubic round, `d` | the round polynomial | 3 each | 66 |
| `ξ_t`, each table | `δ' + Σ_i ξ_t^(i+1) (B̂_2i + C1(o_t + 2i 2^(d_t) + r))` | 3 each | 6 |
| slot round, `s` | the round polynomial | 2 each | 6 |
| | all rounds, `pi1Error` | | 6,072,661 |

`n_pos = S_c + L + 5` is the number of positions of the copy blocks and the ports, `N = n_pos + 2^(m+1)`, and
`n_I = 64` is the number of identities at `t`. `pi1Error` counts the poles over all `2^(m+1)` rows of the record
table and bounds the degree of the identities at `t` by `4 · 2^max(G, m+1)`. Both counts are larger than the exact
counts, so the bound stays valid.

The steps of the argument follow, each under its stated assumption.

1. If a relation of §5.1 fails on a row, its lift is not zero modulo `w_G`. The `γ` sum is then not zero, except for
   58 values of `γ`. `Q_W` arrives after `γ`.
2. Each residue `res_k` is fixed by `C1`, `F` and the public values, before `α` and `ζ`. If one is not zero as a
   polynomial in `ζ`, it is not zero at `ζ` except for 3 values. Then the sum of §6 is a nonzero rational function of
   `α` whose poles are the tags and the values of `ord`, and `α` is a root or a pole for at most `2N − 1` values.
3. If the copy identities of §6.1 hold on each block and `α` is not a pole, the pushes and pulls of each block are the
   reads of §6.1, by the two sums of §2. So `I_glob = 0` states that every residue is zero. The regroup of the terms
   runs over the tags and `ord(T)`. Each cycle then carries one value (`Pi1.Statement.CopySound`, the ports as
   positions), the shuffle is a permutation (§6.3, `Pi1.Statement.ShuffleSound`), and every masked operand and
   every value of a basis-`B` column of `C1` is in `K`. So the cells have a witness of the circuit.
4. The packed χ steps are those of §5.2. The embedding induction, the six folds and the transition test give
   `out = Keccak-f(in)` on each row, if every word of `B` and `Raw` is in `K`. The stack is a table of words of `K`.
5. After `C2` each identity `I_i` is a fixed polynomial in `t`. Distinct powers of `η` keep a nonzero `I_i` from
   cancelling. `t` and `η` come from one wide draw.
6. If the χ claim, the bus claim or the bytecode term is false, a coefficient of the polynomial in `ρ` is not zero.
7. The cubic and slot rounds are standard sumcheck rounds. Each cover keeps the discrepancy if its `B̂` are true. The
   cover of a table comes after its row rounds, when both factors of each product are reads at boolean points of the
   variables left. The
   last values are the three openings on the bound roots.
8. A witness of the circuit gives the bytes of an accepted U ([`verifier_circuit.md`](verifier_circuit.md) §5.4). This
   step has no error.

The Lean chain sum weighs the error of each round by the choices before it, at most two at each of the two
commitments. So each call of the permutation is charged at most `4 · pi1Error`, which is about `2^24.53` at
capacity 32. `SizesFit` requires `pi1Error ≤ 2^31`, so the rounds cost at most
`2^33/2^192 = 2^-159` a call. With `T = Q + 2^41` for `Q` calls of the adversary and a margin for the calls of the
verifier and of the setup, π1's bound `Security.Pi1.ksBound` has three terms.

```
ε_π1(T) = T/2^163 + T/2^157 + T^2/2^313          155.99 bits
```

The two linear terms together cover the rounds of π1, the extraction by leanPCS of the three claims and of the setup
commitment `F`, and the honest opening of `F`. The rounds and the four extractions charge at most
`2^-159 + 4 · 2^-160 = 6 · 2^-160` a call. The quadratic term covers collisions of the chain's 40-byte state, of the
40-byte tree hashes of leanPCS and of the permutation.
`Pi1.Proof.Knowledge.knowledgeSoundness` proves this bound for π1's verifier, and
`Pi1.Proof.Knowledge.recordedKnowledgeSoundness` proves the same bound for the graph that π2 records.

This is the bound of π1 for the relation `R`, that the stock verifier accepts U. The knowledge soundness of the stock
verifier for the fixed program, `(q + 2^14)/2^128 + (q + 2^14)^2/2^255`
(`Security.Pi1.StockKnowledgeSoundness`), is a separate term. A stronger stock bound improves that term. In the stock
system's own model, with a random
permutation in place of Keccak-f and an adversary of at most `q` calls of the permutation, the probability that U is
accepted and the stock extractor gives no valid execution is at most that bound. With the real Keccak-f, that an
accepted U gives the execution of the guest is not a theorem.
[`formal/LIMITATIONS.md`](../formal/LIMITATIONS.md) states it as the key assumption "Recursion composes".

## 12. Zero knowledge

π1 has no zero-knowledge layout, and `C1` holds U's transcript in clear.

## 13. Completeness

An honest prover with a U in `R(I)` fails only in these cases.

| case | probability |
|---|---|
| `α` is a pole, `α ∈ {ω_k}`, `α + σ(P) = 0` or `α + ord(x) = 0`, so a `b_X` or the pull sum does not exist | at most `(n_pos + 2^m)/|E|` a call, `2^-170.8` at capacity 32 |
| a collision of the chain unbinds a challenge from the honest run | `(Q + 2^34)^2 / 2^316` |
| a leanPCS opening fails | `3 · LeanPcs.completenessBound(Q + 2^33)` |
| the class of U is outside the setup's range `S` | 1 for that input |

The tables, the matching of the shuffles, the packed χ claims and the sumchecks are exact for the honest witness.
`Pi1.Proof.completeness` proves the Lean's completeness bound of π1 (`Security.Pi1.Completeness`),
`(Q + 2^34)/2^160 + (Q + 2^34)^2/2^316 + 3 · LeanPcs.completenessBound(Q + 2^33)`, for a U whose class is in `S`. Its
hypotheses are `IsPi1`, `IsHonest`, `Replays`, `SizesFit` and `GameSizes`. `Pi1.Proof.badBound` proves
the bound of the poles from `IsPi1`, `SizesFit` and `GameSizes`, with at most `2^30` poles.
