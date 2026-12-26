<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# π1: a univariate PIOP for the Keccak VM (π1-rec4)

π1 proves an execution of leanVM's Keccak VM (a leaf aggregate of leanXMSS signatures). It is not on chain: π2 proves
its verifier ([`recursion.md`](recursion.md)), so its transcript is shaped for π2 (the Fiat–Shamir shape π1-rec4,
§4). Code: `crates/leanvm/univariate` (`verifier::reduce`, generic over the scalar; the prover in `prover/`),
`crates/leanvm/statement` (`leanvm_statement`: tables, flushes, constraints, Flock's verifier, the transcript, the EVM
recorder), `crates/leanvm/flock` (Flock's prover), `crates/leanvm/gf2_linear`. `leanvm_rec::PI1 = KECCAK_REC4`.

## 1. Statement and workloads

leanVM `42422001`'s five instruction tables and leanVM `9d50c92a3`'s `SHA3` table (opcode 5) as the sixth
(`leanvm_statement::layout::tables`). The VM, run on the stacked bytecode from `pc = 1, fp = 1`, halts at
`pc = g^(2^lb − 1)`, `fp = 1`; the 32-byte public input is in memory cells 0 and 1.

- **Fields.** `K = GF(2)[x]/(x^64 + x^4 + x^3 + x + 1)`, `E = K[y]/(y³ + y + 1)`, `g = x`.
- **Tables.** XOR (15 columns), MUL (15), SET (8), DEREF (15), JUMP (14), `SHA3` (86: 9 operands, 25 + 25 lanes, 27
  counts; 28 flush pairs; one Keccak-f step over a thirteen-cell sponge state a row). Memory (3 limbs and a final
  count, `2^lm` cells), bytecode (a final count, `2^lb` instructions), and `q_flock` (Flock's packed witness, `2^11`
  `K`-words a `SHA3` row).
- **Bus** (leanVM's): tuples of up to 16 coordinates, fingerprint `β + Σ_s eq(α, s) τ_s`, `α ∈ E^4`; three channels
  (state; bytecode with counters; memory with counters), counters powers of `g`. Push and pull multisets equal, every
  counter nonzero. Padding rows push what they pull.
- **Constraints.** JUMP's two, of degree 2; the other tables by the bus; the permutation by Flock. leanVM's step is
  `Keccak-f(in ⊕ END_BIT·e₁₆)` (`END_BIT = 0x80 << 56`): the block proves Keccak-f of its input port, whose lane 16
  holds `in₁₆ ⊕ END_BIT` (`layout::keccak_slot_offset`).

Workloads (`leanvm_statement::shapes::WORKLOADS`; runs of `cargo leanvm aggregate --xmss N --log-inv-rate 1`; a
signature takes about 138 Keccak-f):

| signatures | XOR | MUL | SET | DEREF | JUMP | SHA3 | memory | heights |
|---:|---:|---:|---:|---:|---:|---:|---:|---|
| 32 | 6,956 | 9,877 | 6,578 | 9,652 | 3,995 | 4,440 | `2^18` | 13 14 13 14 12 13 |
| **128** | 24,260 | 36,229 | 24,626 | 35,812 | 15,509 | 17,712 | `2^20` | 15 16 15 16 14 15 |
| 400 | 73,288 | 110,893 | 75,762 | 109,932 | 48,157 | 55,316 | `2^22` | 17 17 17 17 16 16 |

The bytecode is `2^18` instructions. **The reference is 128 signatures** (`shapes::reference()`,
`leanvm_rec::REFERENCE`, `contract::SetupRoots::REFERENCE`, the proof `tests/vectors/keccak128_rec4.txt`); the
benchmark is at 8 (`keccak8_rec4.txt`, memory `2^16`); `keccak_rec4.txt` is 400. The committed vectors are real
proofs, written by `tests/prove_real.rs` (`WRITE_VECTORS`, `VECTOR_FILE`), never by hand; `tests/evm_vectors.rs`
replays them through the Rust verifier.

## 2. Domain and encodings

- **Cantor basis** of `K`: `β_0 = 1`, `s(β_{k+1}) = β_k`, `s(x) = x² + x`; `ω_i = Σ i_k β_k`, `V_r = {ω_i : i < 2^r}`;
  the digits `w_0 = x`, `w_{k+1} = s(w_k)`: `w_r` is `V_r`'s subspace polynomial, `w_l(ω_i) = ω_{i >> l}`.
- **Basis `B`**: a column of `2^r` rows is the polynomial of degree `< 2^r` with row `i` at `ω_i`, committed in
  `B_k = Π_l (w_l if k_l else 1 + w_l)`, so **`f(t) = ĉ(w_0(t), …, w_{r−1}(t))`**: a multilinear claim at the digits,
  no inversion.
- **Restriction to an aligned coset** `o + V_r`: the low factors of `B_k` at `z`, the high ones at `o`; `R(o + t)` is
  one claim at the mixed point `(w_{<r}(t) + w_{<r}(o), w_{≥r}(o))`. One heap serves every block this way.
- **Values**: `q_flock`'s words are committed as values; with `y_l` the linearised coordinate functionals
  (`y_l(ω_i) = i_l`), `ℓ(t) = ṽ(y(t))` is one claim at `y(t)`.
- **Active rows** at fixed cosets: a row count's bit `b < r` owns the rows `[2^r − 2^(b+1), 2^r − 2^b)`, bit `r` all of
  `V_r`; `Z_act(t)` is a product of one factor a bit (`domain::active_vanishing_from_bits`); `Z_pad` is never computed.
  The six row counts are stream bytes (32-bit big-endian, before `C1`), each checked `≤ 2^r`.

## 3. Commitments

| commitment | when | content | stack at 128 signatures |
|---|---|---|---:|
| setup `F` | once | the bytecode's 16 tuple slots on `V_18`; the memory's addresses `g^i` on `V_20` | `2^23` |
| `C1` | first | `q_flock` (values, `2^26`); every table column (basis `B`), `SHA3`'s 50 lanes among them; a counter-inverse column `z_T` a table; memory; bytecode final counts | `2^27` |
| `C2` | after `α, β, γ` and Flock | the heap `T` (`2^22` `E`), `Q_tree`, a leaf quotient `Q_b` a heap block, the constraint quotient `Q_W`, each `E`-valued as three `K`-limb columns | `2^26` |

`F` is a constant of π2's circuit; `C1`'s and `C2`'s commitments (root, out-of-domain answer) are in π1's stream.
`src/stacks.rs` gives each column an aligned block, largest first; nothing relies on a stack's unused words
(`unused_words_are_not_relied_on` fills them with garbage). Two additions to `C1`: the 50 lane columns equal
`q_flock`'s port words on every row (`Q_W`), so the bus reads the columns; and `z_T Π_j c_j = 1` on every row proves
every counter nonzero.

## 4. Transcript and the π1-rec4 shape

The transcript is a SHAKE256 chain with a 40-byte state (`leanvm_statement::transcript::KeccakChannel`; the hash
`transcript::chain_rate`, SHAKE256 read as its 136-byte rate after the last permutation): a challenge is one SHAKE256 of
the state and the bytes read since the last one; the next state is its first 40 bytes (SHAKE256-320), the challenge
their low 192 bits (bytes `16 .. 40`). A scalar is 24 bytes; a root is its 40 bytes (`Channel::next_root`: bytes
`0..16` a 128-bit element, then a scalar), followed by its out-of-domain answer. The public input is four big-endian
64-bit words, the `K`-limbs of memory cells 0 and 1 (leanVM's digest words byte-reversed). The seed is
`SHAKE256-320("leanVM-univar-v3" ‖ IV ‖ public input)`, the IV
`SHAKE256-320("leanVM-univar-iv" ‖ program IV ‖ F's root ‖ F's answer ‖ shape bytes ‖ variant bytes)`
(`contract::contract_iv`; the variant bytes `"keccak-vm"`, the skip and the shape's code 4): a proof of one shape or
variant is not a proof of another. A 40-byte state makes the chain's collisions a `2^-320` event a pair of calls
(SHAKE256's capacity is 512 bits); they cost the bound about one bit (`(Q + 2^41)²/2^313`: 156.96 bits without them,
155.98 with them, §8). The chain is SHAKE256 as leanPCS's trees and `h40`, Keccak-f\[1600\] all the same. No tag or
padding byte keeps a chain step apart from a Merkle node or a claim's hash: the separation rests on the lengths (no
step absorbs exactly 40 bytes of data, so no step's input is a Merkle parent's 80 bytes: `transcript::STEP_LENGTHS`,
[`frame.md`](frame.md) §4), on the random-permutation model, in which every SHAKE256 answer is charged against every
other (the Lean's one permutation), and on the seed's name and IV.

**π1-rec4** (`KECCAK_REC4`) shapes the challenges for π2, whose cost is Keccak-f (122,880 positions each in D8t):

- **Derived runs.** `α = (c, c², c⁴, c⁸)` of one challenge, and Flock's zerocheck coordinates after its seven fixed
  ones as successive squares of one challenge. Each fingerprint is multilinear in `α`, so at the power point it is a
  polynomial `f_τ(c)` of degree ≤ 15, distinct tuples giving distinct `f_τ` (the 16 eq polynomials at the power point
  are a basis of degree `< 16`); `Π(β + f_τ(c))` over `E[c]` are equal only if the multisets are (the factors are
  irreducible in `β`): Schwartz–Zippel over `(β, c)` at degree 16 a factor. The zerocheck's sum is multilinear in each
  coordinate, so `r_i = c^(2^i)` (a Kronecker substitution) keeps it nonzero, at degree `2^n − 1` in `c`. Not derived:
  `β` (products of the monic `c^16 + f_τ(c)` can coincide), the ring map (the tower argument needs an independent
  `f_j` a level).
- **Wide draws** (`Channel::sample_wide`): one SHAKE256 of the state and the bytes since the last challenge, read
  past its state: the sponge's whole rate after its last permutation (136 bytes; its first 40 are the chain's next
  state); challenge `k` is bytes `16 + 24k .. 40 + 24k`, up to five a draw (`WIDE_MAX`): challenge 0 the state's low
  192 bits, as a plain draw's, the others past the state. In the random permutation model they are uniform and
  independent of each other, and challenges 1 to 4 of the next state.
- **The paired batch** (§7): two variables a round, one challenge a pair.

| call | absorbs | Keccak-f | draws |
|---|---:|---:|---|
| the seed | name, IV, public input | 1 | — |
| after `C1` | row counts, `C1`'s root and answer (88 B) | 1 | `α`'s `c`, `β`, `γ`, the zerocheck's `c` (wide) |
| Flock | the skip's coset values (192 B), 41 rounds × 48 B | 2 + 41 | one each |
| after `C2` | the slices (1,536 B), `C2`'s root and answer | 13 | `t`, the ring map's `f_0 … f_3` (wide) |
| after the values at `t` | 2,832 B | 22 | `ρ`, the batch's `λ`, `f_4`, `f_5` (wide) |
| the batch | 13 pairs × 192 B, 48 B | 26 + 1 | one each |
| | | **107** (109 at 400 signatures) | 60 calls; stream 9,296 B |

π1-rec4 has no contract of its own (it runs in π2's circuit).

## 5. The bus as a product heap

**Why not logUp**: in characteristic 2, `Σ 1/(β + f)` sees each tuple's multiplicity modulo 2 (two reads of one cell
with one fake value cancel). The bus is a **grand product** with exact multisets.

**Heap** `T` on `V_H` (`H = 22` at 128 signatures): position `i` holds node `i`, children `2i`, `2i + 1`, root at 1;
`s(ω_i) = ω_{i>>1}` makes the tree one identity, `w_1(t)(T(s(t)) + T(t) T(t + 1)) + w_H(t) Q_tree(t) = 0`. Leaves in
aligned blocks (`src/heap.rs`, largest first): memory and bytecode (`D_init / D_fin` a cell or instruction), each table
(`Π_j D'_j / Π_j D_j` over a row's flushes), unused blocks (1). Leaf identities, each with its own quotient `Q_b`:
a table's `(R_b P_b + P'_b) Z_pad + (R_b + 1) Z_act = Q_b w_r`, checked times `Z_act` (on an active row the leaf is the
ratio, on a padding row 1, whatever it holds: padding rows need no constraint); memory and bytecode
`R_b D_fin + D_init ≡ 0 mod w_r`; unused `R_u(o_u + t) = 1`. **Root**: `T(1)·fp(init state) = fp(final state)`, a
product. Every heap identity only multiplies, so a vanishing fingerprint needs no exclusion: the leaves and the root
multiply out to `Π_push fp · fp(init) = Π_pull fp · fp(fin)`, and a row whose pull and push fingerprints both vanish
makes both sides zero, a root of their difference, inside the bus's `16N/|E|`. One quotient per identity:
with two proof commitments, no challenge after `C2` could batch the identities involving `C2`, and one before it lets
the prover trade errors between them. Degrees: `SHA3`'s leaf `≈ 54.5 n` (26 memory accesses with a degree-2 address),
XOR, MUL, DEREF, JUMP `≈ 8.5 n`, SET `≈ 4.5 n`.

**`Q_W`** (`C1` only, batched by `γ`): JUMP's constraints, `z_T Π_j c_j + 1` on every row, the public input
(`mem_k − I_k` on the first rows), the lane copies `copy_j − ℓ_j(q_flock)` (and `− END_BIT` for `in_16`), each lifted
to `V_{r_W}` by `Π (w_j + 1)`: `Σ γ^i M_i W_i = Q_W w_{r_W}`. The `SHA3` leaves read the lane columns, so the bus's
soundness for `SHA3` needs these copies.

## 6. Flock on the Keccak-f block

Flock proves `A z ∘ B z = z` (`C = I`) for each `SHA3` row's block in `q_flock`
(`flock_min::verify_walked::<_, keccak_flock::Keccak>`, then the ring switch; prover `prover::flock::prove` on
`crates/leanvm/flock`), at `log_n = 17 + h_SHA3` variables (32 at 128 signatures).

- **The block** (`flock::keccak`): one Keccak-f[1600] per `2^17` bits, every round's state materialised (otherwise
  `A_j`'s forms are dense and the terminal is a walk of the whole circuit, about 1.3M additions a permutation). Round
  `j`: product rows `t_j[X,Y,Z] = (1 + b[X+1])·b[X+2]` and lin-id rows `A_j = (b[X] + t_j + RC_j)·1`,
  `b = πρθ(A_{j−1})` linear. Rounds' runs aligned (`t_j` at word `64(j+2) + l`, `A_j` at `64(j+2) + 32 + l`) so the
  slot index factors into bit fields. 104,000 useful bits.
- **The ports**: words `4q .. 4q+3` = `(A_23[q], 1, A_{−1}[q], A_23[q])` for `q < 25`; the VM reads input lane `l` at
  word `4l + 2`, output lane `l` at `4l` (`layout::keccak_slot`); `Q_W`'s copies bind the 50 lane columns there.
- **Zerocheck** of `Az ∘ Bz + Cz = 0` with a univariate skip of `k = 3` over the packing bits (`2^3` coset values,
  then `log_n − 3` rounds of 2 scalars, then `v_a`, `v_b`; `v_c` derived). **Lincheck** of
  `v_a + α v_b + α² v_c + α³` (the constant's pin): 11 rounds of 2 scalars, then the **64 slices**
  `s_i = ẑ(i, p)`.
- **The terminal must be checked** (dropping it loses all security): `keccak_flock::structured_terminal` computes it
  from the block's structure (packing weights split low/high, 40 correlations at ρ's rotations, eq factors over
  `(lane, kind, round)`, one round factor for rounds 1–22, corrections): 3,019 `E` operations at skip 3, exactly the
  walk's value (`keccak_terminal.rs` checks the two equal). No matrix is committed or opened.
- **The ring switch** binds the slices to `q_flock`: six map challenges `f_0 … f_5`, the target `Σ_i x^i Φ(s_i)` with
  the map's stages in tower order (shift 1 first: `ring_tower`; error `6/|E|`, against `2^31/|E|` in leanVM's order),
  and one claim `⟨Φ(eq(p, ·)), q_flock⟩ = target` on `C1`, its weight one term evaluated by its map
  (`ring_tower::weight_at`). The slices must be sent: their combination is not an `E`-linear claim (ring switching's
  64 values cannot be compressed into point claims).
- Flock reads `2 log_n + 90` scalars (154 at 128 signatures). Its challenges are drawn after `C1`, before `C2`
  (π1-rec4's ring map after `C2`).

## 7. The final check

**Values at `t`** (118 scalars, the same at every workload): the pull fingerprints whose tuple has an unsent column,
the counters (45), one factor of each product, memory's and bytecode's final values and `addr(t)`, `T(t)`, `Q_W(t)`.
Everything else is linear in what is sent. **Relations**: on `C1` every sent column value and fingerprint, `Q_W`'s
identity, the ring switch; on `C2` the tree, the root, each leaf identity, the unused blocks, `T(t)`, `Q_W(t)`; on `F`
`addr(t)` and the bytecode's fingerprint at one point. Each commitment's relations are combined by powers of `ρ`.

**The batching sumcheck** (`transcript::sumcheck_pairs`, `prover::batch::prove_pairs`):
`Σ_k λ^k Σ_u W_k(u) C_k(u)` over the longest stack (27 variables at 128 signatures), two variables a round on
`V_2 = {0, 1, β_1, 1 + β_1} = GF(4)`: a pair's polynomial has degree 8, the stream holds `c_0, c_1, c_2, c_4 … c_8`
(`c_3 = claim + c_6`), one challenge `z_j` (a whole element, as every other round's) gives
`(r_{2j}, r_{2j+1}) = (z_j + β_1(z_j² + z_j), z_j² + z_j)`, injective in `z_j`. 27 variables are 13 pairs and one plain
round. A pair costs no more Keccak-f than two plain rounds (232 bytes, two blocks of one hash). The verifier evaluates
every `W_k(r)` (`verifier::weight_at`, the ring weight by its map). **Claims**: one point claim per commitment at `r`'s
prefix (`C1`, `C2`, `F`), the EIP draft's PCS claims ([`pcs.md`](pcs.md)). The verifier is linearised: besides the
claims it checks only the row counts' range, Flock's terminal and the batch's terminal, each affine in the last scalar
before it, so its verdict means something only with the openings.

## 8. Soundness

Each challenge's error is a Schwartz–Zippel bound, charged over the one element of each commitment's level-0 list that
its out-of-domain answer singles out ([`recursion.md`](recursion.md) §7; the setup honest), plus a query's
out-of-domain events; a wide query is charged the sum of its challenges' errors. The table is over that one element;
`params/` (its second column) and the Lean charge two words a commitment (the survivor in each of the word's two
readings, [`formal/README.md`](../formal/README.md)), a bit or two more. At 128 signatures
(`params/leanvm_univariate_params.py`, `rounds(.., "rec4")`):

| query | error |
|---|---|
| `α`'s call | bus `16N/|E|` (`N = 2^21.62` tuples a side) + `γ`'s `60/|E|` + the zerocheck point's `(2^22 − 1)/|E|` |
| Flock's rounds | the skip `(2^(k+1) − 1)/|E|`, degree-3 and degree-2 rounds: `≤ 15/|E|` each |
| `t`'s call | the identities' `Σ deg ≈ 2^24.07` at their committed capacities (`params/`'s sum, 17,653,749; the Lean's `degTotal` bounds it by 23,445,507), + the ring map's `6/|E|` |
| `ρ`'s call | `(115 + 13 + 1)/|E|` (`C1`'s, `C2`'s and `F`'s relations) + `λ`'s 2 + the map's 6 |
| the batch's pairs | `8/|E|` each (degree 8); the plain round `2/|E|` |

The ring map drawn late and in two parts is sound: the relation is a function of values fixed before the map, and stage
by stage at most one value of `f_j` is bad given the earlier ones. The weakest query is `α`'s call (`2^-166.3` at 128
signatures over one element, `2^-165.3` over two words). With leanPCS's openings (`2^-160` a query, charged once), a
query's error is `2^-159.96` at 128 signatures, `2^-159.99` at 8, `2^-159.90` at 400
(`params/leanvm_univariate_params.py`: the rounds alone over two words a commitment, not a security level; charged over
the lists `listHi` instead, `L_C1 L_C2` after `C2`, 150.54 at 128). The Lean (`Security.Pi1.ksBound`,
[`formal/README.md`](../formal/README.md)) charges the rounds summed, not the weakest, over two words a commitment:
`2^-163` a call at 8 and 128 signatures, with the out-of-domain events below `2^-170` (together `ksBound`'s `2^-162`),
`2^-157` for the extraction of the claims and the setup, and the transcript's collisions `(Q + 2^41)²/2^313` (the
40-byte state: `2^768` of a hash's `2^1088` rate values leave a given state): **155.98 bits**, the worst case over every
adversary and every number of calls `T` as `−log₂ sup min(1, ε)/T` (155.63 accepted by its recorded graph), in the
random-permutation model, for a program whose last instruction is not a `JUMP` (the deployed one's, whose setup words
commit to the deployed setup roots, is checked by `pi1-setup-check`, a hypothesis of the recursion's part of the
theorem).

## 9. The prover

`src/prover/prove.rs`, phase by phase: `C1` and the setup (columns by the additive NTT of `quotient::ntt` to basis
`B`; `z_T`; `q_flock` from Flock's witness; `Config::low_memory` keeps no codeword); the seed and the counts; the
challenges; Flock (`flock::zerocheck::skip`'s kernels at skip 3, GFNI where available; blocks of one input, the
padding rows' Keccak-f of `END_BIT·e₁₆`, proved once with their eq weights summed: `flock::keccak::block_dedup`); the
heap (one dispatch for every block's leaves, Montgomery inversion); the quotients on extension-coset prefixes sized to
the verifier's degree (`quotients::prefix_quotients`, every table's leaf and `Q_W`'s parts in shared dispatches); `C2`;
`t` and the values; `ρ` and the combined claims (the verifier's own `reduce_combined` on the stream so far); the paired
batch; one leanPCS opening a claim.

**Traces**: `sh src/prover/dump_keccak/apply.sh <tree>` patches a leanVM `9d50c92a3` tree; then
`LEANVM_TRACE_DUMP=<dir> cargo leanvm aggregate --xmss N --log-inv-rate 1` runs the program again without its fill
blocks and writes `meta.txt`, `columns.bin`, `bytecode.bin`. `Trace::load` pads each table with its padding row
(`SHA3`'s output lanes `Keccak-f(END_BIT·e₁₆)`), `Trace::place` puts active rows at their cosets.

**Capacity**: `q_flock` is `2^11` words a permutation, so `C1` is `2^28` at 400 signatures; leanPCS commits up to
`2^32` words. The recursion's limit is π2's circuit ([`recursion.md`](recursion.md) §8).
