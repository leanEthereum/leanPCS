<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The leanVM verifier as a fixed circuit

This circuit computes the checked entry point `verify_execution` of the vendored leanVM verifier
(`crates/upstream/verifier`, leanVM `6a633f64`) for one program and one height class (§4). It accepts exactly the
proofs of the class that the verifier accepts. M proves it ([`middle.md`](middle.md)). Code is in `crates/leanvm/verifier_circuit`
(`build(bytecode, shape, public_input, proof)` gives the circuit and its witness, `circuit(bytecode, shape)` the circuit
alone and the recorded cell of each witness word, `witness(bytecode, shape, public_input, proof, cells)` the witness
alone from those cells).

## 1. The builder

| symbol | meaning |
|---|---|
| `Word` | a cell, a word of `K` |
| `Val` | an element of `E`, its three limb cells and a constant offset |
| `record` | the function that runs the verifier code once and gives the circuit and the witness |

The verifier code runs on `Val` in place of `E`. Each operation emits its part of the circuit.

- A product or a sum emits the gate `d = a b + c`. A product that one addition alone reads is fused into that gate.
  An added constant is an offset and costs no gate until a product reads it.
- `assert_eq` joins the cells of two values. A copy constraint is a shared cell.
- `keccak_f` emits one Keccak-f call. A call whose 25 input cells are constants is evaluated at build time and emits
  no call.
- A value of the proof is a free cell. A value that the circuit derives (a query bit, a sorted order, an inverse) is
  a hint, a free cell that constraints then check.
- The code never branches on a witness value. So two proofs of one class give one circuit.

## 2. The transcript ports

Upstream's transcript is a duplex sponge on Keccak-f[1600] in overwrite mode (`transcript.rs`). The rate is lanes
`0 … 15` and the capacity lanes `16 … 24`.

| step | the circuit |
|---|---|
| start | one call on lanes `0 … 3` the program's IV (`IV_P`, constants), lanes `4 … 7` the four little-endian words of `I`, other lanes zero |
| absorb a scalar | scalar `i < 4` of a batch takes lanes `4i … 4i+3`, its three limbs and the tag 1. The unused rate lanes are zero, the capacity lanes are the previous output |
| absorb a digest | its two halves, `(w_0, w_1, 0)` and `(w_2, w_3, 0)`, as two scalars |
| challenge | one call on the waiting scalars. The challenge is `(o_0 + o_3, o_1 + o_3, o_2)` of the output lanes |
| grind | the nonce with the tag 4 and one call. Bits `0 … 16` of output lane 3 are zero (`bits(lane, 17)`), and the output gives the next challenge |
| query indices | `⌊192/depth⌋` windows of `depth` bits from each challenge, low bits first, a window may cross two limbs. Each bit is checked boolean |

The little-endian words of `I` are the byte reversals of the public words `P_k` of [`middle.md`](middle.md) §1. The
circuit makes them from the 64 bits of each `P_k`.

## 3. Each upstream check

| upstream check | the circuit |
|---|---|
| `AnnouncedHighLimb`, `PcsInverseRate`, `AnnouncedTableSizes`, `CommittedSize`, `StackedClaims`, `BytecodeShape`, `MultilinearSize`, `NotPowerOfTwo`, `WhirShape`, `QueryCountLadder`, `WhirNoTerminalLevel` | The class is fixed (§4). The announced memory size and rate are pinned to the class, and each announced row count is checked to give its table's height. The layout, the stack, the WHIR ladder and the point sizes are computed at build time |
| `GkrLayer`, `BytecodeShare`, `TableSumcheckTerminal`, `KeccakProduct`, `KeccakLayer`, `KeccakOpening` | each equality as gates and one `assert_eq` |
| `BusCountZero` | `assert_nonzero`, a hint of the inverse and one product |
| public memory | the three public memory lines from the words of `I` |
| `GrindingNonce` | §2, at each level |
| `MerkleRootMismatch` | the root of §5 joined with the observed root of the level |
| `WhirFinalQuery`, `WhirTerminal` | the fold of each opened row against the residual at the query point, and the terminal with the basis and the glued claims |
| `BytecodeValue` | the bytecode point and value are public values. M checks them on its fixed table ([`middle.md`](middle.md) §7) |
| `ProofExhausted`, `ProofNotConsumed` | the witness reader reads U through the stock reader and calls `finish`. The extractor writes the canonical bytes (§5.4) |

The walk before the opening is `lib.rs::walk`. It ends in the state of upstream `verify_stacked_opening` at its call
of `verify_whir`. The WHIR opening is `whir.rs::verify_whir` and the Merkle trees are `merkle.rs::open`.

The circuit and the stock verifier differ in one case. A WHIR level opens its tree at the query depth
`log_n − (k + fold) + rate`. Here `k` is the number of variables that the earlier levels fold, `fold` the number that
the level folds and `rate` the level's log inverse rate. At depth 0 the circuit's query step fails (`Whir.queries` in
the Lean model), while the stock verifier samples no query and accepts the level (`sampleQueries` in the Lean model).
The Rust code of both divides by the depth. No admitted class has a level of depth 0. The depth is at least the level's
rate. The rates start at `log_inv_rate ≥ 1` and do not fall, because a fold raises the rate by its size minus the
domain's reduction, and upstream's `Ladder::new` requires that each reduction is at most its fold.
`VerifierCircuit.Proof.ladder_fits` (`formal/Proofs/verifier_circuit/VerifierCircuit/Proof/WhirLadder.lean`) checks
`0 < log_n − (k + fold) + rate` for each level of each admitted ladder, `16 ≤ log_n ≤ 30` and `1 ≤ log_inv_rate ≤ 4`,
by `decide +kernel`.

## 4. The height class

| symbol | meaning |
|---|---|
| `s` | `(log_memory, h_0 … h_5, log_inv_rate)`, the memory's log size, the log height of each table and the rate |
| `n_t`, `f_t` | the row count of table `t` that U announces, and the floor of the table (`TABLE_LOG_FLOORS`, 9 for KECCAK, 0 for the others) |
| `b_0 … b_h` | the bits of `n_t`, with `h = h_t` |

The stock prover announces the exact row counts and the memory size of the execution. Upstream gives table `t` the
height `max(⌈log2 n_t⌉, f_t)`. The row counts of a guest change with its input, but its heights, its memory size, its
stack and its WHIR schedule stay the same. One setup holds each class of a range, below. The circuit selects the
announced memory size, heights and rate among the values of the range. Each `n_t` is a cell of U. The circuit checks
that its high limbs are zero and that it is
`Σ_k b_k x^k` with boolean bits. These constraints admit exactly the counts that upstream gives the height `h`.

```
b_h (Σ_(k<h) b_k x^k) = 0                                  n_t ≤ 2^h
b_h + b_(h−1) = 1,  (Σ_(k<h−1) b_k x^k) v = b_(h−1)        2^(h−1) < n_t, only for h > f_t, v a hint
```

At its floor a table admits each count from 0 to `2^(f_t)`. The padding weight `pad_(n_t)` of the bus reads the bits,
once for each table. No other part of the verifier reads a count. The layout of the class is the layout of the counts
`2^(h_t)`. `Shape::layout` builds it and rejects the class as upstream does, if the rate is outside `1 … 4`, if the
counts `2^(h_t)` give other heights, if the stack is outside `2^16 … 2^30` words or if it has no WHIR schedule.
`log_inv_rate` is a parameter of the stock prover, from 1 to 4. The range holds each of the four rates.

`Range::capacity` gives the range of a program at a capacity `c`, `c = 30` (`MAX_STACKED_LOG`) in the setup. Its low
class has each size at its floor and the rate 1/2. Its high class has the rate 1/16 and gives each size the largest
value whose stack, with the other sizes at their floors, has at most `2^c` words. A class is in the range if each of
its sizes lies between the two bounds. The circuit has the structure of the layout of the high class, with its stack
log capped at `c` (`Range::layout`). It reads each announced size as a one-hot vector over the range
(`class::OneHot`) and selects each value that depends on it. A value that each class of the range shares is a
constant and records no gate. The verifier rejects announced sizes that give no class of the range or a stack of
more than `2^c` words.

## 5. The Merkle trees

| symbol | meaning |
|---|---|
| `q`, `n` | the queries of a level and `n = 2^⌈log2 q⌉` |
| `H` | the tree height, `depth` of the level |
| `c` | the cap depth, `min(log2 n, H)` |
| `x_i`, `y_j` | the sampled indices, `i < q`, and the same indices sorted, `j < q` |

Upstream reads the opening in sorted order. It reads one row for each distinct index, then level by level each
sibling that no path gives, and it hashes each node once. The circuit has the same result with a fixed structure.

### 5.1 Sorted paths below the cap

Path `j` holds `y_j` as `H` bits, its row and `H − c` levels. The row has `leaf_words − row_words` zero words, then the
row words. The leaf digest is Keccak-256 of the leaf words, little-endian, rate 136 bytes, padding `0x01 … 0x80`, one
call per block. At each level the node and the sibling digest (a hint) go through a switch on the path bit,
`left = a + b (a + s)` on the two packed halves of each digest, and one call hashes the ordered pair. The paths are in
sorted order. For two adjacent paths, `same_k` is 1 if their bits at `k` and above are equal.

```
same_H = 1,   same_k = same_(k+1) (1 + b_j,k + b_(j+1),k)
Σ_k (same_(k+1) + same_k) b_j,k = 0                        the first different bit increases
same_0 (row_j + row_(j+1)) = 0                             word by word, a repeated index has one row
same_(k+1) (ordered_j,k + ordered_(j+1),k) = 0             a shared parent has one ordered pair of children
```

### 5.2 The cap

The cap is the top `c` levels. Each sorted path whose cap index differs from the previous path's sends a record
`(digest, cap index, live = 1)` to the slot of its cap index. Every other slot gets a record with `live = 0`. A live
slot binds its index. Above the slots, a node is live if a child is live. A live node is the hash of its two children.
A node that is not live takes an opaque digest of the opening. The root is live and is the level root.

### 5.3 The two permutations

The records of §5.2 go from the sorted order to the cap slots. The rows `(index, folded value)` go from the sorted
order back to the sampled order, padded to `n` with the sentinel index `2^H`. The circuit then checks
`index = x_i` and uses the folded value in the sampled order. Each permutation is a `Shuffle { from, to }` of records
of two operands ([`middle.md`](middle.md) §6.3), with `to` a hint.

### 5.4 Extraction

A witness gives the bytes of an accepted U. Each distinct index gives its row once, from the first path of its run. At
each level each node with no queried sibling gives its sibling once, from the paths through it. A run of equal indices
has equal rows, and two paths with a shared parent have equal ordered children, so these bytes are well defined. With
them upstream's reader computes the same nodes as the witness, level by level, with no collision argument. A cap node
that is not live is never read. So `verify_execution` accepts the bytes.

## 6. The public values

The public values are the four words `P_k` of `I`, the limbs of the bytecode point and the limbs of the bytecode value,
in this order ([`middle.md`](middle.md) §1).

## 7. Counts

The recursion benchmark runs the leaf aggregation guest. The column counts the full circuit at the deployment
capacity 30, which is the same at 8, 128 and 400 signatures and at each rate. The chain tests in
`crates/leanvm/rec/tests/middle.rs` print these counts.

| Measure | Capacity 30 |
|---|---:|
| Keccak-f | 9,305 |
| Gates | 205,663 |
| Cells | 795,301 |
| Shuffle records | 14,255 |

## 8. The gate budget

The circuit in §7 fits a gate table of `2^18` rows. Each sorted path contributes constraints for row order,
shared parents and the cap. Its two permutations contribute shuffle records. M stores one ordinal for each
second-half row and checks the records and their ordinals with the shuffle identity. This takes no ordinal
gates. M also binds the three limbs of a packed element through its pack table. [Middle proof §§3 and 6](middle.md)
