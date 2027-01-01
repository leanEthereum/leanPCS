<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# The leanVM verifier as a fixed circuit

This circuit computes the checked entry point `verify_execution` of leanVM's verifier at `179bd99f`
(`leanvm_verifier`) for one program and a range of height classes (§4), except the check of the bytecode value. The
circuit gives the bytecode point and value as public values, and π1 checks them on its fixed table (§3). With that
check it accepts exactly the proofs of the classes of the range that the verifier accepts. π1 proves it
([`pi1.md`](pi1.md)). Code is in `crates/leanvm/verifier_circuit`
(`build(bytecode, range, public_input, proof)` gives the circuit and its witness, `circuit(bytecode, range)` the circuit
alone and the recorded cell of each witness word, `witness(bytecode, range, public_input, proof, cells)` the witness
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
- A witness value guides only the reader of U and the hints. The structure of the circuit depends on no witness
  value, so the program and the range fix the circuit.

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

The little-endian words of `I` are the byte reversals of the public words `P_k` of [`pi1.md`](pi1.md) §1. The
circuit makes them from the 64 bits of each `P_k`.

## 3. Each upstream check

| upstream check | the circuit |
|---|---|
| `AnnouncedHighLimb`, `PcsInverseRate`, `AnnouncedTableSizes`, `CommittedSize`, `StackedClaims`, `BytecodeShape`, `MultilinearSize`, `NotPowerOfTwo`, `WhirShape`, `QueryCountLadder`, `WhirNoTerminalLevel` | The class is one of the range (§4). U announces the log of the memory size, the row counts and the log of the inverse rate. The circuit selects these two logs and each table's height among the values of the range, checks that each row count gives its table's height and derives the stack from these sizes. The builder takes the layout of the high class and computes the WHIR ladder of each stack log and rate of the range at build time |
| `GkrLayer`, `TableSumcheckTerminal`, `KeccakProduct`, `KeccakLayer`, `KeccakOpening` | each equality as gates and one `assert_eq` |
| `BusCountZero` | `assert_nonzero`, a hint of the inverse and one product |
| public memory | the three public memory lines from the words of `I` |
| `GrindingNonce` | §2, at each level |
| `MerkleRootMismatch` | the root's take of §5.1 on the observed root of the level |
| `WhirFinalQuery`, `WhirTerminal` | the fold of each opened row against the residual at the query point, and the terminal with the basis and the glued claims |
| `BytecodeValue` | the bytecode point and value are public values. π1 checks them on its fixed table ([`pi1.md`](pi1.md) §7) |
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
counts `2^(h_t)` give other heights, if the stack is outside `2^16 … 2^32` words or if it has no WHIR schedule.
`log_inv_rate` is a parameter of the stock prover, from 1 to 4. The range holds each of the four rates.

`Range::capacity` gives the range of a program at a capacity `c`, `c = 32` (`MAX_STACKED_LOG`) in the setup. Its low
class has each size at its floor and the rate 1/2. Its high class has the rate 1/16 and gives each size the largest
value whose stack, with the other sizes at their floors, has at most `2^c` words. A class is in the range if each of
its sizes lies between the two bounds. The circuit has the structure of the layout of the high class, with its stack
log capped at `c` (`Range::layout`). It reads each announced size as a one-hot vector over the range
(`class::OneHot`) and selects each value that depends on it. A value that each class of the range shares is a
constant and records no gate. The verifier rejects announced sizes that give no class of the range or a stack of
more than `2^c` words. As upstream's `build_layout`, it rejects a row count above `2^30` (`MAX_TABLE_LOG`) before it
computes the heights (`Range::find`).

## 5. The Merkle trees

| symbol | meaning |
|---|---|
| `(d, i, λ)` | a claim, that the node at the index `i` and the level word `λ` has the digest `d` |
| `λ(t, k)` | the level word `x^(2^32 t + k)` of depth `k` in the tree of WHIR level `t`, the root at depth 0 |
| `n`, `[a, b]` | the words of a level-0 row of the class, and the range of `n` over the classes of the range |
| `q_i` | the query slots of a level, `i` below the largest query count of the range |

Upstream reads each opening in sorted order. It reads one row for each distinct index, then level by level each
sibling that no path gives, and it hashes each node once. The circuit has the same result with a fixed structure
(`merkle.rs`).

### 5.1 The pool

The openings of all WHIR levels are one pool of identical hash units. A unit takes the claims `(l, x i, x λ)` and
`(r, x i + 1, x λ)` of two children and gives the claim `(Keccak-256(l ‖ r), i, λ)` of their parent. In an opening of
a level of the class, the first entry of each index gives the claim of its leaf (§5.3), and the root of the level takes
the claim `(root, 0, λ(t, 0))`. A free claim is one that the prover chooses. It gives a taken claim that no unit and no
leaf gives, such as a sibling, or it fills the pool with a zero claim. A sink takes a claim of the level word zero,
which no node has. One shuffle states that the given claims are the taken claims, as multisets.

The pool has fixed sizes (`Ladder::pool`). The units are the most path nodes of the levels of one class of the range,
the free claims are one more than the units and the roots, and the sinks one more than the entries. The units of the
openings come first. The first unused unit hashes two zero digests, and each later one hashes the digest of the
unused unit before it and a zero digest. The exponents of the level words of the roots of consecutive trees differ
by `2^32`, and the bounds of the sizes keep each exponent below the order of `x`.

### 5.2 The leaf

A row of a deeper level has `3 · 2^fold` words, three for each lane, and its leaf is the Keccak-256 of the row. A
level-0 row has one word for each committed lane, lane 0 first. Its length `n` depends on the class, so the circuit
reads `[a, b]` as a one-hot vector and gives each entry `b` free words. If `a = b`, the leaf is the Keccak-256 of the
row. Otherwise `hash_prefix` computes the Keccak-256 of the first `n` words by the explicit selected schedule of
`Plan::hash_selected`. `prepare` computes the plan once for each opening. It absorbs the `⌊b/17⌋ + 1` blocks of 17
lanes of the longest message. Lane `j` of block `k`, at the word `w = 17k + j`, is

```
row word                                     w < a
[w = n] + [j = 16] top_k                     w ≥ b, one padding word
[w < n] row_w + [w = n] + [j = 16] top_k     a ≤ w < b, one gate, two if j = 16 and a < w
stop_k = [17k ≤ n] + [17(k+1) ≤ n],   top_k = stop_k 2^63
```

So the lanes below `n` are the row, lane `n` holds the pad byte `0x01` and the last lane of the block in which the
message ends holds the pad bit `0x80`. The digest is `Σ_k stop_k s_k`, with `s_k` the first four lanes of the state
after block
`k`. It is the first four lanes of the state after the last block of the class's message. The words past `n` do not
enter the digest, and no
constraint sets them to zero. The level-0 fold of a row takes the equality table at the fold challenges times
`[w < n]` (`whir.rs::level_weights`), so those words do not enter the folded value either.

### 5.3 The queries

A level samples the query slots of the largest query count at each tree height of the range, and the class's height
selects the window of each slot. A slot past the class's query count is a copy of slot 0. The witness reader sorts the
slots by their index values into the entries of an opening and marks each entry whose index equals that of the entry
before it. The order and the boolean marks are hints. A marked entry states the equality, takes the folded value of
the entry before it and gives a claim of the level word zero. Each other entry gives the claim of its leaf at the level
word of the leaf depth. The rows `(index, folded value)` go from the
sorted order back to the slot order by a `Shuffle { from, to }` of records of two operands ([`pi1.md`](pi1.md) §6.3),
and the circuit checks `index = q_i` in the slot order. A level that the class does not have gives and takes claims
of the level word zero only.

### 5.4 Extraction

A witness gives the bytes of an accepted U. Each claim of a nonzero level word is given and taken once. A sink takes
none of them, and one root take ends each tree. So each leaf claim rises through one chain of units to the root of its
level, and each place on a queried path and each sibling of such a path has one digest. The bytes are, for each level,
the row of each distinct index and, at
each depth, each sibling that no queried path gives, in upstream's order. The circuit's reader takes these bytes
through upstream's reader (`read_paths`). With them upstream's reader computes the same nodes as the units, level by
level. So `verify_execution` accepts the bytes.

## 6. The public values

The public values are the four words `P_k` of `I`, the limbs of the bytecode point and the limbs of the bytecode value,
in this order ([`pi1.md`](pi1.md) §1).

## 7. Counts

The recursion benchmark runs leanVM's unified aggregation guest. The column counts the full circuit at the deployment
capacity 32, which is the same for each run of the guest up to the capacity. The chain tests in
`crates/leanvm/rec_2/tests/pi1.rs` print these counts and the gates of the deployment.

| Measure | Capacity 32 |
|---|---:|
| Keccak-f | 10,292 |
| Gate table | `2^18` rows, `G = 18` |

For each program of at most `2^27` instructions, `VerifierCircuit.Count.circuit_gates` bounds the gates by `2^22`, and
`VerifierCircuit.Count.circuit_sizes` bounds the Keccak-f calls by `2^16` and the shuffle records by `2^19`
(`formal/Proofs/verifier_circuit/VerifierCircuit/Count/Walk.lean`).

## 8. The gate budget

π1's gate table has `2^G` rows. `Setup::new` takes for `G` the least height whose `2^G` rows hold the gates and exceed
the lane degree of [π1 §5.1](pi1.md), and `Wiring::new` raises it to the heights of the pack table and the constants.
The
claims of the Merkle pool and the rows of the query order (§5) are shuffle records. The selected schedule of a
level-0 leaf costs `b − a` lane gates and one more for each block end `w = 17k + 16` with `a < w < b`. π1 stores one
ordinal for each
second-half row and checks the records and their ordinals with the shuffle identity. This takes no ordinal
gates. π1 also binds the three limbs of a packed element through its pack table. [π1 §§3 and 6](pi1.md)
