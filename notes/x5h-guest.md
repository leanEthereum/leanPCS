<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# `guest`: leanVM's guest verifies a leanPCS opening in fewer rows

> From branch `x5h-guest` (`docs/night/guest.md`), kept as written. On `x6h-agg` the new guest is
> `crates/upstream/guests/lean_ethereum_v15.py`, behind the feature `guest-v15` (off by default); today's figures
> (2.b has seven openings) are in [`x6h-agg.md`](x6h-agg.md).

Base: `x5h-e2e` (`zk-with-basic-WHIR` `e4725d84` and the e2e note, `e2e.md` (branch `x5h-e2e`, `docs/night/`)), leanVM's aggregation
vendored in `crates/upstream` (guest `crates/upstream/guests/lean_ethereum.py`). **An exploration for leanVM's
maintainer**: these changes alter leanVM's guest, so its bytecode, its Fiat–Shamir IV and every aggregate proof
(`PROTOCOL_VERSION` 14 → 15 here). The guest still verifies exactly the openings `lean_pcs_verifier::verify` accepts:
the checks are the same, reordered and rewritten (§2), and the hints are unchanged (the host code is untouched).

## 0. Result

An opening of `2^23` words, its claim included (`print_pcs_opening_costs`), before → after:

| table | before | after | |
|---|---:|---:|---:|
| `MUL` | 91,048 | **80,109** | −12.0% |
| `DEREF` | 87,332 | **69,203** | −20.8% |
| `SET` | 40,902 | **35,247** | −13.8% |
| `XOR` | 80,239 | 80,017 | −0.3% |
| `JUMP` | 23,387 | 21,567 | −7.8% |
| `KECCAK` | 6,479 | 6,479 | 0 |
| cycles | 329,387 | 292,622 | −11.2% |

At `2^27`: `MUL` 102,114 → 90,811 (−11.1%), `DEREF` 98,230 → 80,737 (−17.8%), `SET` 52,529 → 46,660 (−11.2%). Every
size from 16 to 27 variables: §3.

**Six openings fit under the powers of two; seven do not.** The guest's rows and the committed words of one node
(`aggregate`, the statement files of `e2e.md` (branch `x5h-e2e`, `docs/night/`)):

| statement | `XOR` | `MUL` | `SET` | `DEREF` | committed words |
|---|---|---|---|---|---|
| membership (3: 24, 26, 28 variables), before | 259,535 | 294,616 (`2^19`) | 159,269 | 284,930 (`2^19`) | 35,749,888 |
| membership, after | 258,858 | **260,134 (`2^18`)** | 141,855 | **232,738 (`2^18`)** | **27,885,568** |
| 2.b (6: five at 23, one at 27), before | 491,453 | 557,935 (`2^20`) | 272,623 (`2^19`) | 538,559 (`2^20`) | 70,975,488 |
| 2.b, after | 490,113 | **491,923 (`2^19`)** | **238,528 (`2^18`)** | **431,093 (`2^19`)** | **53,149,696** |
| 2.a (6), after | 495,046 | 495,911 | 243,870 | 435,122 | 53,149,696 |
| 7 (2.b's six and `C1` again), before | 571,789 | 649,127 | 313,938 | 625,992 | 78,839,808 |
| 7, after | 570,227 (`2^20`) | 572,113 (`2^20`) | 274,158 (`2^19`) | **500,497 (`2^19`)** | 70,975,488 |

The aggregation's time (AMD Ryzen 7 PRO 8700GE, 8 threads, `taskset -c 0-7`, `aggregate --repeat 5`, its setup
apart; the host was shared, so base and new were interleaved, three rounds, and the table gives each one's fastest
round, the medians in brackets):

| statement | full memory, before → after | low memory, before → after | peak, full / low, after |
|---|---|---|---|
| membership (3) | 0.490 → **0.368 s** (−25%) [0.542 → 0.370] | 0.611 → **0.471 s** (−23%) [0.759 → 0.485] | 1.66 / 0.68 GB (2.19 / 0.88) |
| 2.a (6) | 0.845 → **0.610 s** (−28%) [1.072 → 0.659] | 1.151 → **0.840 s** (−27%) [1.318 → 1.041] | 3.06 / 1.16 GB (4.15 / 1.55) |
| 2.b (6) | 0.840 → **0.605 s** (−28%) [0.869 → 0.631] | 1.145 → **0.843 s** (−26%) [1.184 → 0.869] | 3.05 / 1.15 GB (4.15 / 1.55) |
| 7 openings | 0.897 → 0.858 s (−4%) [0.920 → 0.873] | 1.279 → 1.201 s (−6%) [1.583 → 1.420] | 4.15 / 1.48 GB (4.46 / 1.64) |

So **2.a and 2.b aggregate six openings at the cost five had** (e2e.md §2.1: 51.3M words, 0.61 s; now 53.1M, 0.61 s),
and membership drops a power of two in `MUL` and `DEREF` too. End to end on this host, 2.b's 1.98 s full / 2.30 s low
(e2e.md, the Core Ultra) would lose about 0.24 s / 0.30 s; on the phones (aggregation 2.0 s on the S25 to 7.2 s on the
S21 at six openings, e2e.md §5) about −27%, −0.5 to −1.9 s, if they scale as x86 does. Not measured on the Core Ultra
(it needs its own build) nor on a phone.

**Seven openings** (the S32 sumcheck-fold candidate) still cross three powers of two: `MUL` 9.1% over `2^19`, `XOR`
8.8% over, `SET` 4.6% over `2^18`; only `DEREF` drops. What fits now: seven openings of at most `2^21` words each
(`MUL` 74,247 and `XOR` 74,256 an opening: 520k rows of each), not seven of `2^23` (§4).

## 1. Where an opening's rows went (before)

`DBG_PROF=1 DBG_PROF_DUMP=…` (lean_vm_core's executor now dumps each pc's table and source line) on `pcs_open` alone
at `2^23` (levels of 287, 96, 41, 26 queries; level 0 rows of 64 `K` lanes, later rows of 32 `E` lanes):

- **The rows' folds and hashes** (`MUL` ≈ 40k): level 0, 287 × (32 packs + 64 products) = 27.5k; later levels 163 × 80
  = 13k (a pair of `E` lanes: a split, two recombinations, two products). About the minimum: a fold with `E` weights
  takes one `MUL` a `K` word given, and a hash cell (two `K` lanes) one `MUL` to pack; no `E`-linear map of a packed
  cell gives two lanes independent weights.
- **The residuals** (`MUL` 11.8k, `XOR` 11.8k): `prod_t (d_t + W_t(x))`, two of each a query and variable; minimal for
  the recurrence.
- **The eq-table reads**: each product read its weight through a `DEREF`, 64 a level-0 query: 23k `DEREF` (27%).
- **The paths and their bookkeeping** (`MUL` ≈ 33k, `DEREF` ≈ 40k, `SET` ≈ 25k): a record `links * xi^8` (4 `MUL`) a
  query; a merge (352 an opening) 32 `MUL` (its owner's record `links * (owner g)^8`, 5; `pcs_same_digest`, 8 and 14
  `DEREF` for its call; the part's `b + 1` squarings and a division; two `assert ==` per window compared); each loop
  iteration copying its 8 captured values and each leaf a call (7 `DEREF`, 3 `SET`, 2 `MUL`).

## 2. The changes (`lean_ethereum.py`; what to take to leanVM)

1. **Two queries an iteration** (`pcs_queries`): `pairs_g = g^(n // 2)` iterations, each opening two queries, then the
   last one alone when `n` is odd (two shape fields, `LS_QP = g^(n // 2)`, `LS_QO = g^(n % 2)`; `PCS_LS` 10 → 12;
   `pcs_tree` takes them). The two rows are hinted, packed and hashed, then **folded together, each entry of the eq
   table read once** (`pcs_leaf0_pair`, `pcs_leaf1_pair`, inlined: no call, `addr` free in the loop's reserved
   frame); then their records (`pcs_record`), then their paths in order (`pcs_tie`). Half the eq reads, half the
   loop's copies, no leaf call: `DEREF` −20k, `SET` −4.5k, `MUL` −1k an opening. Each witness stream is popped in the
   same order as before (the rows of a pair, then the slots, owners and siblings path by path), so the hints are
   unchanged; the marks are still `g^place`, distinct.
2. **Interleaved records**: the record of the path at place `p` at `links * g^(p + 1)`, its field `f` at
   `f · PCS_RS` (`PCS_RS = PCS_Q_CAP + 1`), the one before the first at `links`. A record is one product away (was
   four), an owner's one (`oprev = links * owner`, was five); `pcs_path` takes `prev` and derives `rec = prev g`. The
   owner hint stays `g^place`. `MUL` −2.4k.
3. **Equalities written over written cells**: `pcs_same_digest` (inlined) writes `Y a0`, `a1 + Y a2`, `a3 + Y s2` over
   the node's three cells, `pcs_same` and `pcs_parted` write the earlier record's windows, fold and leaf cells over
   this one's and the earlier split-table entry over this one's. Write-once memory makes each store the equality
   `assert ==` checked (the cell was written before: a `KECCAK` output, a hinted window, `pcs_record`'s store, a
   table entry), at a `DEREF` instead of a `MUL`. `MUL` −2.5k, `DEREF` −2.8k.
4. **A merge's part by table**: `exponent_tables` gains `PART_TAB` (320 entries, once a node): at bit `b > 0` and
   pattern `n` with bit `b` set, `g^(2^b − 2 + n mod 2^b)`, the arm of `shake_part` (0 where bit `b` is clear, which
   `pcs_parted` rules out). It replaces the `b + 1` squarings, the division and the arm's range check (the entries are
   below `PCS_PART_ARMS` by construction, read at a range-checked window); the second `pcs_parted`
   (`pcs_parted_again`) reuses the first's table pointer. `MUL` −2.3k.
5. **A merge's rest bound** a literal per `d` (`assert_rest`, spelled out as `assert_window` is): one `MUL` (was 3).
6. **The right sibling's copy** in `shake_levels` read through the run's pointer (`runp`, the `addr` the window
   computes anyway): a `DEREF` instead of a `MUL`, 1.8k an opening.

Soundness: every check of the old guest is made, on the same cells, by an equal check (1, 2, 5, 6: reordered or
re-addressed; 3: `assert a == b` ≡ the write-once store of `a` over `b`; 4: the table's value is the old computed one
wherever `pcs_parted` passes, and the old range check is implied). leanVM's aggregation tests pass with the new guest
(`cargo test -p aggregation`, 80 tests: every aggregation, forged openings refused at 16 and 19 variables;
`forged_large_pcs_opening_hints_are_rejected` at 25, `PCS_FORGE_N=25`; 31 not run, its opening is not cached), and
`protocol_version_pins_the_guest` is re-pinned (version 15, IV `90516b1b…`).

**leanVM's `formal/`** (not vendored here) transcribes the guest: its model of `pcs_open` would take the pair loop
and the odd tail, the shape's two fields, the interleaved record addresses, `PART_TAB` in `exponent_tables` and its
lemma (the entry is the old part where the split tables agree), the write-over form of the equalities (its write-once
semantics already makes them asserts), `assert_rest`, and the new pin.

## 3. Every size (claim and opening, `print_pcs_opening_costs`, after)

| `n` | 16 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `MUL` (k) | 60.4 | 69.2 | 71.4 | 74.2 | 78.7 | 80.1 | 81.0 | 83.5 | 85.9 | 90.8 |
| `XOR` (k) | 61.7 | 70.1 | 72.0 | 74.3 | 78.4 | 80.0 | 81.4 | 83.6 | 85.6 | 89.6 |
| `DEREF` (k) | 49.6 | 58.3 | 60.4 | 63.3 | 68.0 | 69.2 | 69.6 | 73.2 | 75.5 | 80.7 |
| `SET` (k) | 15.8 | 23.9 | 26.5 | 29.4 | 33.6 | 35.2 | 36.7 | 38.7 | 41.4 | 46.7 |

(before, `MUL`: 68.7, 79.3, 81.3, 83.7, 89.5, 91.0, 91.2, 95.5, 97.4, 102.1.) A node's own rows beside its openings:
`MUL` 0.6k, `XOR` 0.4k, `SET` 15.6k, `DEREF` 4.3k.

## 4. Seven openings: what is left

At `2^23` an opening must lose about 8.5% more `MUL` (to 74k), 8% of its `XOR` and 5% of its `SET`. `MUL` has some room
left in the bookkeeping (the query positions' decoding, ~4.7k: a range check, a table read and a shift a window; the
windows' returns, 1.7k; the merges' remaining ~4k), but `XOR` has none outside the minimal parts: the folds' sums
(level 0: 63 a row), the sponge's absorption of the rows' later blocks (9 a block, 15k an opening, 19%) and the
residuals. Seven openings at `2^23` need a different leaf (fewer blocks: rows hashed as fewer, wider cells is not
possible, a `KECCAK` cell is two lanes) or fewer queries, both leanPCS's, not the guest's. Seven openings of at most
`2^21` words fit now (§0).

## 5. Reproduce

```sh
PCS_N=23 cargo test --release -p aggregation print_pcs_open_rows -- --ignored --nocapture        # pcs_open alone
PCS_MAX=27 cargo test --release -p aggregation print_pcs_opening_costs -- --ignored --nocapture  # claim and opening
LAYOUT_LOG_MEM=22 LAYOUT_ROWS=x,m,s,d,j,k cargo test --release -p lean_vm_core --lib print_committed_size -- --ignored --nocapture
taskset -c 0-7 target/release/aggregate --threads 8 --repeat 5 [--memory low] [--keep 0,1,2,3,4,5,0] b.pcs
```

`print_committed_size` prints the committed words of given table heights and each table's columns at its height
(`XOR`, `MUL`, `DEREF` 15 columns, `SET` 8, `JUMP` 14, `KECCAK` 99 at `2^16`): a table past `2^19` adds 7.86M words.
