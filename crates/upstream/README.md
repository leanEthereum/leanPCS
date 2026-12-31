# leanVM, vendored

leanVM's crates this repository builds on, copied from [leanVM](https://github.com/leanEthereum/leanVM),
branch `lean-pcs-zk-for-free`, commit `10a632c8554e5152299b1c6fa61f9b54863a2fc4` (MIT OR Apache-2.0,
[`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE); Copyright (c) 2026 leanEthereum), in leanVM's own
layout (`crates/<x>` there is `crates/upstream/<x>` here, and `guests/` is `crates/upstream/guests`), so that they
can be changed here. Each change against upstream is listed below.

| Crate | Path | Used for |
|---|---|---|
| `primitives` | `prover/primitives` | the provers' fields, kernels, multilinear helpers, bit transposes, streaming stores |
| `parallel` | `prover/parallel` | the provers' thread pool |
| `keccak256` | `keccak256` | Keccak-256 and the trees' batched SHAKE256 |
| `pcs` | `prover/pcs` | WHIR's prover (under `lean_pcs_prover`; `pcs_claim`'s masked-layout tests) |
| `lean_pcs_prover`, `lean_pcs_verifier` | `lean_pcs/{prover,verifier}` | leanPCS: every commitment and opening, and their reference check |
| `fiat_shamir_prover` | `prover/fiat_shamir_prover` | the provers' leanPCS transcript |
| `verifier` | `verifier` | leanPCS's field, transcript and errors (as `leanvm_verifier` in this repository's crates) |
| `allocator` | `allocator` | jemalloc's configuration |
| `bench_harness` | `bench_harness` | the benches' and tests' harness: peak memory, the trace tree |

**leanVM's aggregation** (2026-12-23), from the same branch at commit `6a633f6480f553e8170bd88910618d4507bbcb65`, for
[`mobile/aggregate`](../../mobile/aggregate/README.md), which aggregates the benchmarks' leanPCS openings into one
leanVM proof (42k lines of Rust and the guest's 6.7k of zkDSL):

| Crate | Path | Used for |
|---|---|---|
| `aggregation` | `aggregation` | one node of an aggregation tree: its guest's witness, the proof, its check |
| `claims` | `claims` | what an aggregate proof attests |
| `dispatch` | `dispatch` | the prover as `aggregation` calls it |
| `lean_vm_core` | `prover/lean_vm_core` | leanVM's prover of an execution |
| `keccak_gkr` | `prover/keccak_gkr` | its Keccak-f GKR |
| `isa`, `zkdsl_compiler` | `isa`, `zkdsl_compiler` | the VM's instruction set, the guest's compiler |
| `lean_xmss`, `lean_sphincs`, `lean_da` | `lean_xmss`, `lean_sphincs`, `lean_da` | the signatures and blobs a node may also take |
| the guest | `guests/lean_ethereum.py` | the program every node proves |

Not vendored: leanVM's API crate `lean_vm` (the aggregator calls `aggregation` and `dispatch` as it does), `lean_vrf`,
the CPU tiers (`crates/tiers`), the bindings and `bench`.

## Changes against upstream

- **The aggregation, on these crates** (2026-12-23): the crates above are 6a633f64's but for `dispatch` (no CPU
  tiers: the build's own prover, `base`, is the only tier; its `Cargo.toml` and `src/tiers.rs`), `aggregation`'s path
  to the guest (`src/guest.rs`) and `keccak_gkr` (its bench `hash_batch` and the dev-dependencies only it used
  removed). The shared crates stay 10a632c8's with the changes below, and gain what the aggregation reads:
  - `verifier` is 6a633f64's (10a632c8's execution-proof verifier, removed below on 2026-12-21, back, and the WHIR
    ladder of leanPCS's shape, below), its path to `formal/` the repository's;
  - `lean_pcs_verifier`: 6a633f64's statement (`src/statement.rs`: `h40`, `statement`, `STATEMENT_BYTES`), the replay
    of an opening (`replay`, `Replay`, `RecordedTree`, `ShakePath`); `element_bytes` and `element_of_bytes` stay public
    (`pcs_claim`);
  - `keccak256`: 10a632c8's `lib.rs` (SHAKE256 and Keccak-256 of secrets, leanXMSS's tweakable hash, `pad`,
    `permutations`) and module `positions`, back;
  - `primitives`: `F64::div_by_g`, `log2_ceil_usize`, `multilinear::{eq_eval, shrink_eq_high, poly_eval}`,
    `field::x8` and the re-exports `F64x8`, `mul2`, back;
  - `pcs`: the module `ood` and the re-export `RingSwitchOpen`, back; `fiat_shamir_prover`:
    `merkle::{hash_words, hash_pair}`, back.

  This repository's proofs are unchanged, and the aggregate proofs of the benchmarks' openings were byte-identical to
  leanVM 6a633f64's (until `h40` became SHAKE256-320, below).
- **The low-memory mode** (2026-12-23; `pcs::whir::set_low_memory`, `dispatch::TieredProver::set_low_memory`, the
  aggregator's `--low-memory`; off by default): the same proofs (`lean_vm_core`'s `tests/verifiers/low_memory.rs`), a
  lower peak, slower. Upstream it keeps a level-0 codeword up to 1 GiB, and keeps one whole on Apple's targets. Here:
  - `pcs`: no level-0 codeword kept, on every target (`whir.rs`, `commit_oracle`); `whir::commit` encodes level 0
    two pieces a coset (`LOW_MEMORY_PARTS`, `CommitOptions::parts`); `open_batch_mixed_whir_stacked`'s deeper levels
    keep no codeword (their openings rebuild the rows they read, `stack_open.rs`); `whir::low_memory`;
  - `lean_vm_core`: the bus GKR stores no leaf level, its largest. `leaf.rs`'s `LeafWindows` builds the leaves `2^18`
    at a time (`LOW_MEMORY_WINDOW`), for levels two and four, then for the leaf layer, which
    `gkr::prove_products_rebuilt` runs in three passes over the windows: round 0's messages, round 1's on each window
    folded once, and the fold by both challenges, a quarter of the level, which the later rounds take
    (`rebuilt_leaf_layer`). `build_leaves` and the windows share their plan (`LeafPlan`). Tested in `leaf::tests`.
- **The memory modes and the aggregation's prover time** (2026-12-23, measured in
  [`mobile/aggregate`](../../mobile/aggregate/README.md); the same proofs, the aggregate proofs then still
  byte-identical to leanVM 6a633f64's, until `h40` became SHAKE256-320, below):
  - `pcs::whir::Memory` (`Full`, `Medium`, `Low`), `whir::set_memory` and `memory`,
    `lean_vm_core::BaseProver::set_memory` and `dispatch::TieredProver::set_memory` (`Memory` re-exported by both), the
    aggregator's `--memory`. `set_low_memory(on)` is `Low` or `Full`; `whir::low_memory` is now "level 0 as in low
    memory", true in `Medium` too. `Medium` commits level 0 as `Low` does and keeps the rest as `Full` does: the deeper
    levels' codewords (`stack_open.rs`) and the bus's leaf level (`leaf.rs`, which reads `memory() == Low`). Tested in
    `tests/verifiers/low_memory.rs` (the three modes, the same bytes).
  - `aggregation`: each leanPCS opening's hints are a task of the pool (`node.rs`; `hints.rs`'s
    `lean_pcs_opening_hints`, `lean_pcs_statement_hints`; `lean_pcs_hints`, now theirs, is the tests'), assembled in
    the statements' order: the same hints. The test `print_pcs_opening_costs` reads `PCS_MAX`.
  - `lean_vm_core`: `LeafWindows::build` makes one task of each `CHUNK` of a group's rows with leaves in the window,
    not one of each of the plan's tasks (a window holds the leaves of a few); `QuaternaryLayerState::fold_scalar`
    stores a folded layer under `STREAM_MIN_BYTES` (32 MiB) as usual, not with streaming stores (a low-memory window's
    is read again from the cache).

- **`h40` is SHAKE256-320** (2026-12-25): `h40(tag, x)` is the first 40 bytes of SHAKE256 of `tag32 || x`, not
  `keccak256(tag32 || x || 0x00) || keccak256(tag32 || x || 0x01)[..8]`; the statement's form unchanged (its count
  byte below).
  - `lean_pcs_verifier`: `src/statement.rs`'s `h40` (its known answers by Python's `hashlib.shake_256`);
  - the guest: a claim's hash (`pcs_claim`) and a statement's (`pcs_statement`) are one SHAKE256 sponge each
    (`pcs_shake`, as the claim's seed already was), padding 0x1F after the input and 0x80 at its last block's last
    byte; `pcs_keccak` and `pcs_keccak_tail` (two Keccak-256 last blocks after one shared chain, a counter byte each)
    are gone, and the shapes (`pcs_claim_shape`, `pcs_statement_shape`) give one padding byte. An `h40` costs one
    Keccak-f row fewer;
  - `aggregation`: `placeholders.rs` checks where the guest puts the padding byte of a claim (its last cell, at byte
    `10 - 8 (n % 2)`), in place of the counter's room in the last block; `PROTOCOL_VERSION` 15 (from 14), the
    guest's Fiat–Shamir IV pinned anew (`protocol_version_pins_the_guest`).

  The aggregate proofs are no longer leanVM 6a633f64's: they attest the new statements.
- **The statement's count byte** (2026-12-26): a statement is
  `h40("leanPCS-statement", h40("leanPCS-claim", c_1) || ... || h40("leanPCS-claim", c_k) || k)`, the count `k` one
  byte, so that its input (`33 + 40 k` bytes) is odd and never ends on a SHAKE256 block.
  - `lean_pcs_verifier`: `src/statement.rs`'s `statement` (its known answers recomputed by Python's
    `hashlib.shake_256`);
  - the guest: `pcs_statement_shape`'s constant is the count byte then the padding byte, added to the cell after the
    hashes (byte `8 (k % 2)`, then the next); the blocks and tails are unchanged (`(33 + 40 k) // 136` whole blocks,
    as before at every `k`). A statement of six claims is two whole blocks and the count;
  - `aggregation`: `placeholders.rs` asserts that no statement's input ends on a block; `PROTOCOL_VERSION` 16 (from
    15), the guest's Fiat–Shamir IV pinned anew.

- **No out-of-domain answer: level 0 in the unique-decoding regime** (2026-12-28): leanPCS's commitment is its root
  alone, so a claim is `version || n || root || point || value`, `66 + 24 n` bytes; the opening samples no `epsilon`
  and opens the claim alone (target `value`, weight `eq(point, ·)`); level 0 is analysed at the unique-decoding radius
  (`1/4` at rate 1/2, a list of one, a fold round's error `(2 + n_0)/|E|`), so its queries are 345 at rate 1/2 (211,
  173, 157 at the rate exponents 2, 3, 4) and it grinds no fold bit; later levels are unchanged.
  - `lean_pcs_verifier`: `Commitment { root }`, `ood_point` and `OOD_TAG` gone, `claim_len` added, `verify_folds`
    without `epsilon`; `zk::good_commitment` gone (no out-of-domain point to keep out of `K`); the `whir_table` search's
    level 0 in the unique-decoding regime, `WHIR_QUERIES`, `WHIR_FOLD_GRINDING` and the Lean verifier's tables its
    output; the known answers of `src/statement.rs` recomputed by Python's `hashlib.shake_256`;
  - `lean_pcs_prover`: no out-of-domain projection at the commitment, one claim an opening; `zk::commit` draws its
    table once; the pinned digests are the new commitments', claims' and proofs';
  - the guest: `pcs_claim` reads `n + 1` elements (the claim record 14 cells), the padding byte at byte
    `2 + 8 (n % 2)` of the claim's last cell; `pcs_open` has no `epsilon`, no out-of-domain point
    (`pcs_ood_coordinate`, `pcs_reverse` gone) and closes on `eq(point, ·)` alone;
  - `aggregation`: `placeholders.rs` asserts the new padding offset, the out-of-domain placeholders gone; the openings
    cache's `VERSION` 2; `PROTOCOL_VERSION` 17 (from 16), the guest's Fiat–Shamir IV pinned anew. An opening costs the
    guest about 10–12% more cycles (`print_pcs_opening_costs`: level 0's 345 queries; the claim's part halves).

  The aggregate proofs attest the new statements.
- **Statements of 64 claims, a node budget of 800,000** (2026-12-29, as leanVM `80f9566a`): `lean_pcs_verifier`'s
  `MAX_CLAIMS_PER_STATEMENT` is 64 (from 16), and `aggregation`'s `NODE_BUDGET` 800,000 (from 200,000) with the same
  weights, so a node takes 64 raw openings (`RAW_PCS_WEIGHT` 12,500, `PCS_MAX_OPENINGS` 64).
  - the guest: `PCS_MAX_BLOCK_PAIRS` is a placeholder, the larger of a claim's block pairs at the most variables (3)
    and a statement's at the most claims (`(33 + 40 · 64) // 136 // 2 = 9`): `pcs_absorb`'s chain held 3 pairs, a
    statement of at most 26 claims;
  - `aggregation`: the budget's tests at 800,000; the statements' tests at 64 claims; `PROTOCOL_VERSION` 18 (from 17),
    the guest's Fiat–Shamir IV pinned anew.

  Not ported from `80f9566a`: leanVM's `2^32` stack (`MAX_STACKED_LOG` 32, its WHIR table and the guest's exponent
  widths). Here the stack stays at `2^30`. It holds every leanPCS node within the budget: 64 openings of `2^32` words
  commit 876M words (`2^29.71`; `a_statement_of_the_largest_openings_aggregates` with `PCS_N=32 PCS_K=64`, 104 GB on the
  EPYC, with making the openings), 64 of `2^26` to `2^30` words 813M, 64 of `2^16` to `2^19` words prove in 31 GB.
  It does not hold every raw-signature node within the budget: past about 29,000 leanXMSS signatures (its XOR table
  past `2^23` rows) or 4,500 leanSPHINCS ones (its KECCAK table past `2^22`), where the budget admits 50,000 and 8,000,
  the prover refuses the node (`ProvingFailed`, a stack of `2^31` words); 200,000 admitted 12,500 and 2,000, which fit.

- **A level-0 leaf lists its lanes from lane 0** (2026-12-30, as leanVM pull request 1289, merged as `eaeedfd1`): a
  leaf of a level-0 tree is the words of its lanes in order, lane 0 first, where it was the zeros of the lanes a
  commitment leaves out, then the committed lanes from the last down. In a leanVM proof's trees (Keccak-256) a leaf is
  the committed lanes alone, the 33 to 64 its stack fills; a leanPCS leaf (SHAKE256-320) is all 64 lanes. The plain
  pinned digests of `lean_pcs_prover`, at `n = 16 … 20` and 24, 26, 28, are that pull request's. The guest and
  `aggregation`: the next item.
  - `verifier`: `Tree::open` and `Transcript::merkle` take the leaf's words alone (`leaf_words`: no `row_words`, no
    zeros in front), `whir.rs`'s `lanes_of` reads a level-0 leaf as it comes and pads it with zeros; `lean_pcs_verifier`
    (`hash.rs`) the same.
  - `prover/pcs`: the encoder's rows are lane 0 first, their zero padding at the end (`ntt/stage.rs`, its `Stage`
    without `row_words`; `split.rs`; `plan.rs`'s `pad`); `merkle.rs` hashes a row cut or zero-extended to its leaf
    (`MerkleBuilder::new(num_leaves, row_words, zero_words, leaf_words)`), and its `CutTree` keeps the leaves' shape:
    `leaf` gives a fetched row's part of its leaf and `open` takes the group's positions and rows (no `fetched_row`);
    `whir.rs` opens rows in that order.
  - **Kept here, turned around**: leanVM deleted the hashing from a shared sponge state (`keccak256::zero_prefix_state`,
    `LeafHasher`'s state), which its shorter leaves do not need. A leanPCS leaf is all 64 lanes, so the state stays,
    for the zeros at the head of a leaf: `CommitOptions::first_lane` (a commitment whose first lanes are zero leaves
    them out: neither held, encoded nor read; `Split::new`'s `first`, `LaneRounds::new`'s and `fold_lanes`'s `first`,
    `lean_pcs_prover`'s `Committed::first_lane`) and the leading lanes told zero give `zero_words`, whose whole blocks
    are absorbed once (π2's `Q`, `docs/recursion.md`). `CommitOptions::whole_leaves` says whether a leaf is every lane
    (`lean_pcs_prover` sets it) or the committed ones (leanVM's); an opening's leaves are its commitment's, so
    `open_points` and the level-0 provers take no `carried_lanes`.
  - Tests: `pcs`'s `truncated_lanes_match_an_explicit_zero_tail` takes a first lane and both kinds of leaves, and
    `split_lanes_give_the_plain_encode` lanes left out in front; `pcs`'s `tests/leaf_order.rs` (both kinds of leaves at
    every rate, from a first lane, told or found, kept or rebuilt, in parts: the dense commitment's root and opening,
    which `verifier::verify_whir` accepts with the leaf's lane count and no other; a changed, reversed or rotated leaf
    rejected) and `lean_pcs_prover`'s `first_lane_tests.rs` (the same on leanPCS's trees); `merkle.rs`'s
    `leaves_of_rows_match_their_images` (for `padded_rows_tree_matches_full_width`) and
    `every_leaf_geometry_hashes_and_opens_as_its_image`; `lean_pcs_prover`'s
    `lanes_from_a_first_lane_give_the_bytes_of_the_zero_extended_table` (a few cases by default, every one in the
    ignored `every_first_lane_gives_the_bytes_of_the_zero_extended_table`; the larger sweeps of the two files above are
    ignored too). Gone with what it tested: `verifier`'s `merkle_rejects_a_leaf_with_a_nonzero_left_out_word`.
    `stack_open` asserts that a ring switch reads a stack from lane 0.
- **The level-0 leaf in the aggregation** (2026-12-30; the leaf: the item above): the guest hashes a child's leaf as
  the lanes it holds and folds its words as they come.
  - the guest: `level0_leaf` hashes a child's leaf as its `n` hinted lanes (`keccak_cells` with `len = 8 n`: an odd
    `n`'s last lane is alone in its cell and proved in `K`), `level0_fold` folds the leaf's word `l` by the eq table's
    entry `l`, and `level0_row`, `level0_rows` take `n = 64 - z`, one arm for each count `z` of lanes left out
    (`ZERO_LANES_CAP`, as before); `pcs_leaf0` folds a leanPCS leaf's lanes in that order (it hashes the same cells);
    the table `LIG_LEAF_CELLS` is gone (`opening_query` computes a deeper level's `3 * 2^folds / 2` cells);
  - `aggregation`: `child.rs`'s `merkle_hints` gives a level-0 row as its leaf's words (the replay's
    `MerklePath::leaf`, the proof's words); `placeholders.rs` without `LIG_LEAF_CELLS` and
    `OpeningShape::row_words`; the tests `level0_rows_are_the_native_leaves` (the leaf at every count of lanes) and
    `an_odd_leafs_last_lane_is_proved_in_k` (new, after leanVM's `a_second_lane_in_an_odd_leafs_last_cell_is_refused`:
    here a row is hinted a lane a cell); the openings cache's `VERSION` 3; `PROTOCOL_VERSION` 19 (from 18), the guest's
    Fiat–Shamir IV pinned anew;
  - `lean_vm_core` (`pcs.rs`, `witness.rs`) and `aggregation`'s `lean_pcs.rs`: comments only.

  A child's leaf of 62 lanes or fewer costs the guest less (a `SET` for every two lanes left out, more from 57 lanes
  down), one of 63 lanes two cycles more for three rows (its last lane alone in a cell), and one `KECCAK` row less when
  it holds at most 50 lanes (three blocks of 136 bytes, not four; two at 33 lanes): a node of two children runs 452,974
  cycles where it ran 453,521 (leaves of 6 leanXMSS signatures, 62 lanes each) and 416,447 for 427,343 (leaves of 50, 41
  lanes), and a node of two such nodes 472,391 for 473,739 and 459,377 for 479,500 (the test rate;
  `print_recursion_costs`). A leanPCS opening
  costs the guest the same instructions as before, and the aggregation of the benchmarks' openings takes the same time
  and memory ([`mobile/aggregate`](../../mobile/aggregate/README.md)). The aggregate proofs attest the new openings.

- **Removed: what this repository does not reach** (2026-12-21; what the aggregation needs is back since 2026-12-23,
  above):
  - `bench_harness` prints its trace tree's percentages with its own `pretty_f64` (`src/trace.rs`), not `isa`'s;
  - the benches of `keccak256`, `lean_pcs_prover` and `pcs`, and the dev-dependencies only they used (`pcs` keeps
    `allocator` for `mobile-benchmark`'s `examples/ntt_bench.rs`);
  - `bench_harness`'s timing (`Plan`, `Timing`, `env_usize`, `bencher_json`): `peak_rss_bytes` and the trace tree
    are left.
  - `lean_pcs_prover`: `commit_leading` (the tests call `commit_leading_with`) and `CommittedOracle`'s `commitment`,
    `open`, `open_many` (`Committed::from_parts`, then `open`);
  - `fiat_shamir_prover`: the re-export `SECURITY_BITS`;
  - `primitives`: `F192::pow` (its test now checks products against the verifier's);
  - `allocator`: the feature `library` (for a host program's `dlopen`).
- The tests that read Lean files (`fiat_shamir_prover`'s `src/lib.rs`: `Spec/Prover/Run.lean`; `lean_pcs_verifier`'s
  and `verifier`'s `tests/whir_table/main.rs`: `Spec/LeanPcs/Verifier.lean`, `Spec/Verifier/Parameters.lean`)
  read the repository's `formal/`, whose leanPCS Lean is derived from leanVM's.
- **leanPCS's WHIR shape** (2026-12-20): after level 0 the domain shrinks by 4 bits instead of 3 (level 1 at rate 1/8
  instead of 1/16), and every later level folds 5 variables instead of 4; level 0 is leanVM's (64 lanes, rate 1/2).
  `verifier`'s `whir.rs` gains `Ladder` and `WhirConfig::with_ladder` (`WhirConfig::new` is `with_ladder` on
  `LEANVM_LADDER`, its constants: leanVM's own WHIR and table are unchanged); `lean_pcs_verifier`'s `LADDER` is
  leanPCS's, which `config` and the `whir_table` search read; `WHIR_QUERIES` and `WHIR_FOLD_GRINDING` are the search's
  output at that shape, as are `Spec/LeanPcs/Verifier.lean`'s `queryTable` and `foldGrindingTable`, and its `ladder`
  reads leanPCS's own `ladderShape` (`initialReduction` 4, `subsequentFold` 5, pinned by `whir_table`; the proofs of
  `formal/Proofs/leanpcs` state this shape); `lean_pcs_prover`'s pinned proof digests are the new proofs' (commitments
  and claims unchanged). It makes the membership prover's deeper levels cheaper (Galaxy S21 about 17.5 to 14.5 s,
  modelled) for about 2% more Keccak-f to verify the openings in leanVM.
- **Added: `lean_pcs_prover`'s ignored test `every_n_proves_and_rejects`** (2026-12-21, from the review of the
  cleanup): every `n` of leanPCS's table at its rate (`REVIEW_LO..=REVIEW_HI`, by default `16..=30`; `n = 32` needs
  about 104 GB) proves, verifies, and rejects a wrong value.
- `prover/pcs/src/whir.rs`, `ntt/openings.rs` (mobile-benchmark, `docs/mobile/PHONES.md`): spans `Rebuild`, `Finish`,
  `Split rows`, `Merkle open` in level 0's opening. (The rebuild's padding lanes are skipped by the encode's
  `run_layers_skipping`, below.)
- `keccak256` (`src/lanes.rs`): on AArch64 the batched permutation runs three states, two in NEON and one in the integer
  registers (`Pair`): `Pair<Neon<false>, u64>` without SHA3, `Pair<Neon<true, 0>, u64>` with it (χ in `BCAX`;
  `Neon<true, 4>`, four of a row's χ lanes in `BIC`/`EOR`, is 10% slower on the Galaxy S25 and A56); upstream runs two
  in NEON. A batch's remainder is hashed as one zero-extended group, not one state at a time. Same digests;
  [`docs/mobile/PHONES.md`](../../docs/mobile/PHONES.md).
- `prover/pcs/src/ntt` (the commitments' encode on aarch64, `docs/mobile/PHONES.md`): the NEON product's reduction by
  PMULL2 and a `TBL` lookup (`kernels.rs`, `reduce_pair_tbl`, the default `NTT_RED=tbl` off macOS); the zero
  words ending a lane-major message's rows (`Plan::pad`) left out of the NEON sweeps (`run_layers_skipping`, the sweeps'
  `zero` mask); sweeps that fuse only layers whose blocks are all live when some rows are wanted (`layers.rs`,
  `live_radix`, every target); on aarch64, a lane-major gathered pass's and a rebuild's tasks one octet of lanes of a
  residue batch (`stage.rs`, `octet_tasks`), and software prefetch of their strided reads (`scratch.rs`, `prefetch`).
  The same codewords.
- Apple silicon is `target_vendor = "apple"` on aarch64, not only macOS (2026-12-22, for the iOS benchmark,
  `mobile/ios`): iOS gets macOS's NTT plan (`plan.rs`'s `L2_WORDS`, `LOG_SUBS_PER_WORKER`), reduction (`kernels.rs`,
  `shift`), `primitives::REBUILD_OVER_STORE`, and `parallel`'s core topology and QoS classes; `bench_harness`'s
  `peak_rss_bytes` reads `ru_maxrss` as bytes on every Apple target. Nothing changes off Apple targets. But on iOS
  (2026-12-22, `mobile/ios`): `L2_WORDS` is x86's `2^17` (`2^21`-word deep sub-blocks made the rebuild of a codeword
  kept as nothing take most of it, 1.7 GiB for the membership prover's `T`), and `encode_interleaved_with` holds one
  coset at a time, not four, when it keeps only the message (0.29 GiB less in `T`'s opening).
- `lean_pcs_prover::open_claim_parts` (2026-12-22): an opening from a commitment's oracle and its words lent back
  (the membership index's words in a file mapping).
- `lean_pcs_prover::commit_leading_lent` and `CommittedOracle::commitment` (2026-12-23): a commitment of words lent
  (π2's `W`, `Q` and setup in file mappings, `docs/prover.md`), its oracle opened by `open_claim_parts`; the
  same commitment (`commit_leading_at_rate` is it on owned words). `pcs::ntt::hold_one_coset` (re-exported by
  `lean_pcs_prover`): a process-wide switch to iOS's one coset at a time in `encode_interleaved_with` (off by
  default; the same codewords).
- **The openings' sweeps skip what the lanes' shapes say is zero** (2026-12-22, `mobile/ios`: Apple's kernels have no
  shared zero page, so a read of an untouched zero page maps a fresh one, which iOS counts against an app's limit):
  `pcs`'s `ProverData` keeps the shapes its commit was told (`ProverData::shapes`); `project_claims` takes them, and
  `stack_open::basis` (the projection's sweep and `equal_blocks`) and `whir_lanes::fold_lanes` read no block a shape
  says is zero (`LaneShape::allows_range`, tested by `allows_range_matches_allows`); `lean_pcs_prover` passes its
  commitment's shapes. The same proofs.
- **`pcs`'s test `rebuilt_rows_give_the_kept_codewords_proof`** (2026-12-22): 34 of its 43 lanes dense, not 11. With
  11 (16-word dense rows) the encode's plan at rates 3 and 4 had no gathered pass on a pool of 16 threads or fewer
  (`par_log` no more than the rate), so the commit told to keep nothing kept the codeword before its deep layers and the
  test failed on 8-core hosts (h1); 40-word rows make the lanes more than an L3 sub-block, so the plan rebuilds at
  every pool size. A test change: no code and no proof changes.
