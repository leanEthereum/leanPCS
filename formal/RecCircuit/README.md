<!-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. -->

# RecCircuit: π2's circuit computes π1's recorded verifier

π2 (`crates/leanvm/rec`; `docs/leanvm/rec/SPEC-REC.md` §2.3, §2.4, §10, §12) proves that π1's recorded verifier
graph accepts. Its circuit is compiled from that graph (`crates/leanvm/rec/src/circuit/compile.rs`). This library
transcribes the compiler into Lean, checks the compiled circuit, and proves that a satisfied circuit's ports carry the
graph's outputs on the stream its witness's free bits encode. The compiler is generic; its instance is the deployed
π1-rec4's graph (`leanvm_rec::PI1` at the 128-signature reference): its wide draws (`Wide` nodes), D16v's trimmed last
rounds, and π1's three claims hashed in the circuit (`compile::hashed_claims`: none on the main line, `[0]` for
π1-rec3, `[0, 1, 2]` for π1-rec4), each claim's Keccak-256 a `ClaimHash` port.

**On the previous PCS.** This library states the leanVM line on PCS claim version 1 (leanVM `c445e3d5`'s WHIR at 128
bits, Keccak-256 trees, 32-byte roots, `keccak256(claim)` frame payloads), as deployed until 2026-12-18. The Rust now
commits, opens and claims with leanPCS (40-byte roots, SHAKE256-320 trees, `K320` payloads;
[`docs/leanvm/rec/LEANPCS.md`](../../docs/leanvm/rec/LEANPCS.md)), which `formal/` does not yet state. The circuit
`rec-circuit-keccak` compares is version 1's (four-limb root and claim-hash ports, each claim's Keccak-256); the
leanPCS circuit (`K320` payloads, five-limb ports, D16v's `k4` rows and fused XORs) is not transcribed.

## The end theorem (`RecCircuit/End.lean`), no hypotheses left

```lean
theorem Compiled.compile_sound_end (hc : compile (ofRG g rootsAt iv hashed) = .ok c) {pub : ℕ → List F192}
    {w : ℕ → K} (hw : c.circuit.toPiop.Satisfies pub (emb w)) : EndStatement g rootsAt iv hashed c w
```

- **Hypotheses.** `compile (ofRG g rootsAt iv hashed) = .ok c` says that the transcribed compiler ran on the recorded
  graph `g` (`RecGraph.Graph`), with π1's claims `hashed` hashed in the circuit (`ofRG`'s last argument, `[]` by
  default; π1-rec4's `[0, 1, 2]`), and the checker accepted its circuit. `hw` is π2's PIOP relation for that circuit,
  `RecPiop.Circuit.Satisfies`, on a witness of `K` words.
- **`EndStatement`.** On the public input `pubW w` and the stream `streamW r w` that the witness's free bits encode,
  with `V = rgVals g iv (pubW w) (streamW r w)` (`RecGraph.evalNodes` of `g` over Keccak-f[1600]):
  - the statement port carries the public input's four words as RecGraph reads them (`beWordAt`);
  - root `i`'s port carries the big-endian words of the stream's bytes `at + 24, at + 16, at + 8, at` (`at` its
    offset `c.rootsAt[i]`; only the roots an encoded claim names are ported, none for π1-rec4): the four limbs of the
    root's 32 bytes as the stream carries them, a PCS claim's root field;
  - the zero ports: the hashed claims' sections make theirs first (`c.claimZeros` of them, one per free element:
    `packed + limbs`); the `m`-th zero port after them carries `V`'s value of the `m`-th zero check whose image is not
    a constant (`zeroOrig c r (c.zeroIndex J - c.claimZeros)`), and every other zero check is 0
    (`compile_sound_zero_end`, `compile_sound_zero_const`);
  - **the claims π2's verifier rebuilds from the ports** (`Circuit.callInputs`, `spec.rs`'s
    `Circuit::call_inputs`) are `g`'s encoded claims (`encodedCalls g hashed`: those not hashed, in call order) in
    RecGraph's semantics, call by call and word by word, as a claim holds them (`pcsWord`, the identity on the EIP's
    PCS claims): every word byte for byte, a setup root (a constant word 0), a stream root and pairs' coordinates
    included (`compile_sound_callInputs`, `compile_sound_calls`). Constant call words are kept as they are;
  - **the hashed claims** (`ClaimHash.lean`): `c.circuit.hashed = hashed.filter (· < g.calls.length)`
    (`compile_hashed`), and if every zero port carries zeros (as π2's verifier reads them), port `claimHash j`
    carries the four statement-order words (limb `l` the big-endian word of bytes `8l .. 8l + 8`) of
    `keccak256 (claimEncoding S V (g.calls[c.circuit.hashed[j]]))` over Keccak-f[1600] (`claimHash_port`), where
    `claimEncoding` is the EIP draft's PCS-claim encoding of the graph's call words in RecGraph's semantics: `[1, n]`
    (`n` = the words less 3), the root's 32 bytes, then each later word's element bytes `8 .. 32`
    (`claimEncoding_eq`).
- **Element ports.** `compile_sound_element_end`: element `e`'s port carries `V`'s value of any original node the
  expansion maps to the calls' `e`-th element node.
- **The Keccak VM's π1-rec4.** `RecGraphKeccak.pi1rec4K_end` (`formal/RecGraphKeccak/RecGraphKeccak/Circuit.lean`,
  built as the module `RecGraphKeccak.Circuit`) is the end theorem at `RecGraphKeccak.Emitted.graph` with its three
  claims hashed (`hashedK4 = [0, 1, 2]`); `pi1rec4K_claimHashes`: no claim encoded, and the three `claimHash` ports carry
  the Keccak-256s of the encodings of the graph's three claims, given the zero ports zero. That the compiler accepts this graph is a run, not a proof.
  `rec-circuit-keccak` checks that the Rust's graph file is `RecGraphKeccak.Emitted.graph`, field by field. It then
  runs `compile` on that very term, in compiled code, and prints a circuit identical to the Rust's.

### How it is proved

- **The circuit computes its expanded graph** (`Sound.lean`). `compile_sound`: every port carries `portMeaning`, the
  values of the expanded graph under `Graph.eval`, a transcription of `eval.rs`. This goes through the layers below.
- **This library's semantics is RecGraph's** (`Agree.lean`). `agree`: on an accepted circuit, every live node of the
  expanded graph has the same value in both semantics. The proof goes node by node (`step_corr`), including the
  `UInt64` word folds (`beWordAt`/`beWord` against `beNat`).
- **The expansion keeps RecGraph's meaning** (`ExpandProof.lean`).
  - `expandSound` proves `ExpandSound`: at every original node, the expanded graph's element at the node's image is
    the original graph's.
  - `Expand.lean` replays the graph on RecGraph's recorder (`RecGraph.RecState`, the Rust's `Sym`), starting from
    `RecState.start`. The proof is an induction over the original nodes (`expandList_inv`).
  - Its invariant (`EInv`) holds four things: `RecInv`; no kernel; the seed at node 0; and each replayed node's image
    denotes the node's element (`Rel`). A state node's image also has the node's value.
  - Each node uses RecGraph's recorder lemmas: `add_val` and `mul_val` (constant folding, `x + 0`, `x · 1`, `x · 0`,
    `x + x`), plus `bits_val`, `new_val` (hash-consing) and `constant_val`.
  - The ring weight uses `WeightSim.lean` (a helper's proof). `weightSym_sim`: `weight_at` on symbols simulates it
    on `E`. `weightAt_eq_tower`: on `E` it is `Flock.towerWeightAt`.
- **The calls** (`Calls.lean`).
  - The calls check (`callsOk`) ties π2's call words to π1's.
  - `pair_val`: a pair's coordinate is `pair_point`'s, on the expanded graph's values (`y_1 = z·z + z`,
    `y_0 = z + β_1 y_1`, `β_1 = UniStatement.cantorBeta1`).
  - The byte lemmas cover the rest: a root port's limbs rebuild the root's 32 bytes (`root_bytes`), and an element port's
    limbs rebuild the element (`limbsE_limbsL`).

### The checks the expansion and the calls need (`Expand.lean`, `Check.lean`)

- **`Graph.typed`, on the original graph, before the expansion:**
  - node 0 is the seed, which π1's recorder makes first;
  - every node reads only earlier nodes;
  - a hash, a challenge and a narrow challenge read a state (the seed or a hash);
  - a sum, a product, a bit field and a ring weight read elements;
  - a ring weight's kernel has `2n + 6` operands, so its map has `towerStages = 6` stages;
  - the checks and the calls name nodes.

  Without the state typing, a dropped `x + 0` could hand a hash a state where the graph has an element.
- **`callsOk`:** π2's call words against π1's, word by word:
  - a constant's bytes, word 0 (a setup root's hash) included, as they are;
  - a stream word (word 0 only) is a root port at its offset;
  - a node word (never word 0) is a live constant, an element port's node, or a pair's coordinate of an element
    port's challenge.
- **`zeroConstOk`:** a zero check folded to a constant is 0.

The Rust compiler asserts the same typing (`assert_typed` in `compile.rs`, with tests in `tests/compile_rejects.rs`).

## The layers

| file | what |
|---|---|
| `Spec` | `spec.rs`: positions, regions, blocks, formulas, `σ`, `κ`, ports; `Satisfied` (pull = push, holes excluded) |
| `Graph` | the recorded graph's nodes (RecGraph's constructors) and `Graph.eval`, a transcription of `eval.rs` |
| `Layout`, `Templates`, `Expand`, `Compile` | `layout.rs`, `keccak.rs`, `keccak16.rs`, `units.rs`, `compile.rs`, as Lean code that also records traces |
| `Check` | the checker; `compile` = `compileRaw` + checks |
| `Sat` | the dataflow facts: every placement of a value carries one word (`val_holds`); a gate's value is its formula plus `κ` (`gate_val`) |
| `PolySem` | the formulas' semantics (`build_eval`: a `PolyBuilder`'s polynomial is its sum of terms, XOR cancellation in characteristic 2; `chiB_eval`) |
| `KeccakMath` | `d16_keccakF`: D16v's relations give `keccakF` on the lanes of the last round's planes made (`D16Rel L`: the last round's χ rows of planes `y < L`); `keccak256_bits_multi`: Keccak-256 of any length is the bit-level sponge |
| `Gates` | constants; free bits (`b = b²` in the field `K`, so a bit); copies; XORs; `keccak_rel`, `keccak_out`: a checked Keccak-f instance is Keccak-f[1600] on bits |
| `Sponge` | `sponge_digest`, `sponge_out`: a checked sponge is Keccak-256's sponge on its message, any number of blocks, `pad10*1`, its output the last state's first `64 · lanes` bits (every block but the last a whole permutation) |
| `Pack` | `pack_val`: Horner by 15-bit windows is `Σ_e b_e x^e` |
| `Words` | packings of bits are words; bytes' bits; decoded bytes |
| `Decode` | `checked_of_compile`, `Graph.eval_step`; the free bits are the decoded stream's and public input's bits |
| `Nodes` | `node_inv`: by induction over the expanded graph, every live element node's limbs, every live hash's digest and (read by a wide challenge) rate carry its value (`keccakState_rate_bits`) |
| `Ports` | `ports_carry` |
| `Piop` | `Circuit.toPiop`; `satisfied_of_piop`, `satisfied_of_flow`: RecPiop's relation gives `Satisfied` |
| `Sound` | `compile_sound`: the ports carry the expanded graph's values |
| `Agree` | `step_corr`, `agree`: this library's graph semantics is RecGraph's on every live expanded node |
| `SoundRG` | the ports against `RecGraph.evalNodes`, given `ExpandSound` |
| `WeightSim` | `weightAt_eq_tower`, `weightSym_sim`: the ring switch's weight on `E` and on the recorder's symbols |
| `ExpandProof` | `expandSound`: the expansion keeps RecGraph's elements, on every accepted graph |
| `Calls` | `Circuit.callInputs` (π2's rebuild of π1's claims), `encodedCalls`, `pair_val`, `compile_sound_calls`, `compile_sound_callInputs` |
| `ClaimHash` | `claimEncoding`; a free element's bits are its limbs' (`free_bit_val`, from its zero port); a message bit means its encoding's (`mbit_val`, `word_means`, `aux_means`); `claimHash_port`, `compile_hashed` |
| `End` | `EndStatement`, `compile_sound_end` |
| `Complete` | **completeness**: the honest witness (`word`: the words in value order, `layout.rs`'s; `witness`: each position's pulled value's word) satisfies the circuit (`witness_satisfied`) and RecPiop's copy constraints (`witness_copy`) and encodes the public input and the stream (`pubW_witness`, `streamW_witness`), for every public input and stream of the graph's length (a hashed claim's free bits `Given.bit`: the bits of an earlier value's word); `zero_port_sat` (a graph zero port's limbs on any satisfying witness), `claim_zero_port_witness` (the hashed claims' zero ports are zero on the honest witness) |

### The completeness checks (`Check.lean`: `completeSlots`, `completeValues`, `completeGiven`, `completeCover`)

Soundness reads the layout one way (a placed position is on its value's chain); the honest witness needs the other:

- every non-port position pulls the value of the chain it is on (`pullArr`) or none; a forward (`κ = 0`) passes its
  pull on; a slot that produces a value pushes to a position pulling it, and reads only values produced before its own
  or given (a free value, a free bit); a free bit's slot is `b = b²` reading itself; a dead slot (no value) is a
  self-loop with `κ = 0` reading nothing pulled (`layout.rs`'s "dead slot … does not push 0", here for every witness);
- a free value's word is its first placement's; every free bit (stream, public input) and every never-hashed read's
  limb is given (`givenArr`);
- every byte of the stream is hashed (its eight free bits) or in a never-hashed 24-byte read.

The real run accepts them at both IVs `rec-view-check` uses (the compiler with the checker about 10 minutes and 3.2 GB
per IV).

### What is generic and what is instantiated

- **Generic:**
  - the dataflow lemmas;
  - the Keccak-f relations ⇒ `keccakF`;
  - the sponge for any message length;
  - packing for any bit list;
  - the `E` units;
  - the node induction;
  - the end theorems, for every graph the compiler accepts.
- **Instantiated by the checker:** a check verifies each template's geometry on the actual circuit. That covers which
  values sit at which cells, which formula sits at each producing slot, and `κ`. Each check runs in compiled code and
  the theorems use it only through its lemma. The checker accepts π1-rec4's graph.

## How the compiler is trusted

- **Transcription.** The compiler is transcribed step by step, in the Rust's order, and compared with the Rust
  (`RecCircuitTest/Main.lean`, `crates/leanvm/rec/tests/lean_circuit_keccak.rs`). The comparison covers the shape, the
  region list, the formula tables, the blocks, the ports (the claims' hashes among them), the encoded calls, the hashed
  claims, the narrow elements, `κ`, and an FNV-1a hash of `σ` over all 2^24 positions. It runs on the Keccak VM's
  π1-rec4 graph at the 128-signature reference (10,840 nodes, 16,125 expanded; 15 regions, 30 blocks, 99 ports: 93
  zero, 2 padding, the statement and 3 claim hashes; no call encoded, no root ported; 22,034 `κ`; 123 Keccak-f, 245
  last-round planes unmade), every comparison identical: `rec-circuit-diff` (the checked compiler, about 14 minutes on one
  core; `--raw`, the transcription alone, about a minute) and `rec-circuit-keccak` on `RecGraphKeccak.Emitted.graph`
  (the very term `pi1rec4K_end` is about) both print the Rust's circuit.
- **The block padding** (`padCounts`, `layout.rs::pad_counts`) looks ahead: a region's next step is the digit count
  `j > k` with the most rows saved per added digit and role, so it passes over counts that save nothing (a carry:
  724,992 rows pad to 786,432 at both 2 and 3 digits). `RecCircuitTest/PadCounts.lean` compares `padCounts` with the
  Rust on 202 cases (`crates/leanvm/rec/tests/lean_pad_counts.rs`), 33 of them where the look-ahead differs from a
  one-digit greedy.
- **Checker.** The checker adds no constraint and changes no circuit: a failing check makes `compile` reject the
  graph. It also refuses what the Rust would compile wrongly or not at all: a claim of fewer than 3 words or more than
  258, hashed claims out of order, a wide challenge's hash without its rate, a circuit past `2^24` positions
  (`FIT_LOG_N`).
- **What is proved.** The theorems are about the Lean compiler's circuits. That the Rust builds the same circuit is
  established by the comparison, not by proof.
- **Not transcribed:** the witness and the dead slots' check, which concern the honest prover only.

## Run

```sh
cd formal/EndToEnd
systemd-run --scope -p MemoryMax=10G lake build RecCircuit rec-circuit-diff rec-circuit-keccak
LEAN_CIRCUIT_OUT=out cargo test --release -p leanvm_rec --test lean_circuit_keccak -- --ignored --nocapture
.lake/build/bin/rec-circuit-keccak out/keccak_pi1_rec4.graph > k.emitted.circuit && diff out/keccak_pi1_rec4.circuit k.emitted.circuit
.lake/build/bin/rec-circuit-diff out/keccak_pi1_rec4.graph > k.lean.circuit && diff out/keccak_pi1_rec4.circuit k.lean.circuit
.lake/build/bin/rec-circuit-diff out/keccak_pi1_rec4.graph --raw   # the transcription alone, about a minute
lake env lean ../RecCircuit/RecCircuitTest/PadCounts.lean    # padCounts against pad_counts
```

## Findings about `compile.rs`

Neither occurs in π1-rec3's graph. The Lean compiler rejects both; the Rust compiled each into an unsound circuit and
now rejects them too (`compile.rs`, `tests/compile_rejects.rs`), as well as empty hashed reads.

1. **A never-hashed read shorter than 24 bytes.** `compile.rs` makes all three of its limbs free values. The graph
   gives a 16-byte read's `c2`, and an integer's `c1` and `c2`, the value 0; in the circuit they are unconstrained. A
   port fed by such a read could carry any value. π1-rec3's five never-hashed reads are 24-byte scalars.
2. **A bit field of a read wider than 8 bytes.** The circuit's field can take bits past the low limb, which
   `E::bits` would never return (the Rust's evaluation asserts an integer scalar).

The Lean compiler also asserts a few things the Rust takes for granted:

- a hashed read is not empty;
- a region registered twice agrees with itself (a `debug_assert` in the Rust);
- `regionOf` takes the first covering block, as RecPiop does, where the Rust's `row_regions` takes the last. The two
  agree on disjoint blocks, which `check_shape` requires.

## D8t's Keccak-f and sponge (`RecCircuit/D8t.lean`, `D8Build.lean`, `D8Check.lean`, `D8Sponge.lean`; night branch)

D8t (`crates/leanvm/rec/src/circuit/keccak8.rs`, `docs/night/rd8t.md`) in the same three layers as D16v, for rows of 8:

- **The rows' constraints** (`D8t.lean`): `D8Rel`, the formulas (`D8.thetaRoles`, `chiRoles`, `dRoles`, evaluated) and the
  wiring the copy argument gives; `d8_keccakF` (constraints give Keccak-f), `d8_complete`, `d8t_correct` (iff),
  `bIn_of_scatter`, `d8_positions_full/_digest`.
- **The builder** (`D8Build.lean`): `permute8` is `D8::permute` and `keccak256Lanes8` the sponge over it, in the builder's
  monad (`Layout`'s `Keccak8T`, `keccaks8`).
- **The checker and its soundness** (`D8Check.lean`, `D8Sponge.lean`): `keccakOk8`, `spongeOk8`; `keccak_rel8` derives
  `D8Rel` (every field, the wiring included) from the gates read in the final view; `keccak_out8`, `sponge_out8`,
  `sponge_digest8`, `sponges_sound8`: a checked sponge over D8t computes Keccak-256 bit by bit.
- **Run**: `lake env lean --run ../RecCircuit/RecCircuitTest/D8Run.lean` (from `formal/EndToEnd`) runs the builder and
  `finish` (the invariants), the checks, the counts (122,880 / 121,344 positions) and a tampered trace; with `dump N
  LANES` it prints a sponge's circuit, which equals `crates/leanvm/rec/tests/lean_d8_circuit.rs`'s Rust circuit byte
  for byte (σ's hash included) at 256, 1096 and 2304 message bits.

## The compiler in rows of 8 (the interface `RecCompose` can consume)

`Recorded` has a field `logWidth : ℕ := 4` and `ofRG g rootsAt iv hashed (logWidth := 4)`; `compile` and `compileRaw` run the
transcription at `r.logWidth` (3: D8t, rows of 8; 4: D16v, rows of 16; any other value is rejected). D8t's compile
differs from D16v's in: `initD8` for `initD16`; the sponge over `permute8`; the packer's windows of 7 bits and a top
window of 3 (`pack-top3`, `winTop`: `Ctx.win`, `Ctx.tb`); `E` units without the forwarded regions (nine roles do not fit),
the slot operand's limbs copied by `Arith`'s own `copy` units (`St.arithCopy`) and ended at an ended unit (`arithOk`
accepts a limb or a `copy` unit's copy of it: `Ctx.limbSame`). Ports, bits, copies and XOR units are width-generic.

**What is exported** (all axioms standard; the statements are those of D16v with the circuit's width a parameter):

```lean
-- the recorded input and the compiler, width a parameter (default 4: every existing statement is the D16v one)
def ofRG (g : RecGraph.Graph) (rootsAt : List ℕ) (iv : List UInt8) (hashed : List ℕ := []) (logWidth : ℕ := 4) : Recorded
theorem Compiled.checked_of_compile {r : Recorded} {c : Compiled} (h : compile r = .ok c) : c.Checked r
-- `Checked.sizes` now reads: c.circuit.logWidth = r.logWidth ∧ (r.logWidth = 3 ∨ r.logWidth = 4) ∧ c.circuit.logWidth ≤ c.circuit.logN
-- (it said `c.circuit.logWidth = 4`); `Checked` has the new field `keccak8` and `sponge` is `spongeOk ∨ spongeOk8`.
theorem Compiled.compile_sound_end {lw : ℕ} (hc : compile (ofRG g rootsAt iv hashed lw) = .ok c) {pub : ℕ → List F192}
    {w : ℕ → K} (hw : c.circuit.toPiop.Satisfies pub (emb w)) : EndStatement g rootsAt iv hashed c w lw
-- also generic in `lw`: compile_sound_{element,element_end,zero,zero_rg,zero_end,zero_const,statement,root,calls,callInputs},
-- claimHash_port, compile_hashed, expandSound, EndStatement (its last argument `lw := 4`)
```

Where `RecCompose` reads width 4 (`viewOf_logW`, `Facts.logW`, `cc_logRow`, `bits_rho`, ...), it needs `c.circuit.logWidth =
r.logWidth` (`Checked.sizes`) and `r.logWidth = 3`: π2's PIOP then has 8 fold values (`logW = 3`). `RecCompose` and
`RecGraphKeccak` build unchanged at the default width (checked).

**Run**: `lake build rec-circuit-d8 && .lake/build/bin/rec-circuit-d8 3` (from `formal/EndToEnd`) compiles and checks
`RecGraphKeccak.Emitted.graph` (π1-rec4, its three claims hashed) in rows of 8; `... 4` is D16v. Measured (AMD EPYC
9575F, 2026-12-19, every check
passing, π2v8: the `one` region and packed constants): rows of 16 12 min 55 s (10,617,048 values, 15 regions, 30 blocks, `log_n`
24); rows of 8 16 min 42 s (14,435,961 values, 13 regions, 22 blocks, `log_n` 24: it fits `2^24`).

**Caveat**: the Lean compiler states version 1 (four-limb ports, Keccak-256 payloads); D8t's version here is that
compiler with the D8t gadgets, not the deployed leanPCS circuit (`k4` rows, fused XORs, five-limb ports, `K320`), so its
circuit is not byte-compared with the Rust's (the Keccak-256 sponge over D8t is: `lean_d8_circuit.rs`).

## π2v8: D8t without a setup constant (ι from cell 7, the `one` region, `Poly.constant`)

`docs/night/rgas2.md`: no `κ`; D8t's circuit is constant-free in the setup's sense. In Lean (`D8Roles`, `D8t`, `D8Build`,
`D8Check`, `Check`, `Spec`, `Piop`):

- **`Poly` has a constant term** (`Poly.constant : K := 0`; `Poly.eval` starts from it, `Rust`'s `Poly::eval`). The `one`
  region's every role is `onePoly = ⟨[], [], 1⟩` (`Builder.onePoly`), D8t's only nonzero constant. The PIOP side reads a
  formula's constant as part of `κ`: `Circuit.toPiop.kappa i = κ_i + (formulaAt i).constant` (`RecPiop.Poly2` has no constant
  term; `toPiop_push` is proved with it). **In rows of 16 nothing changes**: `Checked.constFree` (a new check: no region
  has a constant when `logWidth = 4`) gives `toPiop_kappa_of_constFree` (`κ` is the circuit's). Two proofs in `RecCompose`
  needed it and were patched (`Valid.lean` `kappa_expr`: a nonzero constant is an expression slot; `Real.lean`
  `pi2SetupColumns_of_real`: constant-free at width 4); `RecCompose` and `RecGraphKeccak` build.
- **The gadget**: Χ role 0 is `chiIota = χ_0 + c_7`; cell 7 pulls a one (the `one` region's slot, `Builder.fresh 1` in rows
  of 8: `oneRow`, `reserveOnes`, `closeOnes`) where `RC_j[z]` is set at plane 0, else the row's own role-6 push (0).
  `D8Rel` has `iota7 : X j y z 7 = if y = 0 then rcBit j z else 0` and `chi` adds `X j y z 7` at `x = 0`; `d8_keccakF`,
  `d8_complete`, `d8t_correct`, `keccak_rel8` (from the gates: the `one` slot's gate is `onePoly`, the spare's `sparePoly`),
  `keccak_out8`, `sponge_*8` are re-proved for it (axioms standard). `constOk v 1` accepts a `one` slot.
- **Run and vector**: `D8Run` (the builder, `finish`, the checks) and `lean_d8_circuit.rs` (`C<hex>` after a formula whose
  constant is nonzero, `sponge.close_fused`): the Lean circuit is byte-equal to the Rust's for sponges of 256, 1096 and 2304
  bits.
- **`K` constants from ones** (`compile::konst`): in rows of 8 `Compile.konst` makes a constant `c ∉ {0, 1}` as the packing of
  ones at its set bits (`Check.packedOnes`; `nodeOk`'s `.const` accepts it; `Nodes.packedOnes_word`: it is the word
  `F64.ofU64 c`). `compile` closes the `one` region (`closeOnes`) before `finish`.
- **Not done**: the Lean compiler is version 1 (see the caveat above: four-limb ports, Keccak-256 payloads, no `k4`/fused
  XOR rows, no shared `K320`), so the whole circuit is not byte-compared with the Rust's; only the Keccak-256 sponge is.
