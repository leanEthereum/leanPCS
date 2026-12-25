# The files vendored from leanVM: leanPCS's Lean statements and proofs

Vendored from leanVM (<https://github.com/leanEthereum/leanVM>) commit `3f48028f8570e86aedb7bb8178b95a481dcbdb70`
(branch `lean-pcs-zk-for-free`, `formal/`), Copyright (c) 2026 leanEthereum, MIT OR Apache-2.0
([`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE), leanVM's, for these files). The layout is leanVM's:
`Spec/`, `Security/`, `Proofs/{common,fast,lean_vm}/`, each its own Lake package, and `formal/` is built on it
([`README.md`](README.md)). Its explanation is [`docs/leanpcs/zk_for_free.tex`](../docs/leanpcs/zk_for_free.tex).

The vendored files: `Spec/{Field,Keccak,LeanIsa,LeanVm}.lean`, `Spec/{Verifier,Prover,Schemes}/`,
`Security/{Probability,LeanPcs,CostMachine,LeanVmSoundness,LeanVmCompleteness}.lean`, `Proofs/common/`, `Proofs/fast/`,
`Proofs/lean_vm/`, and the packages' `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`. Every other file of
`Spec/`, `Security/` and `Proofs/` is this repository's.

## What is here

The import closure (within leanVM's `formal/`) of the modules that state and prove leanPCS's end theorems, after the
four splits below: 391 `.lean` files, 118,994 lines (`Spec` 29 files, `Security` 5, `Proofs/common` 32, `Proofs/fast`
4, `Proofs/lean_vm` 321, of them `LeanVM/Pcs/**` 162). Nothing else of leanVM's `formal/` (its own end theorems
and their arithmetization, the leanISA instance and its tables, the guest, the ELF and signature proofs, the CLI
executables, the tests) is vendored.

The vendored files keep upstream's comments, which also cite what is not vendored: leanVM's `doc/leanvm/`, `Spec/Data/`,
`Security.Theorems`, `LeanVM.theorems_hold`, `GuestKnowledgeSoundness`, `lake exe leanvm-prove`, `Proofs/lean_sig_asm`,
`Common/Fast/`, `tools/fast-check.sh` (this repository's check is `tools/fast_check.py`),
`LeanVM/Protocol/Extraction/Fast/` and the schemes' and LeanDA's facts of `Proofs/common`. `Proofs/fast/Fast/Copy.lean`
describes upstream's rewrite of the copies' products and powers in `E` to `LeanVM.Fast.mulE`, `powE`
(`Common/Fast/Arith.lean`, not vendored): here `rewriteArith` finds no `mulE` and returns its input, and `E`'s fast
product comes from `Proofs/all/Test/Fast/Field.lean`'s `@[csimp]` lemmas instead.
`Security/LeanVmSoundness.lean` and `LeanVmCompleteness.lean` state leanVM's own end theorems, which are not proved
here. The test that reads `Spec/Verifier/Parameters.lean` by path reads the copy in `crates/upstream/formal/`.

- **Statements**: `Security/LeanPcs.lean`: the structure `Security.LeanPcsTheorems extractor simulator`, with the four
  fields `extraction` (the commitment binds the words the extractor reads), `completeness`, `zkCompleteness`
  (the zero-knowledge layout's honest opening is made and accepted) and `zeroKnowledge` (commitment and opening
  simulated from the data's size, the point and the claim's value).
- **End theorem**: `LeanPcs.theorems_hold : Security.LeanPcsTheorems LeanPcs.pcsExtractor LeanPcs.Zk.zkSimulator`,
  in `Proofs/lean_vm/LeanVM.lean`, from `LeanPcs.extraction_holds` (`LeanVM/Pcs/Sound/Main.lean`),
  `LeanPcs.Complete.completeness_holds` (`Pcs/Complete/Theorem.lean`), `zkCompleteness_holds`
  (`Pcs/Complete/ZkTheorem.lean`) and `LeanPcs.Zk.zeroKnowledge_holds` (`Pcs/Zk/Main.lean`). A `#guard_msgs` pins its
  axioms to `propext`, `Classical.choice`, `Quot.sound`.

## Changes against upstream

- `Proofs/lean_vm/LeanVM.lean` keeps only `LeanPcs.theorems_hold` (upstream's also states leanVM's own end theorems).
- `Proofs/lean_vm/lakefile.toml` drops the `Literals` and `Elaborators` libraries, the tests and every `lean_exe`.
- `lake-manifest.json` of `Proofs/lean_vm` is as `lake update` rewrote it (the order of two path packages).
- **leanPCS's own WHIR shape** (as the Rust's, `crates/upstream/README.md`): after level 0 the domain
  shrinks by 4 bits instead of 3, and every later level folds 5 variables instead of 4. leanVM's own WHIR (`Whir.*`,
  its tables and proofs) is unchanged.
  - `Spec/Schemes/LeanPcsVerifier.lean`: `initialReduction`, `subsequentFold`, `levelsFrom` and `ladderShape`, which
    `ladder` reads instead of `Whir.ladderShape`; the new `queryTable` and `foldGrindingTable`.
  - `Pcs/Ladder.lean`: `LadderFacts` for two to six levels, later folds of 5, 1 to 5 variables left.
  - `Pcs/Params/Table.lean`: `pcsCertTable` written by the Rust search (`cargo test --release -p lean_pcs_verifier
    --test whir_table write_lean_cert_table -- --ignored`, in `crates/upstream`); `pcsShapeOK` checks it in exact
    arithmetic at every shape.
  - Later leaves are `3 · 2^5 = 96` words, above the 64 of leanVM's cost calculus: `Pcs/Complete/CostProgram.lean`
    adds `RCosts W` (`VerifierProgram.Costs` with rows of `W` words), which `Complete/{Cost,CostRun,CostVerify}`
    use at 96, and `Sound/Calls.lean` counts the verifier's calls at widths of 96. Every bound of `Security/` is
    unchanged.
- **The lakefiles**, for this repository's packages beside the vendored ones:
  - `Spec/lakefile.toml`: the `Spec` library's globs drop the leanVM modules that are not vendored (`Spec.Aggregate`,
    `Spec.Data.+`, `Spec.Guest.+`) and add this repository's (`Spec.Bytes`, `Spec.Chacha`, `Spec.Recursion`,
    `Spec.{Frame,Evm,Membership,KeccakVm,Pi1,Pi2}.+`).
  - `Security/lakefile.toml`: the `Security` library's globs drop the modules not vendored (`Security.Guest*`,
    `Security.Theorems`, `Security.Corollaries`) and add this repository's (`Security.{Frame,Membership,Pi1,Recursion,
    Contracts,EipTheorems}`).
  - `Proofs/common/lakefile.toml`: `globs = ["Common.+"]` for the `Common` library, which has no root module, so that
    `lake build Common` builds it.
  - The packages are built from the root package `Proofs/all` (`README.md`), whose `packagesDir` is `formal/.packages`;
    the vendored packages' own manifests are kept, unused.
- `Spec/Verifier/Multilinear.lean`: `foldPairsTR`, `foldPairs` with an accumulator, and the `@[csimp]` theorem
  `foldPairs_eq_foldPairsTR`, so that the compiled `multilinearEval` folds in a loop: `foldPairs`' recursion is not a
  tail call and overflows the stack at `2^26` entries (π2's honest prover evaluates its `2^28`-word `Q` at the
  out-of-domain point). The definitions are unchanged.
- **leanPCS's closure without leanVM's own end-to-end proof**: upstream, five lemma groups that leanPCS's proofs read
  sit in modules of leanVM's own end theorems (the leanISA instance, its tables' kernel checks, the Keccak cells), which
  bring 142 modules and their ~80 s chain (`Semantics.KeccakCells`, `Arithmetization.Tables.Keccak`,
  `Protocol.LeanIsa.Opcode`) into the closure, at the head of the build's critical path. Here the groups are in four
  modules of their own, unchanged (names, statements, proofs), and those 142 modules are not vendored:
  - `Prover/WeightTable.lean`: the weight table of the stack claims (`Enc.toList_basisTableA`) and the opening
    (`openingFast_eq`, `corr_openingFast`), from `Prover/Assemble.lean`; read by `Pcs/Complete/Levels.lean`,
    `Pcs/Zk/Alg/Lines.lean`, `Pcs/Zk/FirstMessage.lean` instead of `Prover.Assemble`.
  - `Protocol/EndToEnd/Front/RingWeight.lean`: the Frobenius of `E` (`ring_frob_add`, `ring_frob_sum`, `bitE_frob`,
    `eqAt_frob`), `ringWeight_eq_sum` and `eqEval_boolPoint_eqAt`, from `Front/RingFidelity.lean`.
  - `Protocol/Rpm/CostBase.lean`: `hashBlocks`, `Short`, `hashBlocks_le_of_short`, `isWeightBound_of_isTotalQueryBound`,
    the short queries (`allQ_queryF`, `allQ_queryH`, `allQ_queryH₀`, `allQ_pure`, `flatMap_kBytes_length`,
    `pair_length`), the sponge's (`allQ_duplex`, `allQ_absorb`, `allQ_squeeze`, `allQ_absorbNonce`) and the grinding
    search's (`allQ_searchM`, `allQ_findNonceBelow`), from `Protocol/Rpm/Cost.lean`, and `hashBlocks_eq` from
    `Protocol/LeanVMRpm.lean`; read by `Pcs/Complete/{Cost,CostCalls,ExpTools}.lean` instead of `Rpm.Cost`, and by
    `Protocol/Rpm/Generic.lean`, which imports `Rpm.{CostBase,Discipline,Game,KitTransfer}`, `Errors` and
    `ToVCVio.Rom.Potential` instead of `LeanVMRpm`.
  - `Protocol/EndToEnd/Sound/Transport.lean`: the histories of reads and the transport past a prefix without
    commitments (`reachable_of_after_reads` to `boundary_drop`), `wordE`, `kNat`, `limb_wordE`, `kNat_ofBits`, from
    `Protocol/EndToEnd/Sound/Statements.lean`; read by `Pcs/Sound/AnyProgram.lean` instead of `Sound.Statements`.
  - Not vendored, outside the closure: the whole of `LeanVM/Arithmetization/` (32 modules), `LeanVM/Protocol/LeanIsa*`
    (7), `LeanVM/Protocol/Spine/` (3), 52 of `LeanVM/Protocol/EndToEnd/` (leanVM's end-to-end completeness and
    soundness), 15 of `Protocol/ToArkLib/` and 8 of `Protocol/ToCompPoly/` (the bus's grand product, the sumchecks,
    the stacking), `Prover/{Assemble,Witness}`, `Semantics/{KeccakBytes,KeccakCells}`, `Protocol/{LeanVM,LeanVMRpm,
    Rpm/Cost,TableSumcheck,Stack,Bus,BusSecurity,Fingerprint,FixedColumns,PublicInput}` and 9 others, and
    `Common/{ByteArray,Log2Ceil}`: 142 modules, 50,316 lines.
- No other proof is changed. Everything this is not about is absent as whole modules.

## Build

From the root package (`README.md`): `cd formal/Proofs/all && lake build LeanVM`, which builds the vendored closure
and checks `LeanPcs.theorems_hold`'s axioms (`#guard_msgs`). From scratch with Mathlib from its cache: 9,684 jobs.
