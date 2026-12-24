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

The import closure (within leanVM's `formal/`) of the modules that state and prove leanPCS's end theorems: 529 `.lean`
files, 168,377 lines (`Spec` 29 files, `Security` 5, `Proofs/common` 34, `Proofs/fast` 4, `Proofs/lean_vm/LeanVM` 457,
of them `LeanVM/Pcs/**` 162). Nothing else of leanVM's `formal/` (its own end theorems, the guest, the ELF and
signature proofs, the CLI executables, the tests) is vendored.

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
- **leanPCS's own WHIR shape** (2026-12-20, as the Rust's, `crates/upstream/README.md`): after level 0 the domain
  shrinks by 4 bits instead of 3, and every later level folds 5 variables instead of 4. leanVM's own WHIR (`Whir.*`,
  its tables and proofs) is unchanged.
  - `Spec/Schemes/LeanPcsVerifier.lean`: `initialReduction`, `subsequentFold`, `levelsFrom` and `ladderShape`, which
    `ladder` reads instead of `Whir.ladderShape`; the new `queryTable` and `foldGrindingTable`.
  - `Pcs/Ladder.lean`: `LadderFacts` for two to six levels, later folds of 5, 1 to 5 variables left.
  - `Pcs/Params/Table.lean`: `pcsCertTable` written by the Rust search (`cargo test --release -p lean_pcs_verifier
    --test whir_table write_lean_cert_table -- --ignored`, in `crates/upstream`; its output path still names
    `formal/LeanPcs/Proofs/lean_vm/…`, to follow the move); `pcsShapeOK` checks it in exact arithmetic at every shape.
  - Later leaves are `3 · 2^5 = 96` words, above the 64 of leanVM's cost calculus: `Pcs/Complete/CostProgram.lean`
    adds `RCosts W` (`VerifierProgram.Costs` with rows of `W` words), which `Complete/{Cost,CostRun,CostVerify}`
    use at 96, and `Sound/Calls.lean` counts the verifier's calls at widths of 96. Every bound of `Security/` is
    unchanged.
- **The move to `formal/`'s root** (2026-12-23):
  `formal/LeanPcs/{Spec,Security,Proofs/common,Proofs/fast,Proofs/lean_vm}` moved to
  `formal/{Spec,Security,Proofs/common,Proofs/fast,Proofs/lean_vm}`, unchanged; with `srcDir = ".."` the module names
  are unchanged. The lakefiles' relative paths are unchanged (the packages keep their relative places).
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
  tail call and overflowed the stack at `2^26` entries (π2's honest prover evaluates its `2^28`-word `Q` at the
  out-of-domain point). The definitions are unchanged.
- No other proof is changed. Everything this is not about is absent as whole modules.

## Build

From the root package (`README.md`): `cd formal/Proofs/all && lake build LeanVM`, which builds the vendored closure
and checks `LeanPcs.theorems_hold`'s axioms (`#guard_msgs`). From scratch with Mathlib from its cache: 10,075 jobs.
Before the move (2026-12-20, `cd formal/LeanPcs/Proofs/lean_vm && lake build LeanVM`, on an AMD EPYC 9575F): 10,069
jobs, 30 s wall, Lake's artifact cache restoring all but 35 modules; on an AMD EPYC 9355P, 1 min 32 s wall.
