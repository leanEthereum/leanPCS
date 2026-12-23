# formal/LeanPcs: leanPCS's Lean statements and proofs, from leanVM

Vendored from leanVM (<https://github.com/leanEthereum/leanVM>) commit `3f48028f8570e86aedb7bb8178b95a481dcbdb70`
(branch `lean-pcs-zk-for-free`, `formal/`), Copyright (c) 2026 leanEthereum, MIT OR Apache-2.0
([`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE)). The layout is leanVM's: `Spec/`, `Security/`,
`Proofs/{common,fast,lean_vm}/`, each its own Lake package. Its explanation is
[`docs/leanpcs/zk_for_free.tex`](../../docs/leanpcs/zk_for_free.tex).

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
  - `Pcs/Params/Table.lean`: `pcsCertTable` written by the Rust search
    (`cargo test --release -p lean_pcs_verifier --test whir_table write_lean_cert_table -- --ignored`, in
    `crates/upstream`); `pcsShapeOK` checks it in exact arithmetic at every shape.
  - Later leaves are `3 · 2^5 = 96` words, above the 64 of leanVM's cost calculus: `Pcs/Complete/CostProgram.lean`
    adds `RCosts W` (`VerifierProgram.Costs` with rows of `W` words), which `Complete/{Cost,CostRun,CostVerify}`
    use at 96, and `Sound/Calls.lean` counts the verifier's calls at widths of 96. Every bound of `Security/` is
    unchanged.
- No other proof is changed. Everything this is not about is absent as whole modules.

## Build

On a Linux machine with at least 48 GB of RAM (Lean `v4.36.0`, Mathlib `v4.36.0`; the dependencies are cloned by Lake):

```sh
cd formal/LeanPcs/Proofs/lean_vm
lake update && lake exe cache get      # once
LEAN_NUM_THREADS=8 systemd-run --scope -p MemoryMax=48G lake build LeanVM
```

Built on an AMD EPYC 9575F (2026-12-20, the new shape, a fresh directory): 10,069 jobs, 30 s wall, no error (35 modules
compiled, the others restored from Lake's artifact cache by their hashes); `LeanPcs.theorems_hold` depends on
`[propext, Classical.choice, Quot.sound]` only (`#guard_msgs` in the build). Before the shape, on an AMD EPYC 9355P:
10,069 jobs,
1 min 32 s wall, Mathlib from the cache.
Not part of the other `formal/` builds, which use the previous toolchain (leanerVM `mumbai`, Lean `v4.34.1`).
