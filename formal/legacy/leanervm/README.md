# formal/leanervm: the part of leanerVM this repository's Lean proofs use

Vendored from leanerVM (<https://github.com/Verified-zkEVM/leanerVM>), branch `mumbai`, commit
`6175f1a07f0dc33bd3d640de0063d1006143ee91`, Copyright (c) 2026 leanEthereum, licensed MIT OR Apache-2.0
([`LICENSE-MIT`](LICENSE-MIT), [`LICENSE-APACHE`](LICENSE-APACHE)). This directory replaces the external checkout
(`/root/pcs-quotient-fv/leanervm`, linked at `formal/leanervm`) that `formal/`'s projects used to build against: nothing
of leanerVM is fetched or linked any more.

## What is here

The import closure, within leanerVM, of the modules `formal/` imports: 377 `.lean` files, in the three leanerVM projects
they came from, kept at their original paths so that module names are unchanged.

| Directory | leanerVM project | Modules | Files |
| --- | --- | --- | --- |
| `Statement/` | `Statement/` (the statement of leanerVM's results: Keccak, the random-permutation model, the field, the leanVM verifier and prover definitions, the guest's generated data) | `Statement.*` | 59 |
| `common/` | `common/` (the random-permutation model's indifferentiability and the ROM-to-RPM transfers) | `Common.*` | 40 |
| `lean_vm/` | `lean_vm/` (leanVM's verifier, its WHIR and the end-to-end soundness and completeness proofs) | `LeanVM.*` | 278 |

They form one Lake package, `leanervm` ([`lakefile.toml`](lakefile.toml)), with three libraries `Statement`, `Common`,
`LeanVM`. Nothing else of leanerVM is vendored (its `lean_xmss`, `lean_sphincs`, `lean_da`, tests, CLI, scripts and docs
are not used here).

Each file starts with a comment giving its origin (repository, commit, original path, licence) and its changes against
the original.

## Changes against leanerVM

Everything is ported from Lean `v4.34.1` (Mathlib `v4.34.1`) to Lean `v4.36.0`, Mathlib `v4.36.0`. No statement is
changed; every change is in a proof, an import or a build option:

- The dependencies are the ones the vendored copy of leanVM's leanPCS proofs ([`../LeanPcs`](../LeanPcs)) builds against,
  except VCVio and PolyFun, at the revisions ArkLib `608f550b` pins (see [`lakefile.toml`](lakefile.toml)); Clean is the
  vendored copy [`../clean`](../clean), at the revision leanerVM pinned.
- The three projects are one package; `lakefile.toml` switches off the linters that Lean `v4.36.0` and Mathlib added or
  changed (`concreteInstances`, `unusedTactic`, `unreachableTactic`, `unnecessarySeqFocus`).
- Lemma renames and signature changes of Mathlib, core, VCVio, ArkLib and CompPoly (for example `Polynomial.coeff` as a
  finitely supported function, `orderOf_eq_of_pow_and_pow_div_prime`, `Fin.foldl.loop`, `Nat.card_mono`,
  `Polynomial.finsetSum_coeff`), and the module system's imports (`public import` of what a file's statements mention).
- `Statement/Fast/FieldWords.lean`, `LeanVM/Protocol/ToVCVio/Rom/Potential.lean`,
  `LeanVM/Protocol/ToArkLib/GrandProductPoly.lean`: modules that moved (`ToCslib.Probability.UniformOn`,
  `ToMathlib.Algebra.MvPolynomial.SchwartzZippel`).
- A few proofs the new kernel or elaborator could not check within the default budget: `set_option maxHeartbeats` on
  `TableFidLeanIsaBus`, `TableFidLeanIsa`, `Complete/Assemble`, `Complete/Small`, `Complete/Rom`, `Rpm/Cost`
  (`shaped_of`); `congr` replaced by an explicit `congrArg` where it unfolded too much (`Ntt`, `LeanIsa/Complete`,
  `Spine/KeccakZero`, `Whir/ColumnWeight`).

Which lines of a file changed is in its header; the original files are at the commit above.
