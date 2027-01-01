# Building formal/

This guide is for the edit and build cycle in one package. `README.md` ("Build") gives the full build of the tree.

## What Lake rebuilds

Every file is a `module`. Lake rebuilds a module when its source changes, or when the public part (the `.olean`) of a
module that it imports changes. An edit inside a proof, in a comment or in a `private` declaration keeps the public
part, so Lake rebuilds that module alone. A new lemma, a changed statement or a changed definition rebuilds every module
that imports it, directly or through other modules. With `import all` or `meta import`, the importer also depends on
the private part.

- Make a helper lemma `private` when only its own file uses it.
- Collect the changes of statements and definitions low in the imports (`LeanPCS/Spec/`, `Statement/`, the first modules
  of a proof chain) into one edit, then build once.
- A change in `LeanPCS.Spec.Keccak` or `LeanPCS.Spec.Field` rebuilds 1,600 modules, about 5 minutes on 32 cores. A
  change in `LeanPCS.Spec.VerifierCircuit.Circuit` rebuilds about 490 modules, `LeanPCS.Spec.Middle.Keccak` about 140.

## Build one module

Run these commands in the root of the package that holds the module, for example `Proofs/middle`.

```sh
lake build --no-build Middle.Proof.Rmfe   # names the out-of-date modules and builds nothing, 2 to 4 s
lake build Middle.Proof.Rmfe              # builds the out-of-date imports, then the module
```

Build the modules that you changed and the modules that import them. Lake has no lock between two builds. When two
builds find the same module out of date, both compile it. Thus do not build a whole package or `Proofs/all` while other
people work in it, unless your task needs it. `lake build EipFormal Test` in `Proofs/all` uses all cores for about 5
minutes after a change in `LeanPCS.Spec`.

## Check a file without a build

`lake lean File.lean` builds the out-of-date imports, then elaborates the file with the import paths and the options of
its package. It writes no output for the file. The editor does the same. Do not use `lake env lean File.lean`. It finds
the imports through `LEAN_PATH`, which can hold old outputs of a module that moved to another package, and it does not
use the options of the package (`warningAsError` and the linters).

## Find a slow proof

```sh
lake lean Middle/Proof/Rmfe.lean -- -Dprofiler=true -Dprofiler.threshold=100
lake lean Middle/Proof/Rmfe.lean -- -Dtrace.profiler=true -Dtrace.profiler.threshold=500
```

The first command gives the time of each category, for example `import`, `type checking` (the kernel),
`tactic execution` and `simp`. The second names the declaration and the tactic step. On a shared machine, compare CPU
time (`/usr/bin/time -f '%U %S %M'`), not wall time.

- `decide +kernel` evaluates in the kernel each function that it reaches. A `List.foldl` with an accumulator that is not
  evaluated, `Nat.testBit` bit by bit, `Array` and `UInt64` arithmetic are slow there. Raw `Nat` operations on
  literals are fast, because the kernel computes them natively. Upstream leanVM gives the rules
  (`formal/AGENTS.md`, sections "Build time" and "Kernel-checked certificates").
- Put a slow check that reads only `LeanPCS.Spec` in a module of its own that imports only what it evaluates
  (`Middle.Proof.TagBasis`). Then a change of a proof or a statement above `LeanPCS.Spec` does not run it again.
- A `repeat`, `first` or `all_goals` loop pays for each failed attempt in each build. When the proof works, write the
  steps that succeed, or put `with_reducible` before `first` so that a failed `apply` does not unfold the goal
  (`VerifierCircuit.Proof.BusRaw`).
- `exact`, `rfl` and `simp` on goals with large terms make Lean unfold the terms. Rewrite with a lemma that states the
  result.
- Keep `maxHeartbeats` and `maxRecDepth` at their defaults.

## Keep imports small

Import only the modules that you use. Each module loads its imports in 0.5 to 1.5 s, which is a third of the CPU time of
the tree. In a chain where each module imports the previous one, a rebuild waits for each module in turn, on any number
of cores. A new module imports the modules that hold the lemmas that it uses, not the last module of the chain.
`lake shake --force <Module>` lists the imports that a module does not use. It reads the `.olean` files and changes
nothing without `--fix`. It stops on the packages that build `LeanPCS.Spec` modules of their own (`Proofs/middle`,
`Proofs/verifier_circuit`).

## The fast development toolchain

`fast-lean` skips the proofs of the modules that it does not check. It has no toolchain for Lean 4.36.0, so in this tree
it runs plain `lake`. The last build is always the official `lake build`.

## Evaluated checks

The runners of `Proofs/all` and `tools` are native programs. The compiler gives a function its full arity, so
`def f (x : α) : β → γ := let v := g x; fun y ↦ ...` computes `g x` again at each call `f x y`. Compute such a value
once in the caller and pass it on.
