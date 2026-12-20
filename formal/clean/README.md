# formal/clean: Clean, as leanerVM `mumbai` builds against it

Vendored from Clean (<https://github.com/Verified-zkEVM/clean>), commit `42fe4b268132a46604d40cc73f642a1995f26547`,
Copyright (c) 2024-2025 zkSecurity, LLC, MIT ([`LICENSE`](LICENSE)): the import closure of what `formal/` and
[`../leanervm`](../leanervm) use (`Clean/`, 169 of its 183 files; module names unchanged). It is vendored because Clean's
later revisions changed the `Air.Flat` interface (`Ensemble`, `Component`, the bus and the prover data) that the leanVM
arithmetization (`LeanVM.Arithmetization`, `Lv42`, `KeccakArith`) is written against, and the revisions that build on
Lean `v4.36.0` are all later.

Ported from Lean `v4.33.1` to `v4.36.0` (Mathlib `v4.36.0`, CompPoly as in [`../leanervm/lakefile.toml`](../leanervm/lakefile.toml)):
the import of `Mathlib.Logic.Basic` (gone) is dropped in `Clean/Utils/Primes.lean`, the proof of `or_times_two_sub_xor` in
`Clean/Gadgets/Or/Or8.lean` is redone (the statement is unchanged), and a superfluous `rfl` is removed in
`Clean/Circomlib/Gates.lean`. Each file starts with a comment giving its origin and its changes.
