module

public import VerifierCircuit.Proof.LeafClaimsModel

/-! # The serializer reads a one-hot from the entries after entry 0

`PoolEncoding.oneHot` reads the entries of a one-hot after entry 0 and takes entry 0 by exclusion. Entry 0 of the
level-0 row one-hot (`ladder.lanes`) has no wire at a range with two row lengths or more, so the serializer does not
read it. Where the cells of the other entries read as the raw words `w` and the entries read as the indicator of `v`,
the serializer reads `v` (`serializeRow_reads`). `v` is the row that `Merkle.leaf` checks.

Each entry after entry 0 of the level-0 row one-hot has a reader in each run of `Merkle.leaf`, and level 0 opens at
least 56 positions at each rate and stack size (`queryTable_levelZero`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit LeanVM.Parameters
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal (PoolEncoding)

/-- Level 0 of each ladder of the query table opens at least 56 positions. -/
theorem queryTable_levelZero : ∀ rates ∈ LeanVM.Parameters.Whir.queryTable, ∀ counts ∈ rates, ∀ q ∈ counts.head?,
    56 ≤ q := by
  decide

end VerifierCircuit.Proof
