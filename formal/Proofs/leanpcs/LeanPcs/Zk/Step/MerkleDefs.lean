module

public import LeanPcs.Zk.Hybrids

/-!
# The bad events of the Merkle-lazy step

The log that the bad events of the Merkle-lazy step read, and the events. The step and its parts
(`RomCloseLazy`, `MerkleUntilBad`, `M1Le`, `M2Le`) are `LeanPcs.Zk.Masked.Step.MerkleDefs`'s.

* `LazyEvent`: what the logged random oracles record: a query of `H` with its input, the leaves of a planted
  tree, and the bytes of an opened leaf where `H` is programmed; `hashedEvent`: the query of `H` in a query of
  the two random oracles.
* `loggedBase`: `plainBase` with each query of `H`, each planted tree and each programmed point appended to a
  log.
* `M1`: `H` is queried at the bytes of a leaf of a planted tree that is not opened. `M2`: two leaves among
  those of all the planted trees have the same bytes.
-/

@[expose] public section

namespace LeanPcs.Zk

open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.KeccakHash
  LeanVM.Protocol
  LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-- **What the logged random oracles record**: a query of `H`, with its input, the leaves of a
planted tree, and a point where `H` is programmed, the bytes of an opened leaf. -/
inductive LazyEvent where
  | hashed (input : Bytes)
  | planted (leaves : List Bytes)
  | opened (data : Bytes)

/-- The leaves an event plants. -/
def LazyEvent.leaves : LazyEvent → List Bytes
  | .planted leaves => leaves
  | _ => []

/-- The query of `H` in a query of the two random oracles, if it is one. -/
def hashedEvent : HFSpec.Domain → List LazyEvent
  | .inr (.inl input) => [.hashed input]
  | _ => []

/-- **The two random oracles, logged**: `plainBase` with each query of `H`, each planted tree and
each programmed point appended to a log, oldest first. -/
noncomputable def loggedBase : RomBase (StateT (RomCache × List LazyEvent) ProbComp) where
  oracle t := StateT.mk fun s ↦
    (fun r ↦ (r.1, (r.2, s.2 ++ hashedEvent t))) <$> (HFS.romImpl t).run s.1
  program data digest := modify fun s ↦
    (s.1.cacheQuery (.inl (hKey data)) digest, s.2 ++ [.opened data])
  note leaves := modify fun s ↦ (s.1, s.2 ++ [.planted leaves])

/-- **Bad event `M1`**: `H` is queried at the input of the hash for the bytes of a leaf of a
planted tree (`hKey`), planted before or after the query, and not after that leaf was opened. -/
def M1 (log : List LazyEvent) : Prop :=
  ∃ data before after, log = before ++ LazyEvent.hashed (hKey data) :: after ∧
    LazyEvent.opened data ∉ before ∧ ∃ event ∈ log, data ∈ event.leaves

/-- **Bad event `M2`**: two leaves among those of all the planted trees have the same bytes. -/
def M2 (log : List LazyEvent) : Prop := ¬ (log.flatMap LazyEvent.leaves).Nodup

end LeanPcs.Zk

end
