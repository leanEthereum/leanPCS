-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- `formal/Implementation/Interp.lean` on v5c's graph: interprets it as `crates/membership/evm/src/codegen.rs` compiles
-- each node, with the claims' packing of `crates/evm_link/src/assemble.rs` (`Item::DeclaredClaim`).
import Evm5.Graph
import Implementation.Interp

/-!
# v5c's graph, interpreted on calldata

What the v5c contract computes, node by node: `Implementation`'s interpreter (`Implementation.step`), on v5c's
graph (`Evm5.Emitted`). The only differences are the graph's: the transcript's name (`membership-v5c`, fourteen
bytes, which `seed` hashes before the circuit's commitment and the statement), the proof's seven scalars
(`input i` the word at `128 + 24 i`), the calldata's length (`296` bytes, no frame's index), the value required
nonzero and the claims. This is the contract on the previous PCS's claim form (PCS claim version 1: 32-byte roots,
so 296 bytes where the deployed leanPCS contract's are 312); see `Evm5.lean` for what is abstracted.

`run` adds what the contract checks before its claims, **fail closed**: the calldata's length (`296` bytes; no
selector), and that every node of `nonzero` (one: the product of the inverted denominators, `s` and `Z'(s)`) is not
zero; it gives the words written to its output region. `calls` packs each PCS claim of `claims` from those words as
`Item::DeclaredClaim` does (`Implementation.claimBytes`). `accepts`: the contract returns the word 1 exactly when it
reaches its checks and claim `k` is attested for every `k` (`attest k`: payload `k` of the transaction's frame of PCS claims,
found by the contract's scan, is the claim's hash). How the frame is checked (its mode, its scheme byte,
`FRAMEDATALOAD`) and the call's value are not modelled, as in `Implementation`.
-/

namespace Evm5

open Implementation Evm5.Emitted

/-- **One node's value**, from the values of the nodes before it (`Implementation.step` with v5z's name). -/
def step (e : Env) (vals : Array Nat) : Node → Nat
  | .const c => c
  | .statement k => cdWord e.cd (8 * k) >>> 192
  | .root k => half (cdWord e.cd (64 + 32 * (k / 2))) k
  | .input i => cdWord e.cd (128 + 24 * i) >>> 64
  | .add a b => vals.getD a 0 ^^^ vals.getD b 0
  | .mul a b => mulE (vals.getD a 0) (vals.getD b 0)
  | .frob a => frobE (vals.getD a 0)
  | .seed => beNat (e.H (bytesOf name ++ e.idx ++ (beBytes 32 e.ood).drop 8 ++ e.cd.take 64)).toList
  | .hash st xs =>
    beNat (e.H (beBytes 32 (vals.getD st 0) ++ xs.flatMap fun x => beBytes 32 (vals.getD x 0))).toList
  | .low a => vals.getD a 0 % B192

/-- **The values of the graph's nodes.** -/
def values (e : Env) : Array Nat := nodes.foldl (fun vals n => vals.push (step e vals n)) #[]

/-- The calldata of a call of the verifier: `128 + 24 · inputs` bytes (the frame of PCS claims is found by the
contract's scan, no index byte), no selector. -/
def WellFormed (cd : List UInt8) : Prop := cd.length = 128 + 24 * inputs

instance (cd : List UInt8) : Decidable (WellFormed cd) := by unfold WellFormed; infer_instance

/-- **What the contract writes to its output region**, or `none` where it reverts before: on calldata of another
length, or when a node of `nonzero` is zero. -/
def run (e : Env) : Option (List Nat) :=
  if WellFormed e.cd then
    let vals := values e
    if nonzero.all fun i => vals.getD i 0 != 0 then some (outputs.map (wordOf e vals))
    else none
  else none

/-- The PCS claims the contract checks declared, in order. -/
def calls (ws : List Nat) : List (List UInt8) := claims.map (claimBytes ws)

/-- **The contract's verdict**: it returns the word 1 exactly when it reaches its checks and claim `k` is
attested (`attest k`: declared as payload `k`, so proved by the block) for every `k`. -/
def accepts (attest : Nat → List UInt8 → Bool) (e : Env) : Bool :=
  match run e with
  | some ws => allAttested attest 0 (calls ws)
  | none => false

end Evm5
