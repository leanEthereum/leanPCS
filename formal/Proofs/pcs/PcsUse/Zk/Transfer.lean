module

public import PcsUse.Zk.WithHash
public import LeanPcs.Zk.Stop.Defs
public import LeanPcs.Zk.Lanes320
public import LeanPcs.Common.Probability
public import LeanPcs.Common.QueryCost
public import LeanPcs.Zk.Transfer

/-!
# The zero-knowledge real world in the two-oracle random-oracle model

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Transfer.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

leanPCS's zero-knowledge real world is a game of the two-oracle transfer of
leanPCS's hash (`Common.transfer2_320`) whose adversary part is the whole game: the
distinguisher's three phases and the honest prover in the zero-knowledge layout, with its Merkle
hashing (the leaves and nodes of its trees and of the verifier's run inside `prove`) a call of
SHAKE256-320 of its own (`maskedCommitH`, `maskedProveH`), and every other call of `π`
(the out-of-domain point, the claim's seed, the duplex, the grinds, the distinguisher's) a call of
`π`. The transfer's random oracle `H` takes an input with the suffix byte of its padding, so a
call of SHAKE256-320 on `data` is a call of `H` on `hKey data`, the data then SHAKE's suffix byte.

* `hKey`, `hMsg`: the input of `H` for a call of SHAKE256-320, and the message of an input.

* `proveStopH`, `zkProveStopH`: the honest opening whose prover's script and verifier's program
  end at the first fold challenge of level `0` in `K` (`stopScript`, `stopInK`); where that
  challenge is in `K` it gives no proof, as the honest prover does.
* `realWorldStopWith`, `zkGame`: the real world with SHAKE256-320 a call and the stopped opening, on
  lanes (`ZSpec`), and `zkAdversary`, `zkGame` on bytes, the transfer's adversary.
* `romWorld`: hybrid `H1`, the transfer's random-oracle world: `zkAdversary` with the
  indifferentiability simulator (`Common.advS2`) answering its calls of `π` and `π⁻¹`, against two
  independent random oracles, `H` for SHAKE256-320 and `F` for the simulator's other answers.
* `liftZ_cost`, `cost_toRSpec`, `toModel`: the calls of a game of `ZSpec` and its reading in the model.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanPcs.WhirProver (grindTries)

open LeanPcs.Natural (shake256_320With_natural)

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The real world with SHAKE256-320 a call -/

section Defs

open LeanPcs.WhirProver (Script)
open LeanPcs.Prover

variable {M : Type → Type} [Monad M] (H : Bytes → M Digest320) (π : KeccakState → M KeccakState)

/-- **`maskedProveH` with the opening stopped** (`proveStopH`), and the same end: the
verifier's run on the bytes, none if it rejects or if a fold challenge of level `0` is in `K`. -/
def zkProveStopH {n logInvRate : Nat} (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n)
    (fuel : Nat) : M (Option Proof) := do
  if !ZkLayout.hides p then return none
  let point := ZkLayout.point p
  let some proof ← proveStopH H π committed point fuel | pure none
  let some folds ← verifyFoldsH H π ⟨n + 2, logInvRate⟩ committed.commitment
    (committed.claimAt point) proof | pure none
  return if (folds.take Spec.Whir.initialFold).all fun x ↦ !inK x then some proof else none

end Defs

section NaturalStop

open LeanPcs.Prover

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
  (H : Bytes → m Digest320) (π : KeccakState → m KeccakState)

include hpure hbind

/-- A monad morphism commutes with the stopped opening in the layout. -/
theorem zkProveStopH_natural {n' logInvRate : Nat} (committed : Committed ⟨n' + 2, logInvRate⟩)
    (p : Vector E n') (fuel : Nat) :
    φ (zkProveStopH H π committed p fuel) =
      zkProveStopH (fun x ↦ φ (H x)) (fun x ↦ φ (π x)) committed p fuel := by
  unfold zkProveStopH
  split
  · exact hpure _
  · simp only [hbind, proveStopH_natural φ hpure hbind]
    refine bind_congr fun r ↦ ?_
    rcases r with _ | proof
    · exact hpure _
    · simp only [hbind, verifyFoldsH_natural φ hpure hbind]
      refine bind_congr fun r ↦ ?_
      rcases r with _ | folds <;> exact hpure _

end NaturalStop

/-! ## On bytes: the transfer's adversary -/

/-! ## The calls -/

/-! ## Costs through the pieces -/

/-! ## The transfer -/

end LeanPcs.Zk.Masked

end
