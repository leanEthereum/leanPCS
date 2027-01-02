module

public import VerifierCircuit.Proof.ComposePinsQuiet
public import Spec.VerifierCircuit.Universal.Merkle

/-! # Steps of the Merkle pool that perform no join

The record of a claim, the give and the take of a claim, a hash unit, a free claim, a sink and the entries of an
opening perform no join. Each lemma extends `quiet_step`, so that the loops of `Pool.close` go through `Quietly.fold`.
The preparation of a hash plan and the hash of a row prefix also perform no join.
-/

@[expose] public section

namespace VerifierCircuit.Proof.Pins

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal.Merkle
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

theorem Claim.record_quiet (c : Claim) : Quietly c.record := by
  unfold Claim.record
  with_reducible repeat first
    | apply Val.limbs_quiet | apply Word.constant_quiet | apply Quietly.guard | apply Quietly.pure | apply Quietly.bind
    | dsimp only | intro _

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible apply Claim.record_quiet)

theorem Pool.give_quiet (p : Pool) (c : Claim) : Quietly (p.give c) :=
  Quietly.bind (Claim.record_quiet c) fun _ => Quietly.pure _
theorem Pool.take_quiet (p : Pool) (c : Claim) : Quietly (p.take c) :=
  Quietly.bind (Claim.record_quiet c) fun _ => Quietly.pure _

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first | apply Pool.give_quiet | apply Pool.take_quiet)

theorem Pool.free_quiet (p : Pool) (hint : Hint) : Quietly (p.free hint) :=
  Quietly.bind (Quietly.vector _ Word.free_quiet) fun _ => Quietly.bind (Word.free_quiet _) fun _ =>
    Quietly.bind (Word.free_quiet _) fun _ => Pool.give_quiet _ _

theorem Pool.sink_quiet (p : Pool) (hint : Hint) : Quietly (p.sink hint) :=
  Quietly.bind (Quietly.vector _ Word.free_quiet) fun _ => Quietly.bind (Word.free_quiet _) fun _ =>
    Pool.take_quiet _ _

private theorem option_walk {α : Type} (x : Option α) : WalkQuietly (liftM x : Walk α) :=
  WalkQuietly.lift (Quietly.option x)

theorem entries_quiet (pool : Pool) (tree : Tree) (queries : List Val) (rowWords : Nat) :
    WalkQuietly (entries pool tree queries rowWords) := by
  unfold entries Universal.Merkle.readPaths
  with_reducible repeat first
    | apply option_walk | apply Merkle.readPaths_quiet | apply Val.value_quiet | apply WalkQuietly.lift
    | apply WalkQuietly.get | apply WalkQuietly.pure | apply WalkQuietly.list | apply WalkQuietly.bind | split
    | dsimp only | intro _

macro_rules | `(tactic| quiet_step) => `(tactic| with_reducible first
  | apply Pool.unit_quiet | apply Pool.free_quiet | apply Pool.sink_quiet | apply entries_quiet)

theorem prepare_quiet (o : OneHot) : Quietly (prepare o) := by
  unfold prepare buildPlan planBlock OneHot.mask
  repeat quiet_step

theorem hashPrefix_quiet (q : Option Plan) (ws : List Word) : Quietly (hashPrefix q ws) := by
  cases q with
  | none => exact Merkle.hash_quiet ws
  | some p =>
    unfold hashPrefix hashSelected round inputAt fixEnd laneGate Spec.VerifierCircuit.Merkle.digest
      Spec.VerifierCircuit.Merkle.absorbBlock Spec.VerifierCircuit.Merkle.mix
    repeat quiet_step

end VerifierCircuit.Proof.Pins
