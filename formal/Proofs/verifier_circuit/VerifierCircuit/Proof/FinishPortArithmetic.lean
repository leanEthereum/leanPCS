module

public import VerifierCircuit.Proof.FinishPortActions
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit

-- The lemmas hold for each instance of their classes, not only for the global instance.
set_option linter.concreteInstances false
variable [inv : BuilderInvariant]

theorem keepPorts_add (a b : Val) : PortsKept (a.add b) := KeepsPorts.add a b
theorem keepPorts_mul (a b : Val) : PortsKept (a.mul b) := KeepsPorts.mul a b
theorem keepPorts_assert (a b : Val) : PortsKept (a.assertEq b) := KeepsPorts.assertEq a b
theorem keepPorts_limbs (a : Val) : PortsKept a.limbs := limbs_ports a
theorem keepPorts_bits (i : Word) (n : Nat) : PortsKept (bits i n) := bits_ports i n
theorem keepPorts_booleans (bs : List Bool) : PortsKept (booleans bs) := booleans_ports bs
theorem keepPorts_pack (xs : List Val) (k : Nat) : PortsKept (pack xs k) := pack_ports xs k
theorem keepPorts_free (v : UInt64) : PortsKept (Word.free v) := KeepsPorts.free v
theorem keepPorts_constant (v : UInt64) : PortsKept (Word.constant v) := KeepsPorts.constant v

macro "port_step" : tactic => `(tactic| first
  | assumption
  | with_reducible apply keepPorts_valValue | with_reducible apply keepPorts_valFree
  | with_reducible apply keepPorts_keccak
  | with_reducible apply keepPorts_add | with_reducible apply keepPorts_mul | with_reducible apply keepPorts_assert
  | with_reducible apply keepPorts_limbs | with_reducible apply keepPorts_bits | with_reducible apply keepPorts_booleans
  | with_reducible apply keepPorts_pack
  | with_reducible apply keepPorts_free | with_reducible apply keepPorts_constant
  | with_reducible apply keepPorts_option | with_reducible apply keepPorts_guard
  | with_reducible apply keepPorts_walkGuard
  | with_reducible apply keepPorts_get | with_reducible apply keepPorts_set | with_reducible apply keepPorts_modify
  | with_reducible apply keepPorts_failure | with_reducible apply keepPorts_buildFailure
  | with_reducible apply PortActions.pure | with_reducible apply keepPorts_map
  | with_reducible apply keepPorts_for | with_reducible apply keepPorts_fold | with_reducible apply keepPorts_vec
  | with_reducible apply keepPorts_list | with_reducible apply keepPorts_lift | with_reducible apply PortActions.bind
  | split | intro x)

theorem foldPairs_ports (f : Val → Val → Build Val) (h : ∀ a b, PortsKept (f a b)) :
    ∀ xs, PortsKept (foldPairs f xs)
  | [] => PortActions.pure _
  | [_] => keepPorts_buildFailure
  | a :: b :: rest =>
      PortActions.bind (h a b) fun _ => PortActions.bind (foldPairs_ports f h rest) fun _ => PortActions.pure _

theorem eqKernel_ports (xs : List Val) : PortsKept (eqKernel xs) := by unfold eqKernel; repeat port_step
theorem eqEval_ports (xs ys : List Val) : PortsKept (eqEval xs ys) := by unfold eqEval; repeat port_step
theorem dot_ports (xs ys : List Val) : PortsKept (dot xs ys) := by unfold dot; repeat port_step
theorem powers_ports (v : Val) (n : Nat) : PortsKept (powers v n) := by
  simp only [powers,Std.Legacy.Range.forIn_eq_forIn_range']; repeat port_step
theorem sum_ports (xs : List Val) : PortsKept (sum xs) := by unfold sum; repeat port_step
theorem mle_ports (xs p : List Val) : PortsKept (multilinearEval xs p) := by
  unfold multilinearEval; repeat first | with_reducible apply foldPairs_ports | port_step
theorem polyEval_ports (xs : List Val) (v : Val) : PortsKept (polyEval xs v) := by unfold polyEval; repeat port_step
theorem ringWeight_ports (a b c : List Val) : PortsKept (ringWeight a b c) := by unfold ringWeight; repeat port_step
theorem novelEval_ports (cs p : List Val) : PortsKept (Whir.novelEval cs p) := by
  unfold Whir.novelEval; repeat first | with_reducible apply foldPairs_ports | port_step

theorem duplex_ports [PermutationInvariant inv] (s : Sponge) : PortsKept s.duplex := by
  unfold Sponge.duplex; repeat port_step
theorem challenge_ports (s : Sponge) : PortsKept s.challenge := by unfold Sponge.challenge; apply KeepsPorts.add
theorem absorb_ports [PermutationInvariant inv] (s : Sponge) (v : Val) (k : UInt64) : PortsKept (s.absorb v k) := by
  unfold Sponge.absorb; repeat first | with_reducible apply duplex_ports | port_step
theorem spongeSample_ports [PermutationInvariant inv] (s : Sponge) : PortsKept s.sample := by
  unfold Sponge.sample; repeat first | with_reducible apply duplex_ports | with_reducible apply challenge_ports
                                     | port_step
theorem nonce_ports [PermutationInvariant inv] (s : Sponge) (v : Val) : PortsKept (s.absorbNonce v) := by
  unfold Sponge.absorbNonce; repeat first | with_reducible apply absorb_ports | with_reducible apply duplex_ports
                                          | with_reducible apply challenge_ports | port_step

theorem read_ports (side : Side) (n : Nat) : PortsKept (Transcript.read side n) := by
  unfold Transcript.read; repeat port_step
theorem word_ports : PortsKept Transcript.word := by
  unfold Transcript.word; repeat first | with_reducible apply read_ports | port_step
theorem next_ports : PortsKept Transcript.next := by unfold Transcript.next; repeat first | exact word_ports | port_step
theorem observe_ports [PermutationInvariant inv] (v : Val) : PortsKept (Transcript.observe v) := by
  unfold Transcript.observe; repeat first | with_reducible apply absorb_ports | port_step
theorem scalar_ports [PermutationInvariant inv] : PortsKept Transcript.nextScalar := by
  unfold Transcript.nextScalar; repeat first | exact next_ports | with_reducible apply observe_ports | port_step
theorem digest_ports [PermutationInvariant inv] : PortsKept Transcript.nextDigest := by
  unfold Transcript.nextDigest; repeat first | exact word_ports | with_reducible apply observe_ports | port_step
theorem sample_ports [PermutationInvariant inv] : PortsKept Transcript.sample := by
  unfold Transcript.sample; repeat first | with_reducible apply spongeSample_ports | port_step
theorem grind_ports [PermutationInvariant inv] (n : Nat) : PortsKept (Transcript.grindCheck n) := by
  have discardBits (w : Word) : PortsKept (Functor.mapConst PUnit.unit (liftM (bits w n) : Walk _)) :=
    keepPorts_map _ (keepPorts_lift (keepPorts_bits w n))
  unfold Transcript.grindCheck discard
  split
  · exact PortActions.pure _
  · repeat first | exact next_ports | with_reducible apply nonce_ports | apply discardBits | port_step

/-- The transcript operations visible outside the readers and sponge. -/
class TranscriptRules (inv : BuilderInvariant) (act : PortActions Walk) : Prop where
  liftBuild {α : Type} {f : Build α} : @KeepsPorts inv _ f → @PortActions.keeps Walk _ act _ (liftM f : Walk α)
  scalar : @PortActions.keeps Walk _ act _ Transcript.nextScalar
  digest : @PortActions.keeps Walk _ act _ Transcript.nextDigest
  sample : @PortActions.keeps Walk _ act _ Transcript.sample
  grind (n : Nat) : @PortActions.keeps Walk _ act _ (Transcript.grindCheck n)
  fail {α : Type} : @PortActions.keeps Walk _ act _ (failure : Walk α)
  guardWalk (p : Prop) [Decidable p] : @PortActions.keeps Walk _ act _ (guard (f := Walk) p)

instance [PermutationInvariant inv] : TranscriptRules inv (instPortActionsWalk (inv := inv)) where
  liftBuild := keepPorts_lift
  scalar := scalar_ports
  digest := digest_ports
  sample := sample_ports
  grind := grind_ports
  fail := keepPorts_failure
  guardWalk := keepPorts_walkGuard

variable [act : PortActions Walk] [trules : TranscriptRules inv act]

include trules in
theorem transcript_lift {α : Type} {f : Build α} (kept : PortsKept f) : PortsKept (liftM f : Walk α) :=
  trules.liftBuild kept

macro "transcript_step" : tactic => `(tactic| first
  | with_reducible apply transcript_lift
  | with_reducible apply TranscriptRules.guardWalk (inv := inferInstance) (act := inferInstance)
  | with_reducible exact TranscriptRules.fail (inv := inferInstance) (act := inferInstance)
  | port_step)

include trules in
theorem sumcheck_ports (claim : Val) (n : Nat) (es : List (Option Val)) : PortsKept (sumcheck claim n es) := by
  have step (v : Val) (e : Option Val) : PortsKept (Transcript.sumcheckRoundPoly n v e) := by
    cases e <;> unfold Transcript.sumcheckRoundPoly Transcript.nextScalars <;>
        repeat first | exact trules.scalar | transcript_step
  unfold sumcheck
  repeat first | with_reducible apply polyEval_ports | exact trules.sample | apply step | transcript_step

end VerifierCircuit.Proof
