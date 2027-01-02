module

public import VerifierCircuit.Proof.FinishUPortsTranscript
public import VerifierCircuit.Proof.FinishWhirPorts
public import Spec.VerifierCircuit.Universal.Whir
import Batteries.Control.Lemmas

/-! # Ports and transcript rules of the WHIR level loop of a range

For each instance of `TranscriptRulesU`, the query slots (`queriesU_ports`) and a level (`levelU_effect`) keep the
predicate of the instance. A switched step of a level takes the rule `switched` where its body flushes the sponge: a
fold round, the last and the next branch (each ends with a grind and a sample, `grindCheckIf_queue`) and the samples.
Three steps of a level do not meet that rule, and the lemma takes them as hypotheses of the action: a residual block,
which ends with four pending values, the guarded grind, which sets the sponge, and the rows, which switch the Merkle
opening with no sponge step.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit.Universal.Whir (levelWeights)

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem duplex_empty {p q : Sponge} {b c : Builder} (run : p.duplex.run b = some (q, c)) : q.pending = [] := by
  simp only [Sponge.duplex, StateT.run_bind] at run
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨_, _⟩, _, done⟩ := Option.bind_eq_some_iff.mp h
  cases done; rfl

private theorem nonce_ok {p q : Sponge} {v : Val} {w : Word} {b c : Builder}
    (run : (p.absorbNonce v).run b = some ((w, q), c)) : QueueOk q := by
  simp only [Sponge.absorbNonce, StateT.run_bind] at run
  obtain ⟨⟨_, _⟩, _, h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨⟨d, _⟩, duplex, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_, _⟩, _, done⟩ := Option.bind_eq_some_iff.mp h
  cases done
  have empty := duplex_empty duplex
  exact ⟨by simp [empty], fun _ => empty⟩

private theorem nonce_queue (nonce : Val) {k : Word × Sponge → Walk Unit}
    (h : ∀ r, SpongePost QueueOk QueueOk (k r)) : SpongePost (fun _ => True) QueueOk (do
      let s ← get
      let r ← liftM (s.sponge.absorbNonce nonce)
      set { s with sponge := r.2 }
      k r) := by
  constructor; intro s b t u a _ run
  simp only [StateT.run_bind, StateT.run_get, pure_bind, StateT.run_monadLift, StateT.run_set, bind_assoc] at run
  obtain ⟨⟨⟨w, q⟩, c⟩, nonceRun, rest⟩ := Option.bind_eq_some_iff.mp run
  exact (h (w, q)).run (nonce_ok nonceRun) rest

private theorem lifted_queue {α : Type} (f : Build α) : SpongePost QueueOk QueueOk (liftM f : Walk α) :=
  SpongePost.lift f

/-- A guarded grind of at least one bit ends at a ready queue from any sponge. -/
theorem grindCheckIf_queue (sel : Val) {n : Nat} (pos : 0 < n) :
    SpongePost (fun _ => True) QueueOk (Transcript.grindCheckIf sel n) := by
  have any {α : Type} (f : Walk α) : SpongePost (fun _ => True) (fun _ => True) f := ⟨fun _ _ => trivial⟩
  unfold Transcript.grindCheckIf Transcript.grindCheck
  split
  · rw [ite_eq_right (Nat.pos_iff_ne_zero.mp pos)]
    refine (any _).bind fun nonce => ?_
    apply nonce_queue; intro r
    rw [discard, LawfulFunctor.map_const, Function.comp_apply, ← bind_pure_comp]
    exact (lifted_queue _).bind fun _ => SpongePost.pure _
  · refine (any _).bind fun _ => (any _).bind fun nonce => ?_
    apply nonce_queue; intro r
    let _ : PortActions Walk := queueActions
    exact (lifted_queue _).bind fun _ => (keepPorts_for (m := Walk) _ _ fun _ _ =>
      (lifted_queue _).bind fun _ => SpongePost.pure _).bind fun _ => SpongePost.pure _

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The query slots keep the predicate of each instance of `TranscriptRulesU`. -/
theorem queriesU_ports (first : Val) (level : Level) : PortsKept (queries first level) := by
  unfold queries
  repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply transcript_lift
    | with_reducible apply PortActions.pure | with_reducible apply keepPorts_list
    | with_reducible apply keepPorts_for | with_reducible apply OneHot.select_ports
    | with_reducible apply mux_ports
    | exact rules.switched _ _ flushes_sample rules.sample fun a => Mux.val_ports a _ _
    | split | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
omit inv act rules in
private theorem group_ports [BuilderInvariant] (g : List Word) : PortsKept (m := Build) (match g with
    | [a, b, c] => pure (Val.fromLimbs #v[a, b, c])
    | _ => failure) := by
  match g with
  | [a, b, c] => exact PortActions.pure _
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => exact keepPorts_buildFailure

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
omit inv rules in
theorem ite_ports {α : Type} {c : Prop} [Decidable c] {f g : Walk α} (yes : PortsKept f)
    (no : PortsKept g) : PortsKept (if c then f else g) := by
  split
  · exact yes
  · exact no

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
omit act rules in
theorem levelWeights_ports (k : Nat) (o : OneHot) (eq : List Val) : PortsKept (levelWeights k o eq) := by
  unfold levelWeights
  split <;> repeat first | with_reducible apply OneHot.mask_ports | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- A level keeps the predicate of each instance of `TranscriptRulesU`, given the three steps that the rules do not
cover: a residual block, the guarded grind and the rows of the level's tree. -/
theorem levelU_effect {merkle : Openings}
    (block : ∀ sel, PortsKept (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)))
    (grind : ∀ sel, PortsKept (Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits))
    (rows : ∀ pool tree positions rowWords (fold : List Word → Build Val), (∀ ws, PortsKept (fold ws)) →
      PortsKept (Whir.rows merkle pool tree positions rowWords fold))
    (state : FoldState) (pool : merkle.Pool) (ladder : Ladder) (level : Nat) :
    PortsKept (state.level merkle pool ladder level) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  have any {P : Sponge → Prop} {α : Type} (f : Walk α) : SpongePost P (fun _ => True) f := ⟨fun _ _ => trivial⟩
  have val (sel : Val) : ∀ a b : Val, PortsKept (Mux.mux a sel b) := fun a b => Mux.val_ports a sel b
  unfold FoldState.level
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine PortActions.bind (transcript_lift (keepPorts_option _)) fun top => ?_
  refine PortActions.bind (transcript_lift (keepPorts_option _)) fun slot => ?_
  refine PortActions.bind (transcript_lift (keepPorts_option _)) fun count => ?_
  refine PortActions.bind (keepPorts_for _ _ fun _ acc => PortActions.bind (rules.switched _ _
    (flushes_round 3 acc.1 none) (PortActions.bind (sumcheckRoundPoly_ports ..) fun _ =>
      PortActions.bind rules.sample fun _ => PortActions.bind (transcript_lift (polyEval_ports ..)) fun _ =>
        PortActions.pure _) fun a => Mux.prod_ports (val _) (val _) a _) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (grindCheckIf_queue _ pos).bind fun _ =>
      SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind (keepPorts_list _ block) fun _ => PortActions.bind (grind _) fun _ =>
      PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.list_ports (val _)) (val _) a _) fun _ => ?_
  refine PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (any _).bind fun _ => (any _).bind fun _ =>
      (grindCheckIf_queue _ pos).bind fun _ => SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind rules.digest fun _ => PortActions.bind (keepPorts_list _ fun sel =>
      rules.switched sel _ flushes_sample rules.sample fun a => Mux.val_ports a sel _) fun _ =>
        PortActions.bind rules.scalar fun _ => PortActions.bind (grind _) fun _ =>
          PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.prod_ports (fun a b => Mux.vector_ports a _ b) (Mux.list_ports (val _)))
      (Mux.prod_ports (val _) (val _)) a _) fun _ => ?_
  refine PortActions.bind (queriesU_ports _ _) fun positions => ?_
  refine ite_ports (PortActions.bind (PortActions.pure _) fun _ => ?_)
    (PortActions.bind (transcript_lift (OneHot.new_ports ..)) fun _ => ?_)
  all_goals
    refine PortActions.bind (transcript_lift (eqKernel_ports _)) fun eq => ?_
    refine PortActions.bind (rules.switched _ _ flushes_sample rules.sample fun a => Mux.val_ports a _ _) fun _ => ?_
    refine PortActions.bind (transcript_lift (levelWeights_ports ..)) fun _ => ?_
    refine PortActions.bind (rows _ _ _ _ _ fun ws => ?_) fun _ => ?_
    · split
      · exact PortActions.bind (PortActions.pure _) fun _ => dot_ports _ _
      · exact PortActions.bind (keepPorts_list _ group_ports) fun _ => dot_ports _ _
    refine PortActions.bind (transcript_lift (coordinates_ports _ _)) fun _ => ?_
    refine ite_ports ?_ ?_
    all_goals repeat first
      | with_reducible apply PortActions.bind | intro _ | with_reducible apply transcript_lift
      | with_reducible apply PortActions.pure | with_reducible apply keepPorts_list
      | with_reducible apply keepPorts_for | with_reducible apply powers_ports | with_reducible apply dot_ports
      | exact transcript_lift (keepPorts_option _) | port_step

end VerifierCircuit.Proof
