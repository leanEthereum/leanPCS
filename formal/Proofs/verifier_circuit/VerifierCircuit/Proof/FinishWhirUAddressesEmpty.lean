module

public import VerifierCircuit.Proof.FinishWhirUPorts
import Batteries.Control.Lemmas

/-! # WHIR ends with no pending value

A switched step from a sponge with no pending value ends with none where its step does at the constant one. At a
selector that is not a constant, the selection of the sponge keeps the pending tags of the start sponge
(`switched_empty`). Each switched step of a level whose step reads a value ends with a sample. These are the fold
rounds, the last branch after its residual blocks, the next branch and the switched samples. So a level
(`levelU_empty`), the checks after the levels (`lastU_empty`) and `verifyWhir` (`verifyWhirU_empty`) keep an empty
queue, for any hints, where the Merkle opening keeps it.
-/

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.Universal Spec.VerifierCircuit.Universal.Whir

/-- A walk from a sponge with no pending value ends with none. -/
abbrev EmptyQueueKept {α : Type} (f : Walk α) : Prop := SpongePost (·.pending = []) (·.pending = []) f

/-- The walks that keep an empty queue, as port actions, for the list and loop rules of `FinishPortActions`. -/
@[instance_reducible] def emptyQueueActions : PortActions Walk where
  keeps := EmptyQueueKept
  pure := SpongePost.pure
  bind := SpongePost.bind

theorem Flushes.emptyQueue {α : Type} {f : Walk α} (h : Flushes f) : EmptyQueueKept f :=
  ⟨fun hp run => h.run ⟨by simp [hp], fun _ => hp⟩ run⟩

/-- A switched step keeps an empty queue where its step does at the constant one. -/
theorem switched_empty {α : Type} [Mux α] (sel : Val) (keep : α) {step : Walk α}
    (h : sel = .constant 1 → EmptyQueueKept step) : EmptyQueueKept (Transcript.switched sel keep step) := by
  constructor; intro s b t u x ht run
  by_cases one : sel = .constant 1
  · subst one; rw [switched_one] at run; exact (h rfl).run ht run
  by_cases zero : sel = .constant 0
  · subst zero; rw [switched_zero] at run; cases run; exact ht
  obtain ⟨y, v, c, sp, d, -, hs, -, rfl⟩ := switched_run one zero run
  exact (Mux.sponge_run hs).2.1 ht

private theorem guard_empty (p : Prop) [Decidable p] : EmptyQueueKept (guard (f := Walk) p) := by
  unfold guard
  split
  · exact SpongePost.pure ()
  · exact ⟨fun _ run => by simp [Option.failure_eq_none] at run⟩

/-- The query slots keep an empty queue. -/
theorem queriesU_empty (first : Val) (level : Level) : EmptyQueueKept (queries first level) := by
  let _ : PortActions Walk := emptyQueueActions
  change PortsKept (queries first level)
  unfold queries
  repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
    | exact switched_empty _ _ fun _ => flushes_sample.emptyQueue
    | with_reducible apply keepPorts_list | with_reducible apply keepPorts_for | exact SpongePost.lift _ | split

/-- The rows keep an empty queue where the Merkle opening does. -/
theorem rows_empty {merkle : Openings}
    (opens : ∀ pool tree positions rowWords leafWords fold,
      EmptyQueueKept (merkle.open pool tree positions rowWords leafWords fold))
    (pool : merkle.Pool) (tree : Merkle.Tree) (positions : List Val) (rowWords : OneHot) (leafWords : Nat)
    (fold : List Word → Build Val) : EmptyQueueKept (rows merkle pool tree positions rowWords leafWords fold) :=
  switched_empty _ _ fun _ => opens ..

/-- A level keeps an empty queue where the Merkle opening does. -/
theorem levelU_empty {merkle : Openings}
    (opens : ∀ pool tree positions rowWords leafWords fold,
      EmptyQueueKept (merkle.open pool tree positions rowWords leafWords fold))
    (state : FoldState) (pool : merkle.Pool) (ladder : Ladder) (level : Nat) :
    EmptyQueueKept (state.level merkle pool ladder level) := by
  have pos : 0 < Spec.Verifier.Whir.queryGrindingBits := by decide
  have any {P : Sponge → Prop} {α : Type} (f : Walk α) : SpongePost P (fun _ => True) f := ⟨fun _ _ => trivial⟩
  let _ : PortActions Walk := emptyQueueActions
  change PortsKept (state.level merkle pool ladder level)
  unfold FoldState.level
  dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  refine PortActions.bind (SpongePost.lift _) fun top => ?_
  refine PortActions.bind (SpongePost.lift _) fun slot => ?_
  refine PortActions.bind (SpongePost.lift _) fun count => ?_
  refine PortActions.bind (keepPorts_for _ _ fun _ acc => PortActions.bind (switched_empty _ _ fun _ =>
    (flushes_round 3 acc.1 none).emptyQueue) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (switched_empty _ _ fun _ => Flushes.emptyQueue ((any _).bind fun _ =>
    (grindCheckIf_queue _ pos).bind fun _ => SpongePost.bind flushes_sample fun _ => SpongePost.pure _)) fun _ => ?_
  refine PortActions.bind (switched_empty _ _ fun _ => Flushes.emptyQueue ((any _).bind fun _ =>
    (any _).bind fun _ => (any _).bind fun _ => (grindCheckIf_queue _ pos).bind fun _ =>
      SpongePost.bind flushes_sample fun _ => SpongePost.pure _)) fun _ => ?_
  refine PortActions.bind (queriesU_empty _ _) fun positions => ?_
  repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
    | exact switched_empty _ _ fun _ => flushes_sample.emptyQueue
    | exact rows_empty opens ..
    | with_reducible apply keepPorts_list | with_reducible apply keepPorts_for | exact SpongePost.lift _ | split

/-- The checks after the levels keep an empty queue. -/
theorem lastU_empty (state : FoldState) (opening : Universal.Opening) :
    EmptyQueueKept (state.last opening) := by
  let _ : PortActions Walk := emptyQueueActions
  change PortsKept (state.last opening)
  unfold FoldState.last switchedSumcheck
  dsimp only
  repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply PortActions.pure
    | exact switched_empty _ _ fun _ => (flushes_round _ _ _).emptyQueue
    | with_reducible apply keepPorts_for | exact SpongePost.lift _

/-- WHIR from a sponge with no pending value ends with none, for any hints, where the Merkle opening keeps an empty
queue. -/
theorem verifyWhirU_empty {merkle : Openings}
    (opens : ∀ pool tree positions rowWords leafWords fold,
      EmptyQueueKept (merkle.open pool tree positions rowWords leafWords fold))
    (opening : Universal.Opening) : EmptyQueueKept (verifyWhir merkle opening) := by
  let _ : PortActions Walk := emptyQueueActions
  change PortsKept (verifyWhir merkle opening)
  unfold verifyWhir
  refine PortActions.bind (guard_empty _) fun _ => PortActions.bind (keepPorts_fold _ _ fun ⟨state, pool⟩ level =>
    levelU_empty opens state pool _ level) fun ⟨state, pool⟩ => ?_
  exact PortActions.bind (lastU_empty state opening) fun _ => PortActions.bind (SpongePost.lift _) fun _ =>
    PortActions.bind (SpongePost.lift _) fun _ => PortActions.pure _

end VerifierCircuit.Proof
