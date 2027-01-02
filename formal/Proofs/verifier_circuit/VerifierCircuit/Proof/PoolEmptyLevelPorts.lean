module

public import VerifierCircuit.Proof.PoolEmptyCursor
public import VerifierCircuit.Proof.PoolEmptyQueriesValues
public import VerifierCircuit.Proof.WhirLevelUForwardLevel
import VerifierCircuit.Proof.FinishFrontCoverage
import VerifierCircuit.Proof.FinishWhirUPorts
import Batteries.Control.Lemmas

/-! # The parts of a level at the empty proof

A level is its front (`levelFront`), its query slots, the equality table and the batching challenge
(`levelHead_front`), the rows of its tree and its end (`levelWalk_head`). For each instance of `TranscriptRulesU`, the
front, the back and the end keep the predicate of the instance, given a residual block and the guarded grind as in
`levelU_effect`. At the empty proof both steps keep the transcript that reads and has no proof byte left, so each
part keeps the values, ends allocated and keeps `EmptyCursor` (`step_empty`). The end returns the pool that it gets
(`levelEnd_pool`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.Compile hiding Word
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level FoldState)

/-- The part of a level before its query slots, which is the fold rounds, the last branch and the next branch. -/
def levelFront (state : FoldState) (slot : Level) (count : Nat) :
    Walk ((Val × List Val) × (List Val × Val) × (Digest × List Val) × Val × Val) := do
  let rounds ← (do
    let r ← Universal.switchedSumcheck state.claim 3 (List.replicate count (slot.active, none))
    pure (r.2, state.folds ++ r.1))
  let last ← Transcript.switched slot.last (List.replicate (4 * slot.blocks.length) (Val.constant 0), Val.constant 0)
    (residualStep slot.last slot.blocks)
  let next ← Transcript.switched slot.next
    ((state.root, List.replicate slot.ood.length (Val.constant 0)), Val.constant 0, last.2)
    (nextStep slot.next slot.ood)
  pure (rounds, last, next)

/-- A level before its opening is its front, its query slots, the equality table and the batching challenge. -/
theorem levelHead_front (state : FoldState) (slot : Level) (count : Nat) :
    levelHead state slot count = levelFront state slot count >>= fun f =>
      Universal.Whir.queries f.2.2.2.2 slot >>= fun positions => (do
        let eq ← liftM (Spec.VerifierCircuit.eqKernel (List.drop state.folds.length f.1.2))
        let lambda ← Transcript.switched slot.next (Val.constant 0) Transcript.sample
        pure ⟨f.1, f.2.1, f.2.2, positions, eq, lambda⟩) := by
  simp only [levelHead, levelFront, bind_assoc, pure_bind]

section

variable [inv : BuilderInvariant] [act : PortActions Walk] [rules : TranscriptRulesU inv act]

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The front of a level keeps the predicate of each instance of `TranscriptRulesU`, given a residual block and the
guarded grind. -/
theorem levelFront_ports
    (block : ∀ sel, PortsKept (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)))
    (grind : ∀ sel, PortsKept (Transcript.grindCheckIf sel LeanVM.Parameters.Whir.queryGrindingBits))
    (state : FoldState) (slot : Level) (count : Nat) : PortsKept (levelFront state slot count) := by
  have pos : 0 < LeanVM.Parameters.Whir.queryGrindingBits := by decide
  have any {P : Spec.VerifierCircuit.Sponge → Prop} {α : Type} (f : Walk α) :
    SpongePost P (fun _ => True) f := ⟨fun _ _ => trivial⟩
  have val (sel : Val) : ∀ a b : Val, PortsKept (Mux.mux a sel b) := fun a b => Mux.val_ports a sel b
  unfold levelFront residualStep nextStep
  refine PortActions.bind (PortActions.bind (switchedSumcheckU_ports _ _ _) fun _ => PortActions.pure _) fun _ => ?_
  refine PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (grindCheckIf_queue _ pos).bind fun _ =>
      SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind (keepPorts_list _ block) fun _ => PortActions.bind (grind _) fun _ =>
      PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.list_ports (val _)) (val _) a _) fun _ => ?_
  exact PortActions.bind (rules.switched _ _ ((any _).bind fun _ => (any _).bind fun _ => (any _).bind fun _ =>
      (grindCheckIf_queue _ pos).bind fun _ => SpongePost.bind flushes_sample fun _ => SpongePost.pure _)
    (PortActions.bind rules.digest fun _ => PortActions.bind (keepPorts_list _ fun sel =>
      rules.switched sel _ flushes_sample rules.sample fun a => Mux.val_ports a sel _) fun _ =>
        PortActions.bind rules.scalar fun _ => PortActions.bind (grind _) fun _ =>
          PortActions.bind rules.sample fun _ => PortActions.pure _)
    fun a => Mux.prod_ports (Mux.prod_ports (fun a b => Mux.vector_ports a _ b) (Mux.list_ports (val _)))
      (Mux.prod_ports (val _) (val _)) a _) fun _ => PortActions.pure _

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The equality table and the batching challenge of a level keep the predicate. -/
theorem levelBack_ports {β : Type} (folds : List Val) (next : Val) (k : List Val → Val → β) :
    PortsKept (do
      let eq ← liftM (Spec.VerifierCircuit.eqKernel folds)
      let lambda ← Transcript.switched next (Val.constant 0) Transcript.sample
      pure (k eq lambda) : Walk β) :=
  PortActions.bind (transcript_lift (eqKernel_ports _)) fun _ =>
    PortActions.bind (rules.switched _ _ flushes_sample rules.sample fun a => Mux.val_ports a _ _) fun _ =>
      PortActions.pure _

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
include act rules in
/-- The part of a level after its opening keeps the predicate. -/
theorem levelEnd_ports (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val)
    (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : Universal.Merkle.Pool) :
    PortsKept (levelEnd state slot logN claim folds residual root ood value lambda positions values pool) := by
  unfold levelEnd
  refine PortActions.bind (transcript_lift (coordinates_ports _ _)) fun _ => ite_ports ?_ ?_
  all_goals repeat first
    | with_reducible apply PortActions.bind | intro _ | with_reducible apply transcript_lift
    | with_reducible apply PortActions.pure | with_reducible apply keepPorts_list
    | with_reducible apply keepPorts_for | with_reducible apply powers_ports | with_reducible apply dot_ports
    | exact transcript_lift (keepPorts_option _) | port_step

-- The declaration holds for each instance of its classes, not only for the global instance.
set_option linter.concreteInstances false in
omit act rules in
/-- The fold of a row keeps the ports. -/
theorem rowFold_kept (k : Nat) (eq : List Val) (ws : List Word) : PortsKept (rowFold k eq ws) := by
  unfold rowFold
  split
  · exact PortActions.bind (PortActions.pure _) fun _ => dot_ports _ _
  · exact PortActions.bind (keepPorts_list _ fun g => by repeat port_step) fun _ => dot_ports _ _

end

section

attribute [local instance] emptyCursorActions

/-- The guarded grind keeps the empty cursor. -/
private theorem grindCheckIf_cursor (sel : Val) (n : Nat) : PortsKept (Transcript.grindCheckIf sel n) := by
  by_cases whole : sel = .constant 1 ∨ n = 0
  · simp only [Transcript.grindCheckIf, whole, ↓reduceIte]; exact grind_cursor n
  constructor; intro s b t u x h run
  by_cases hn : n ≤ 64
  swap
  · simp [Transcript.grindCheckIf, whole, guard, hn, StateT.run_failure, Option.failure_eq_none] at run
  simp only [Transcript.grindCheckIf, whole, guard, hn, ↓reduceIte, pure_bind] at run
  obtain ⟨y, p, c, read, rest⟩ := seqWalk (f := Transcript.next) run
  have hp := next_cursor.run h read
  simp only [StateT.run_bind, StateT.run_get, StateT.run_set, StateT.run_monadLift, pure_bind, bind_assoc] at rest
  obtain ⟨⟨⟨j, q⟩, a⟩, -, done⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨⟨bs, a'⟩, -, done⟩ := Option.bind_eq_some_iff.mp done
  obtain ⟨⟨⟨_, u'⟩, b'⟩, loop, done⟩ := Option.bind_eq_some_iff.mp done
  cases done
  exact (keepPorts_for (m := Walk) _ _ fun _ _ => PortActions.bind (WalkPost.liftBuild fun h _ => h) fun _ =>
    PortActions.pure _).run (show EmptyCursor _ {p with sponge := q} from hp) loop

/-- A residual block keeps the empty cursor. -/
private theorem block_cursor (sel : Val) :
    PortsKept (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)) :=
  switched_cursor sel _ (keepPorts_list _ fun _ => scalar_cursor)

end

/-- A walk step that keeps the allocation and the empty cursor keeps the values, ends allocated and keeps the empty
cursor. -/
theorem step_empty {α : Type} {f : Walk α}
    (alloc : @PortsKept Walk _ (instPortActionsWalk (inv := allocatedKept)) _ f)
    (clean : @PortsKept Walk _ (preserving EmptyCursor) _ f) {s b : Builder} {t u : Transcript} {a : α}
    (hs : Allocated s) (cursor : EmptyCursor s t) (run : (f.run t).run s = some ((a, u), b)) :
    Keeps s b ∧ Allocated b ∧ EmptyCursor b u :=
  have kept := @KeepsPorts.eq allocatedKept _ _ (alloc t) _ _ _ run
  ⟨kept.1, kept.2 hs, clean.run cursor run⟩

/-- A residual block keeps the values and the allocation. -/
private theorem block_kept (sel : Val) : @PortsKept Walk _ (instPortActionsWalk (inv := allocatedKept)) _
    (Transcript.switched sel (List.replicate 4 (Val.constant 0)) (Transcript.nextScalars 4)) :=
  let _ : BuilderInvariant := allocatedKept
  switched_ports sel _ (keepPorts_list _ fun _ => scalar_ports) fun a =>
    Mux.list_ports (fun x y => Mux.val_ports x sel y) a _

/-- The front of a level keeps the values, ends allocated and keeps the empty cursor. -/
theorem levelFront_empty (state : FoldState) (slot : Level) (count : Nat) {s b : Builder} {t u : Transcript}
    {a : (Val × List Val) × (List Val × Val) × (Digest × List Val) × Val × Val} (hs : Allocated s)
    (cursor : EmptyCursor s t) (run : ((levelFront state slot count).run t).run s = some ((a, u), b)) :
    Keeps s b ∧ Allocated b ∧ EmptyCursor b u :=
  step_empty (levelFront_ports (inv := allocatedKept) (act := instPortActionsWalk (inv := allocatedKept)) block_kept
    (fun sel => grindCheckIf_ports sel _) _ _ _)
    (levelFront_ports (inv := allocatedKept) (act := preserving EmptyCursor) block_cursor
      (fun sel => grindCheckIf_cursor sel _) _ _ _) hs cursor run

/-- The query slots of a level keep the values, end allocated and keep the empty cursor. -/
theorem queries_empty (first : Val) (slot : Level) {s b : Builder} {t u : Transcript} {a : List Val}
    (hs : Allocated s) (cursor : EmptyCursor s t) (run : ((Universal.Whir.queries first slot).run t).run s =
      some ((a, u), b)) :
    Keeps s b ∧ Allocated b ∧ EmptyCursor b u :=
  step_empty (queriesU_ports (inv := allocatedKept) (act := instPortActionsWalk (inv := allocatedKept)) _ _)
    (queriesU_ports (inv := allocatedKept) (act := preserving EmptyCursor) _ _) hs cursor run

/-- The equality table and the batching challenge of a level keep the values, end allocated and keep the empty
cursor. -/
theorem levelBack_empty {β : Type} (folds : List Val) (next : Val) (k : List Val → Val → β) {s b : Builder}
    {t u : Transcript} {a : β} (hs : Allocated s) (cursor : EmptyCursor s t)
    (run : ((do
      let eq ← liftM (Spec.VerifierCircuit.eqKernel folds)
      let lambda ← Transcript.switched next (Val.constant 0) Transcript.sample
      pure (k eq lambda) : Walk β).run t).run s = some ((a, u), b)) :
    Keeps s b ∧ Allocated b ∧ EmptyCursor b u :=
  step_empty (levelBack_ports (inv := allocatedKept) (act := instPortActionsWalk (inv := allocatedKept)) folds next k)
    (levelBack_ports (inv := allocatedKept) (act := preserving EmptyCursor) folds next k) hs cursor run

/-- The part of a level after its opening keeps the values, ends allocated and keeps the empty cursor. -/
theorem levelEnd_empty (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val)
    (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : Universal.Merkle.Pool) {s b : Builder} {t u : Transcript} {a : FoldState × Universal.Merkle.Pool}
    (hs : Allocated s) (cursor : EmptyCursor s t)
    (run : ((levelEnd state slot logN claim folds residual root ood value lambda positions values pool).run t).run s =
      some ((a, u), b)) :
    Keeps s b ∧ Allocated b ∧ EmptyCursor b u :=
  step_empty (levelEnd_ports (inv := allocatedKept) (act := instPortActionsWalk (inv := allocatedKept)) state slot
    logN claim folds residual root ood value lambda positions values pool)
    (levelEnd_ports (inv := allocatedKept) (act := preserving EmptyCursor) state slot logN claim folds residual root
      ood value lambda positions values pool) hs cursor run

/-- The part of a level after its opening returns the pool that it gets. -/
theorem levelEnd_pool (state : FoldState) (slot : Level) (logN : Nat) (claim : Val) (folds residual : List Val)
    (root : Digest) (ood : List Val) (value lambda : Val) (positions values : List Val)
    (pool : Universal.Merkle.Pool) :
    WalkReturns (levelEnd state slot logN claim folds residual root ood value lambda positions values pool)
      (·.2 = pool) := by
  have sums (claim : Val) (glued : List Spec.VerifierCircuit.Whir.Glued) (normalized : List (List Val)) :
      WalkReturns (levelSums state slot.last claim root folds glued residual values normalized pool) (·.2 = pool) :=
    WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.pure rfl
  rw [levelEnd_split]
  refine WalkReturns.skip _ fun normalized => ?_
  split
  · iterate 7 refine WalkReturns.skip _ fun _ => ?_
    exact sums _ _ _
  · exact sums _ _ _

end VerifierCircuit.Proof
