module

public import VerifierCircuit.Proof.FinishWhirUClassesLevelRows
public import VerifierCircuit.Proof.KeccakUSponge
public import VerifierCircuit.Proof.WhirLevelURecordsSteps

/-! # Copy classes of a WHIR level of a range

The condition that a level folds with the constant one as its selector (`FoldsAt`), and the steps of a level that
keep the classes of the input words. These are a loop that ends in its last step (`InputWalk.loopLast`), a switched
fold round (`roundU_classes`) and the one-hot of one entry (`oneHotFixed`). `levelU_frontClasses` makes a level from
them.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (FoldState Openings Ladder)
open Pins.Front (lift_run)
attribute [local instance] growthInvariant

/-- Level `level` of the ladder has a fold round, and its selector is the constant one. -/
def FoldsAt (ladder : Ladder) (level : Nat) : Prop :=
  (∀ slot ∈ ladder.levels[level]?, slot.active = .constant 1) ∧
    ∀ top ∈ ladder.top, ∀ count ∈ top.folds[level]?, 0 < count

/-- A loop from `I` whose steps go from `I` to `J` ends in `J`, or it has no steps. -/
theorem InputWalk.loopLast {α β : Type} {s : Builder} {tr : Transcript} (xs : List α) (init : β)
    (step : α → β → Walk (ForInStep β)) (I J : β → Transcript → Builder → Prop) (hs : ForestReady s)
    (initial : I init tr s) (weaker : ∀ x u b, J x u b → I x u b)
    (body : ∀ a ∈ xs, ∀ x u b, ForestReady b → I x u b → InputWalk b u (step a x)
      (fun out v t => match out with | .yield x | .done x => J x v t)) :
    InputWalk s tr (forIn xs init step) (fun x u b => J x u b ∨ xs = [] ∧ x = init ∧ u = tr ∧ b = s) := by
  cases xs with
  | nil => exact InputWalk.pure (.inr ⟨rfl, rfl, rfl, rfl⟩)
  | cons a xs =>
    rw [List.forIn_cons]
    refine (body a (by simp) init tr s hs initial).bind fun out u b g h => ?_
    cases out with
    | done x => exact InputWalk.pure (.inl h)
    | yield x =>
      exact (InputWalk.loop xs x step J (g.forest hs) h fun a m x u b hb hx =>
        body a (.tail _ m) x u b hb (weaker x u b hx)).imp fun _ _ _ _ h => .inl h

/-- A switched fold round keeps the classes of the input words and a ready queue with no retained challenge, and gives a
claim of a data value with no offset. -/
theorem roundU_classes (sel claim : Val) {s : Builder} {tr : Transcript} (hs : ForestReady s)
    (queue : QueueReady tr.sponge) (clear : tr.sponge.ground = none)
    (old : sel = .constant 1 ∨ DataValue s claim ∧ claim.offset = 0) :
    InputWalk s tr (Transcript.switched sel (Val.constant 0, claim) (sumcheckRound 3 claim none))
      (fun p u b => QueueReady u.sponge ∧ u.sponge.ground = none ∧ DataValue b p.2 ∧ p.2.offset = 0) :=
  ⟨fun run =>
    let ⟨g, k, q, d, z⟩ := (computed_switchedRound sel claim hs queue old).run run
    ⟨g, k, q, (switched_ground sel _ ((round_clear 3 claim none).imp (fun _ h => h) fun _ h => h.2)).run run clear,
      d, z⟩⟩

/-- The one-hot of one entry changes no builder and has no cells. -/
theorem oneHotFixed (l : Nat) {s t : Builder} {o : OneHot} (run : (OneHot.new l l l).run s = some (o, t)) :
    t = s ∧ ∀ v ∈ o.entries, v.cells = none := by
  have w : LeanVM.log2Ceil 1 = 0 := by decide
  simp [OneHot.new, booleans, eqKernel, w, groupsOfThree] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨rfl, by simp [Val.constant]⟩
