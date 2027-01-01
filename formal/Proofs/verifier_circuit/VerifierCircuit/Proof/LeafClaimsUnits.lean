module

public import VerifierCircuit.Proof.WalkRunU
public import LeanPCS.Spec.VerifierCircuit.Universal.Merkle
import all Init.Control.State

open LeanPCS

/-! # The Merkle opening on the pool keeps the units

`Universal.Merkle.open` reads its paths from the back and runs builder steps. It appends no unit and keeps the reads
flag (`open_keepsUnits`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

private theorem keepsUnits_failure {α : Type} : KeepsUnits (failure : Walk α) :=
  ⟨fun run => by simp [StateT.run, StateT.failure, failure] at run⟩

private theorem keepsUnits_get {α : Type} {f : Transcript → Walk α} (h : ∀ t, KeepsUnits (f t)) :
    KeepsUnits (get >>= f) :=
  ⟨fun {_ _ t _ _} run => by
    rw [StateT.run_bind, StateT.run_get, pure_bind] at run
    exact (h t).run run⟩

private theorem keepsUnits_guard (p : Prop) [Decidable p] : KeepsUnits (guard p : Walk Unit) := by
  unfold _root_.guard; split
  · exact KeepsUnits.pure _
  · exact keepsUnits_failure

theorem readPaths_keepsUnits (sorted : List Nat) (height row leaf : Nat) :
    KeepsUnits (Merkle.readPaths sorted height row leaf) := by
  unfold Merkle.readPaths
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero,
    Nat.add_sub_cancel, Nat.div_one]
  repeat first
    | exact KeepsUnits.pure _ | exact keepsUnits_failure | exact KeepsUnits.read _ _ | exact keepsUnits_guard _
    | apply KeepsUnits.forIn | apply KeepsUnits.mapM | apply KeepsUnits.bind | intro _ | split

theorem open_keepsUnits (pool : Universal.Merkle.Pool) (tree : Universal.Merkle.Tree) (queries : List Val)
    (rowWords : OneHot) (leafWords : Nat) (fold : List Word → Build Val) :
    KeepsUnits (Universal.Merkle.open pool tree queries rowWords leafWords fold) := by
  unfold Universal.Merkle.open Universal.Merkle.entries Universal.Merkle.readPaths
  refine ((KeepsUnits.mapM (fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _) _).bind
    fun _ => (keepsUnits_get fun t => ?_).bind fun _ => (KeepsUnits.lift _).bind fun _ => KeepsUnits.pure _).bind
    fun _ => KeepsUnits.lift _
  split
  · exact KeepsUnits.pure _
  · exact readPaths_keepsUnits _ _ _ _

end VerifierCircuit.Proof
