module

public import VerifierCircuit.Proof.WalkSwitchLeaves
public import VerifierCircuit.Proof.WalkRoundAllocation

/-! # The tree reads of the bus GKR of a range

The children of one tree in a step of the universal GKR are `n` scalars read with padding (`paddedTree`). Where the
transcript reads proof bytes they are `n` read scalars, and inside an inactive step the value of the tree, then ones.
They record for any hints (`paddedTree_stage`) and the stock program reads them as `n` scalars (`paddedTree_stock`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

/-- One tree's children of a GKR step as `n` padded scalars. Inside an inactive step they are the value of the tree,
then ones. -/
def paddedTree (value : Val) (n : Nat) : Walk (List Val) := do
  let v ← value.value
  let padding := fun (k : Nat) => if k = 0 then v else 1
  (List.range n).mapM fun k => Transcript.nextScalarOr (padding k)

/-- The children of one tree are `n` bounded values. -/
theorem paddedTree_stage {s : Builder} {t : Transcript} (hs : Allocated s) (ht : Ready t s) (value : Val) (n : Nat) :
    Stage s t (paddedTree value n) (fun xs b => ListBound xs b ∧ xs.length = n) := by
  have hint : Replay s value.value (fun _ _ => True) :=
    ⟨_, s, rfl, hs, ⟨le_rfl, fun _ _ => rfl, fun _ => Iff.rfl, fun _ _ => id⟩, trivial⟩
  unfold paddedTree
  apply (Stage.liftBuild ht hint).bind
  intro v u b hb _ hu _
  exact (Stage.mapList_length (List.range n) hb hu fun _ _ _ _ hc _ hq => nextScalarOr_stage hc hq _).imp
    fun _ _ _ _ h => ⟨h.1, h.2.1, by simpa using h.2.2⟩

private theorem mapM_stock {α : Type} (w : Word → UInt64) {f : α → Walk Val}
    (hf : ∀ a, WalkReads w (f a) VerifierProgram.readScalar (eval w)) :
    ∀ xs : List α, WalkReads w (xs.mapM f) (VerifierProgram.readScalars xs.length) (List.map (eval w))
  | [] => WalkReads.ret rfl
  | x :: xs => by
    rw [List.mapM_cons]
    exact (hf x).bind fun _ => (mapM_stock w hf xs).bind fun _ => WalkReads.ret rfl

/-- From any transcript, the stock program reads the `n` scalars of the new front words. -/
theorem paddedTree_stock (w : Word → UInt64) (h : BaseWords w) (value : Val) (n : Nat) :
    WalkReads w (paddedTree value n) (VerifierProgram.readScalars n) (List.map (eval w)) := by
  unfold paddedTree
  apply WalkReads.letValue (v := fun _ => ()) (b := ()) (fun _ => VerifierProgram.readScalars n)
    ⟨fun run raw => by cases run; exact ⟨raw, rfl⟩⟩
  intro v
  simpa using mapM_stock w (fun k => nextScalarOr_stock w h _) (List.range n)

/-- The tree read keeps the units and the reads flag. -/
theorem KeepsUnits.paddedTree (value : Val) (n : Nat) : KeepsUnits (paddedTree value n) :=
  (KeepsUnits.lift _).bind fun _ => KeepsUnits.mapM (fun _ => KeepsUnits.nextScalarOr _) _

end VerifierCircuit.Proof
