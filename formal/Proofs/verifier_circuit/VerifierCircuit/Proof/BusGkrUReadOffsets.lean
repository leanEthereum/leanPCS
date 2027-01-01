module

public import VerifierCircuit.Proof.BusGkrURead
public import VerifierCircuit.Proof.WalkOffsetRounds

open LeanPCS

/-! # The offsets of the tree reads of the bus GKR of a range

Each scalar of a tree read has a cell and the offset zero (`paddedTree_offsets`), as the records of the GKR need. -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.Verifier.Compile

private def pad (padding : E) : Walk Val := do
  let ws ← (words padding).mapM fun limb => do
    let w ← Word.free limb
    modify fun t => { t with front := t.front.push w }
    return w
  pure (Val.fromLimbs ws)

private theorem nextScalarOr_eq (padding : E) : Transcript.nextScalarOr padding =
    get >>= fun t => (if t.reads then Transcript.next else pad padding) >>= fun v =>
      Transcript.observe v >>= fun _ => pure v := by
  unfold Transcript.nextScalarOr pad
  congr
  funext t
  split <;> simp only [bind_assoc]

private theorem nextScalarOr_wire (padding : E) :
    WalkReturns (Transcript.nextScalarOr padding) (fun v => v.cells.isSome ∧ v.offset = 0) := by
  rw [nextScalarOr_eq]
  refine WalkReturns.skip _ fun t => WalkReturns.bind ?_ fun v h => WalkReturns.skip _ fun _ => WalkReturns.pure h
  split
  · unfold Transcript.next
    iterate 3 (apply WalkReturns.skip; intro z)
    exact WalkReturns.pure ⟨rfl, rfl⟩
  · exact WalkReturns.skip _ fun _ => WalkReturns.pure ⟨rfl, rfl⟩

private theorem mapM_returns {α β : Type} {f : α → Walk β} {P : β → Prop} (each : ∀ x, WalkReturns (f x) P) :
    ∀ xs : List α, WalkReturns (xs.mapM f) (fun ys => ys.length = xs.length ∧ ∀ y ∈ ys, P y)
  | [] => WalkReturns.pure ⟨rfl, by simp⟩
  | x :: xs => by
    rw [List.mapM_cons]
    exact (each x).bind fun b hb => (mapM_returns each xs).bind fun bs hs =>
      WalkReturns.pure ⟨by simp [hs.1], List.forall_mem_cons.mpr ⟨hb, hs.2⟩⟩

/-- The children of one tree are `n` values with zero offsets. -/
theorem paddedTree_offsets (value : Val) (n : Nat) :
    WalkReturns (paddedTree value n) (fun xs => xs.length = n ∧ ZeroOffsets xs) := by
  unfold paddedTree
  exact WalkReturns.skip _ fun _ => (mapM_returns (fun _ => (nextScalarOr_wire _).imp fun _ h => h.2) _).imp
    fun _ h => ⟨by simpa using h.1, h.2⟩

end VerifierCircuit.Proof
