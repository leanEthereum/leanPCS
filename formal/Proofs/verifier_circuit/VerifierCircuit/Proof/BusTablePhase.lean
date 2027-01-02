module

public import Spec.Verifier.Lib
public import VerifierCircuit.Proof.BusBalanceBounds
public import VerifierCircuit.Proof.BusTableWalk

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables)

theorem powers_sized_replay {s : Builder} (hs : Allocated s) (r : Val) (hr : ValBound r s) (n : Nat) :
    Replay s (powers r n) (fun xs b => ListBound xs b ∧ xs.length=n) := by
  let step := fun (p : Val × Array Val) (_ : Nat) => do
    return (← p.1.mul r,p.2.push p.1)
  have go (xs : List Nat) {b : Builder} (hb : Allocated b) (br : ValBound r b) (v : Val) (arr : Array Val)
      (hv : ValBound v b) (harr : ListBound arr.toList b) :
      Replay b (xs.foldlM step (v,arr)) (fun p d => ListBound p.2.toList d ∧ p.2.size=arr.size+xs.length) := by
    induction xs generalizing b v arr with
    | nil => exact Replay.pure hb ⟨harr,by simp⟩
    | cons x xs ih =>
      simp only [List.foldlM_cons,step,bind_assoc,pure_bind]
      apply (mul_replay hb v r hv br).bind
      intro next d hd bd hnext
      apply (ih hd (br.lift bd) next (arr.push v) hnext ?_).imp
      · rintro p e _ _ ⟨h,size⟩
        exact ⟨h,by simp at size ⊢; omega⟩
      · intro y hy
        rcases List.mem_append.mp (show y ∈ arr.toList ++ [v] by simpa using hy) with hit | single
        · exact (harr y hit).lift bd
        · exact (List.mem_singleton.mp single) ▸ hv.lift bd
  have loop := forIn_fold (m := Build) step (List.range' 0 n) (.constant 1,#[])
  simp only [step,bind_assoc,pure_bind] at loop
  simp only [powers,Std.Legacy.Range.forIn_eq_forIn_range',Std.Legacy.Range.size,Nat.sub_zero,Nat.add_sub_cancel,
      Nat.div_one,loop]
  apply (go _ hs hr (.constant 1) #[] (fun _ e => by cases e) (by intro _ h; contradiction)).bind
  exact fun p b hb _ h => Replay.pure hb ⟨h.1,by simpa using h.2⟩

theorem powers_replay {s : Builder} (hs : Allocated s) (r : Val) (hr : ValBound r s) (n : Nat) :
    Replay s (powers r n) ListBound := (powers_sized_replay hs r hr n).imp fun _ _ _ _ h => h.1

end VerifierCircuit.Proof
