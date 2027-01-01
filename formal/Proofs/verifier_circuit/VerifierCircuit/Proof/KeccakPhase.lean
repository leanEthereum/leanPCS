module

public import VerifierCircuit.Proof.BusRowSizes
public import VerifierCircuit.Proof.KeccakClaimBounds
public import VerifierCircuit.Proof.KeccakWalk

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout tables opKeccak keccakOut keccakInw keccakOutputWords keccakInputWords)

private theorem get_bound {α : Type} (xs : List α) (d : α) {i : Nat} (hi : i<xs.length) : xs.getD i d = xs[i] := by
  simp [List.getD,List.getElem?_eq_getElem hi]

theorem columnWindow (xs : List E) (start n : Nat) (fit : start+n ≤ xs.length) :
    (xs.drop start).take n = (List.range n).map (fun j => xs.getD (start+j) 0) := by
  apply List.ext_getElem (by simp; omega)
  intro j hj hj'
  have jn : j<n := by simpa using hj'
  simp only [List.getElem_take,List.getElem_drop,List.getElem_map,List.getElem_range]
  exact (get_bound xs 0 (show start+j<xs.length by omega)).symm

end VerifierCircuit.Proof
