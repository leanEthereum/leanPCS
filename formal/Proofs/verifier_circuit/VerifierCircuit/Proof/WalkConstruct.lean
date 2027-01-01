module

public import VerifierCircuit.Proof.WalkForwardAnnounced

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit LeanVM.Protocol.Compile
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout tables)
open LeanVM.Parameters.Whir (Level)
open LeanVM.Semantics (LeanIsaProgram)
open LeanVM (bytecodeWords)

private theorem floorAt {hs fs : List Nat} (ok : List.Forall₂ (fun h f => f≤h ∧ h<64) hs fs) (i : Nat) :
    fs.getD i 0≤hs.getD i 0 := by
  induction ok generalizing i with
  | nil => simp [List.getD]
  | cons pair _ ih => cases i with
    | zero => exact pair.1
    | succ i => exact ih i

theorem fixed_keccak_height {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code=some l) :
    4≤l.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! := by
  obtain ⟨heights,_,_,_⟩ := recordedLayout fixed
  obtain ⟨_,len,ok,_⟩ := fixed_rows_valid fixed
  rw [heights]
  have fit : LeanVM.Protocol.Verifier.opKeccak<sh.tableLogHeights.length := by rw [len]; decide
  have h := floorAt ok LeanVM.Protocol.Verifier.opKeccak
  simp only [List.getD,List.getElem?_eq_getElem fit,Option.getD_some] at h
  change 4≤sh.tableLogHeights[LeanVM.Protocol.Verifier.opKeccak]! 
  rw [getElem!_pos sh.tableLogHeights LeanVM.Protocol.Verifier.opKeccak fit]
  exact le_trans (by decide : 4≤LeanVM.Protocol.Verifier.tableLogFloors.getD LeanVM.Protocol.Verifier.opKeccak 0) h

end VerifierCircuit.Proof
