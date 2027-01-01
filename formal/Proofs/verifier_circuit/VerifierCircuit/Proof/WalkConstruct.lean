module

public import VerifierCircuit.Proof.WalkForwardAnnounced

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.Keccak Spec.VerifierCircuit Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (Layout tables)
open LeanPCS.Spec.Verifier.Whir (Level)
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)

private theorem floorAt {hs fs : List Nat} (ok : List.Forall₂ (fun h f => f≤h ∧ h<64) hs fs) (i : Nat) :
    fs.getD i 0≤hs.getD i 0 := by
  induction ok generalizing i with
  | nil => simp [List.getD]
  | cons pair _ ih => cases i with
    | zero => exact pair.1
    | succ i => exact ih i

theorem fixed_keccak_height {sh : Shape} {code : List K} {l : Layout} (fixed : sh.layout code=some l) :
    4≤l.tableLogHeights[Spec.Verifier.opKeccak]! := by
  obtain ⟨heights,_,_,_⟩ := recordedLayout fixed
  obtain ⟨_,len,ok,_⟩ := fixed_rows_valid fixed
  rw [heights]
  have fit : Spec.Verifier.opKeccak<sh.tableLogHeights.length := by rw [len]; decide
  have h := floorAt ok Spec.Verifier.opKeccak
  simp only [List.getD,List.getElem?_eq_getElem fit,Option.getD_some] at h
  change 4≤sh.tableLogHeights[Spec.Verifier.opKeccak]! 
  rw [getElem!_pos sh.tableLogHeights Spec.Verifier.opKeccak fit]
  exact le_trans (by decide : 4≤Spec.Verifier.tableLogFloors.getD Spec.Verifier.opKeccak 0) h

end VerifierCircuit.Proof
