module

public import VerifierCircuit.Proof.LeafSelectedChecked

public import VerifierCircuit.Proof.WhirFold
public import VerifierCircuit.Proof.WalkSwitch
public import Spec.VerifierCircuit.Universal.Merkle
public import Spec.VerifierCircuit.Universal.Whir
public import VerifierCircuit.Proof.WalkFolds
import VerifierCircuit.Proof.ComposePinsFrontRead
import Batteries.Control.Lemmas

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit
open Pins.Front (build_bind walk_bind lift_run)
open Spec.VerifierCircuit.Universal.Merkle
open Spec.VerifierCircuit.Universal.Whir (levelWeights)

/-- The equality table bounds the number of weights, even for an empty mask. -/
theorem weights_length_le {o : OneHot} {eq factors : List Val} {s b : Builder}
    (run : (levelWeights 0 o eq).run s = some (factors,b)) : factors.length ≤ eq.length := by
  simp only [levelWeights, ↓reduceIte] at run
  obtain ⟨mask,_,_,steps⟩ := build_bind run
  rw [mapM_run_length _ _ steps, List.length_zip]
  exact Nat.min_le_left _ _

/-- The first entry runs its fold even if its value is subsequently discarded by a mux. -/
private theorem opening_width {pool : Pool} {tree : Tree} {qs : List Val} {es : List Entry}
    {o : OneHot} {factors : List Val} {s b : Builder} {r}
    (run : (opening pool tree qs es o (rowFold 0 factors)).run s = some (r,b)) :
    o.high = factors.length := by
  unfold opening at run
  obtain ⟨_,_,guarded,run⟩ := build_bind run
  obtain ⟨⟨ne,len⟩,_⟩ := guard_run guarded
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,_,run⟩ := build_bind run
  obtain ⟨_,_,loop,_⟩ := build_bind run
  cases es with
  | nil => exact False.elim (ne (List.length_eq_zero_iff.mp (by simpa using len.symm)))
  | cons e es =>
    simp only [List.zip_cons_cons, List.foldlM_cons] at loop
    obtain ⟨_,_,first,_⟩ := build_bind loop
    obtain ⟨_,_,_,first⟩ := build_bind first
    obtain ⟨row,_,leafRun,first⟩ := build_bind first
    have size := (LeafSelected.rawLeaf_length e.path o).run leafRun
    obtain ⟨_,_,_,first⟩ := build_bind first
    obtain ⟨_,_,foldRun,_⟩ := build_bind first
    simp only [rowFold, ↓reduceIte, pure_bind, dot] at foldRun
    obtain ⟨_,_,check,_⟩ := build_bind foldRun
    simpa [size] using (guard_run check).1.symm

/-- A switched opening which runs imposes the dot length check on all allocated lanes. -/
theorem rows_width {pool : Pool} {tree : Tree} {qs : List Val} {o : OneHot} {factors : List Val}
    {s b : Builder} {tr u : Transcript} {r} (ne : tree.active ≠ .constant 0)
    (run : ((Universal.Whir.rows openings pool tree qs o (rowFold 0 factors)).run tr).run s = some ((r,u),b)) :
    o.high = factors.length := by
  have take {t t' : Transcript} {z : Builder} {v}
      (h : ((Universal.Merkle.open pool tree qs o (rowFold 0 factors)).run t).run s = some ((v,t'),z)) :
      o.high = factors.length := by
    unfold Universal.Merkle.open at h
    obtain ⟨⟨_,_⟩,_,_,_,last⟩ := walk_bind h
    exact opening_width (lift_run last).1
  unfold Universal.Whir.rows at run
  by_cases one : tree.active = .constant 1
  · rw [one, switched_one] at run
    exact take run
  obtain ⟨_,_,_,_,_,read,_⟩ := switched_run one ne run
  obtain ⟨_,_,_,step,_⟩ := readIf_cases read
  exact take step

end VerifierCircuit.Proof
