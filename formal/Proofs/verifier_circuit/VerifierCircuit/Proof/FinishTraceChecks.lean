module

public import VerifierCircuit.Proof.FinishHashWires
public import Batteries.Control.Lemmas
public import Mathlib.Algebra.CharP.Two
public import VerifierCircuit.Proof.FinishFrontAddresses
public import VerifierCircuit.Proof.FinishInputSources
public import VerifierCircuit.Proof.WhirRunsMerkle
public import VerifierCircuit.Proof.WhirForward
import Std.Data.TreeMap.Lemmas

open LeanPCS

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.VerifierCircuit

/-- A retained product output that is read exactly once after its definition. -/
def twoUseProduct (b : Builder) (j : Word) : Prop :=
  let raw := copyCircuit b
  let flags := pinFlags b
  let kept := { raw with gates := live raw flags }
  let r := root b.parent j
  (uses kept flags.size)[r]! = 2 ∧ ∃ g ∈ kept.gates, g.c = zeroExt ∧ r ∈ g.d.toList

/-- A stored input can be a product after copying only if a different raw gate output was
    joined to it. The output's gate has zero addend in the copied circuit. -/
theorem SourceWord.product_copy {b : Builder} {j} (source : SourceWord b j) (forest : ForestReady b)
    (product : twoUseProduct b j) :
    ∃ g ∈ b.circuit.gates, g.c.map (copyRepresentative b) = zeroExt ∧
      ∃ k ∈ g.d.toList, k ≠ j ∧ root b.parent k = root b.parent j := by
  let raw := copyCircuit b
  let flags := pinFlags b
  obtain ⟨_,g,atGate,zero,output⟩ := product
  have copied : g ∈ raw.gates := Array.mem_toList_iff.mp
    ((live_sublist raw flags).subset (Array.mem_toList_iff.mpr atGate))
  obtain ⟨h,rawGate,eq⟩ := Array.mem_map.mp copied
  cases eq
  obtain ⟨k,member,rep⟩ := List.mem_map.mp (by simpa only [Vector.toList_map] using output)
  have range : k < b.values.size := forest.outputBound k (by
    simp only [rawOutputs,List.mem_append]
    exact .inl (.inl (List.mem_flatMap.mpr ⟨h,Array.mem_toList_iff.mpr rawGate,member⟩)))
  exact ⟨h,rawGate,zero,k,member,fun e => source.source h rawGate (e ▸ member),
    (root_parent forest.downward k (forest.allocated.size ▸ range)).symm.trans rep⟩

end VerifierCircuit.Proof
