module

public import VerifierCircuit.Proof.FinishReplayLift
public import VerifierCircuit.Proof.WalkConstruct
public import VerifierCircuit.Proof.ComposeHonestStart
public import LeanPcs.Protocol.OpenPruned
public import LeanPCS.Spec.VerifierCircuit.Whir
public import Batteries.Control.Lemmas
public import VerifierCircuit.Proof.ComposePins
public import Mathlib.Algebra.CharP.Two
public import VerifierCircuit.Proof.MerkleHonestSteps
public import LeanPcs.Field
public import Mathlib.Data.Nat.Find
public import LeanPcs.Protocol.OpenWithHash
public import VerifierCircuit.Proof.FinishSeedPermutation
public import VerifierCircuit.Proof.FinishDescriptorClasses

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof
open Spec.VerifierCircuit
open LeanPCS.Spec.LeanIsa (LeanIsaProgram bytecodeWords)

/-- A stored input in a singleton class cannot be a fusion intermediate. A covered class has a compact address. -/
theorem DescriptorClass.product_address {b : Builder} {j : Word} (d : DescriptorClass b j)
    (forest : ForestReady b) (source : SourceWord b j) (product : twoUseProduct b j) : Addressable b j := by
  rcases d with alone | covered
  · obtain ⟨_,_,_,k,_,different,same⟩ := source.product_copy forest product
    exact False.elim (different (alone.only k same))
  · exact covered.address forest

end VerifierCircuit.Proof
