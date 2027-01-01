module

public import VerifierCircuit.Proof.KeccakLayerLocal
import Batteries.Control.Lemmas

open LeanPCS

@[expose] public section
namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr Spec.Verifier.Compile
open LeanPCS.Spec.Verifier (productBits keccakLocalBits)

theorem walk_lift_map {α β : Type} (xs : List α) (f : α → Build β) :
    (liftM (xs.mapM f) : Walk (List β)) = xs.mapM (fun x => liftM (f x)) := by
  induction xs with
  | nil => simp [liftM_pure]
  | cons x xs ih => simp only [List.mapM_cons,ih,liftM_bind,liftM_pure]

def stockLayerEnd (mu pt ts lp : List E) (beta : E) : Spec.Verifier.KeccakClaim :=
  ⟨ts.getD 0 0 + beta * (ts.getD 1 0 + beta * ts.getD 2 0),mu,pt,
    Spec.Verifier.keccakLinearTranspose (stockLayerWeights (Spec.Verifier.eqKernel lp) beta)⟩

def stockLocal (ws mu pt : List E) (k : E) (xy : List E × E) : VerifierProgram Spec.Verifier.KeccakClaim := do
  let (lp,target) := xy
  let ts ← VerifierProgram.readScalars 3
  VerifierProgram.require (chiValue ws lp ts k = target)
  let beta ← VerifierProgram.sampleChallenge
  pure (stockLayerEnd mu pt ts lp beta)

def stockPack (ws mu : List E) (k : E) (xy : List E × E) : VerifierProgram Spec.Verifier.KeccakClaim := do
  let (pt,target) := xy
  let localResult ← Spec.Verifier.sumcheck target 4 (List.replicate keccakLocalBits none)
  stockLocal ws mu pt k localResult

def stockRound (c : Spec.Verifier.KeccakClaim) (mu : List E)
    (k start : E) : VerifierProgram Spec.Verifier.KeccakClaim := do
  let xy ← Spec.Verifier.sumcheck start 3 (c.point.map some)
  stockPack c.weights mu k xy

def stockCheckLayer (c : Spec.Verifier.KeccakClaim) (prod : List E)
    (p : E) : VerifierProgram Spec.Verifier.KeccakClaim := do
  VerifierProgram.require (p = c.value)
  let s := Spec.Verifier.keccakLayerPoint (← VerifierProgram.sampleChallenge)
  let mu := Spec.Verifier.keccakInstanceWeights s
  stockRound c mu (Spec.Verifier.sumE mu) (Spec.Verifier.polyEval prod s)

theorem stockLayer_grouped (n step : Nat) (c : Spec.Verifier.KeccakClaim) : Spec.Verifier.verifyKeccakLayer n step c =
    (do let prod ← VerifierProgram.readScalars productBits; stockCheckLayer c prod (headValue n step c prod)) := by
  have rc (j : Nat) : Spec.Keccak.keccakRC[j]! = Spec.Keccak.keccakRC.getD j 0 := by
    by_cases hi : j < Spec.Keccak.keccakRC.length
    · simp [getElem!_pos Spec.Keccak.keccakRC j hi,List.getD,List.getElem?_eq_getElem hi]
    · simp [getElem!_neg Spec.Keccak.keccakRC j hi,List.getD,List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl
  simp only [Spec.Verifier.verifyKeccakLayer,stockCheckLayer,headValue,projectionValue,projectedCoeffs,iotaValue,
      stockLaneBits,
    iotaMask,rc,stockRound,stockPack,stockLocal,chiValue,stockLayerEnd,stockLayerWeights,Spec.Verifier.keccakBits]
  rfl

end VerifierCircuit.Proof
