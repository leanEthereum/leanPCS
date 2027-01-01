module

public import VerifierCircuit.Proof.KeccakLayerLocal
import Batteries.Control.Lemmas

@[expose] public section
namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.KeccakGkr LeanVM.Protocol.Compile
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (productBits keccakLocalBits)

theorem walk_lift_map {α β : Type} (xs : List α) (f : α → Build β) :
    (liftM (xs.mapM f) : Walk (List β)) = xs.mapM (fun x => liftM (f x)) := by
  induction xs with
  | nil => simp [liftM_pure]
  | cons x xs ih => simp only [List.mapM_cons,ih,liftM_bind,liftM_pure]

def stockLayerEnd (mu pt ts lp : List E) (beta : E) : LeanVM.Protocol.Verifier.KeccakClaim :=
  ⟨ts.getD 0 0 + beta * (ts.getD 1 0 + beta * ts.getD 2 0),mu,pt,
    LeanVM.Protocol.Verifier.keccakLinearTranspose (stockLayerWeights (LeanVM.Protocol.Verifier.eqKernel lp) beta)⟩

def stockLocal (ws mu pt : List E) (k : E) (xy : List E × E) : VerifierProgram LeanVM.Protocol.Verifier.KeccakClaim :=
    do
  let (lp,target) := xy
  let ts ← VerifierProgram.readScalars 3
  VerifierProgram.require (chiValue ws lp ts k = target)
  let beta ← VerifierProgram.sampleChallenge
  pure (stockLayerEnd mu pt ts lp beta)

def stockPack (ws mu : List E) (k : E) (xy : List E × E) : VerifierProgram LeanVM.Protocol.Verifier.KeccakClaim := do
  let (pt,target) := xy
  let localResult ← LeanVM.Protocol.Verifier.sumcheck target 4 (List.replicate keccakLocalBits none)
  stockLocal ws mu pt k localResult

def stockRound (c : LeanVM.Protocol.Verifier.KeccakClaim) (mu : List E) (k start : E) : VerifierProgram
    LeanVM.Protocol.Verifier.KeccakClaim := do
  let xy ← LeanVM.Protocol.Verifier.sumcheck start 3 (c.point.map some)
  stockPack c.weights mu k xy

def stockCheckLayer (c : LeanVM.Protocol.Verifier.KeccakClaim) (prod : List E) (p : E) : VerifierProgram
    LeanVM.Protocol.Verifier.KeccakClaim := do
  VerifierProgram.require (p = c.value)
  let s := LeanVM.Protocol.Verifier.keccakLayerPoint (← VerifierProgram.sampleChallenge)
  let mu := LeanVM.Protocol.Verifier.keccakInstanceWeights s
  stockRound c mu (LeanVM.Protocol.Verifier.sumE mu) (LeanVM.Protocol.Verifier.polyEval prod s)

theorem stockLayer_grouped (n step : Nat) (c : LeanVM.Protocol.Verifier.KeccakClaim) :
    LeanVM.Protocol.Verifier.verifyKeccakLayer n step c =
    (do let prod ← VerifierProgram.readScalars productBits; stockCheckLayer c prod (headValue n step c prod)) := by
  have rc (j : Nat) : LeanVM.Parameters.keccakRC[j]! = LeanVM.Parameters.keccakRC.getD j 0 := by
    by_cases hi : j < LeanVM.Parameters.keccakRC.length
    · simp [getElem!_pos LeanVM.Parameters.keccakRC j hi,List.getD,List.getElem?_eq_getElem hi]
    · simp [getElem!_neg LeanVM.Parameters.keccakRC j hi,List.getD,List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rfl
  simp only
      [LeanVM.Protocol.Verifier.verifyKeccakLayer,stockCheckLayer,headValue,projectionValue,projectedCoeffs,iotaValue,
      stockLaneBits,
    iotaMask,rc,stockRound,stockPack,stockLocal,chiValue,stockLayerEnd,stockLayerWeights,
    LeanVM.Protocol.Verifier.keccakBits]
  rfl

end VerifierCircuit.Proof
