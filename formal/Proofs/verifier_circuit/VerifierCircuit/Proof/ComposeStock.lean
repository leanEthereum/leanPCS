module

public import VerifierCircuit.Proof.WalkStack
public import VerifierCircuit.Proof.ComposeShape

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Protocol.Verifier LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- Data passed from the stock front verifier to the stacked opening and bytecode check. -/
structure StockBoundary where
  logN : Nat
  rate : Nat
  target : E
  basis : List E → E
  code : List K
  claim : BytecodeClaim

def stockFront (code : List K) (input : Digest256) : VerifierProgram StockBoundary := do
  let (layout,rate) ← readAnnouncedSizes code
  commitStack layout.stackLog rate layout.stackLanes
  let ood ← LeanVM.Protocol.Verifier.readOod layout.stackLog
  let bus ← LeanVM.Protocol.Verifier.verifyBusBalance layout input
  let ev ← tablePhase layout bus
  let cs := bus.claims ++ tableColumnClaims ev
  let (o,slices) ← keccakPhase layout ev
  let (target,weight) ← LeanVM.Protocol.Verifier.ringSwitch o slices
  let claims := ringSwitchClaim layout target weight :: cs.filterMap (·.onStack layout) ++ [ood]
  let (target,basis) ← stockBatch claims
  return ⟨layout.stackLog,rate,target,basis,layout.bytecode,⟨bus.bytecodePoint,bus.bytecodeValue⟩⟩

def StockBoundary.opening (b : StockBoundary) : VerifierProgram Unit :=
  LeanVM.Protocol.Verifier.verifyWhir b.logN b.rate b.target b.basis

theorem stock_execution_split (check : List K → List E → E → VerifierProgram Unit) (code : List K)
    (input : Digest256) (start : VerifierProgramState) :
    stockRun (verifyExecution check code input) start =
      ((stockRun (stockFront code input) start).bind fun (b,mid) =>
        (stockRun b.opening mid).bind fun (_,last) =>
          stockRun (check b.code b.claim.bytecodePoint b.claim.bytecodeValue) last) := by
  unfold verifyExecution stockFront
  simp only [← stockBatch_whir,stockRun_bind,Option.bind_assoc]
  rfl

def initialStock (code : List K) (input : Digest256) (proof : Bytes) : VerifierProgramState :=
  ⟨⟨keccakF1600 (seedInput (fiatShamirIv code) input),[],none⟩,proof,[],{}⟩

/-- A stock front execution and a consumed opening suffice for exactly its deferred bytecode claim. -/
theorem deferred_of_stock_phases (code : List K) (i : Digest256) (u : Bytes) (b : StockBoundary)
    (mid last : VerifierProgramState) (front : stockRun (stockFront code i) (initialStock code i u) = some (b,mid))
    (opened : stockRun b.opening mid = some ((),last)) (done : last.proof = []) :
    verifyDeferred code (fiatShamirIv code) i b.claim u = true := by
  change (match stockRun (verifyExecution (claimedBytecodeValue b.claim) code i) (initialStock code i u) with
    | some (_,s) => s.proof.isEmpty | none => false) = true
  rw [stock_execution_split,front]
  simp [opened,claimedBytecodeValue,VerifierProgram.require,stockRun,run]
  change last.proof.isEmpty = true
  simp [done]

/-- A stock accepting proof determines a successful front run, a consumed opening and its actual bytecode value. -/
theorem stock_phases_of_acceptance (p : LeanVM.Semantics.LeanIsaProgram) (i : Security.Pi1.Input)
    (u : Bytes) (accepts : Security.Pi1.acceptsU p i u = true) :
    let code := LeanVM.bytecodeWords p
    let input := Security.Pi1.digest i
    ∃ b mid last, stockRun (stockFront code input) (initialStock code input u) = some (b,mid) ∧
      stockRun b.opening mid = some ((),last) ∧ last.proof = [] ∧
      multilinearEval (b.code.map ofK) b.claim.bytecodePoint = b.claim.bytecodeValue := by
  let code := LeanVM.bytecodeWords p
  let input := Security.Pi1.digest i
  change (match stockRun (verifyExecution computedBytecodeValue code input) (initialStock code input u) with
    | some (_,s) => s.proof.isEmpty | none => false) = true at accepts
  rw [stock_execution_split] at accepts
  cases f : stockRun (stockFront code input) (initialStock code input u) with
  | none => simp [f] at accepts
  | some pair =>
    obtain ⟨b,mid⟩ := pair
    cases g : stockRun b.opening mid with
    | none => simp [f,g] at accepts
    | some p =>
      obtain ⟨⟨⟩,last⟩ := p
      by_cases val : multilinearEval (b.code.map ofK) b.claim.bytecodePoint = b.claim.bytecodeValue
      · refine ⟨b,mid,last,f,g,?_,val⟩
        simp [f,g,computedBytecodeValue,VerifierProgram.require,val,stockRun,run] at accepts
        exact List.isEmpty_iff.mp (show last.proof.isEmpty = true from accepts)
      · simp [f,g,computedBytecodeValue,VerifierProgram.require,val,stockRun,run] at accepts

end VerifierCircuit.Proof
