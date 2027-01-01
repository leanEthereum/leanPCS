module

public import Security.Pi1.Reduction

/-! # Honest proofs from executions admitted by the deployment -/

@[expose] public section

namespace Security.Pi1

open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization
open LeanVM (bytecodeWords)

/-- The stock prover over a permutation, from the program, the input, an execution and the rate exponent. -/
abbrev StockProver := {n : Type → Type} → [Monad n] → (LeanVM.Semantics.KeccakState → n LeanVM.Semantics.KeccakState) →
  LeanIsaProgram → Input → Execution → Nat → n (Option Bytes)
/-- π2's prover, from the instance, the plan, the claim's bytes and π1's stream to π2's proof or none. -/
abbrev OuterProver := Spec.Pi2.Instance → Spec.Pi2.Plan → Bytes → Bytes → Rpm.Comp (Option Spec.Pi2.Proof)

/-- π2's prover over the random permutation (`Spec.Pi2.proveWith`). -/
def plainOuter : OuterProver := Spec.Pi2.proveWith Rpm.queryPermutation

/-- The frame of π1's proof `m` at the input `i`, with π2's proof from `outer` and the openings of π1 then of π2. None
if `outer` gives no proof or a number of openings other than three. -/
def wrap (outer : OuterProver) (d : Deployment) (fold : Spec.Pi2.Fold) (s : Recursion.Setup)
    (i : Input) (m : Proof) : Rpm.Comp (Option Frame.Attempt) := do
  let claim : Spec.Frame.ResolvedClaim := ⟨d.key, i.toList⟩
  let some p ← outer (d.instanceAt fold s) (d.compiled fold s.fixed).plan claim.bytes m.stream | return none
  if p.openings.length != 3 then return none
  let openings := m.openings.toList ++ p.openings
  let data := Spec.Frame.proofFrame claim (Spec.Frame.pcsStatement (openings.map Prod.fst)) p.transcript
  return some ⟨data, openings⟩

/-- The index of an instruction's kind, in the order `xor`, `mulNative`, `setConstant`, `deref`, `jump`, `keccak`. -/
def opcode : LeanIsaInstruction → Nat
  | .xor .. => 0
  | .mulNative .. => 1
  | .setConstant .. => 2
  | .deref .. => 3
  | .jump .. => 4
  | .keccak .. => 5

/-- The number of steps of each instruction kind (`opcode`) in a run of the given number of steps from the given
registers, up to the first step that fails. -/
noncomputable def rowCounts (p : LeanIsaProgram) (e : Execution) :
    Nat → Registers LeanVM.Parameters.K → List Nat
  | 0, _ => List.replicate 6 0
  | n + 1, r =>
    match p.fetch r.pc, step p e.memory r with
    | some ins, some next => (rowCounts p e n next).modify (opcode ins) (· + 1)
    | _, _ => List.replicate 6 0

/-- The capacity is tested on the execution, before any proof is produced. -/
def ExecutionInScope (d : Deployment) (i : Input) (e : Execution) : Prop :=
  ValidExecution d.program i e ∧ 1 ≤ d.rate ∧ d.rate ≤ 4 ∧
  ∃ layout, LeanVM.Protocol.Verifier.buildLayout (bytecodeWords d.program) e.logMemory (rowCounts d.program e e.steps
      ⟨1, 1⟩) =
    some layout ∧ layout.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack ∧ layout.stackLog ≤ d.capacity

/-- Upstream's completeness bound applied to the executions admitted by this deployment. -/
def StockCompleteness (d : Deployment) (base : StockProver) : Prop :=
  ∀ (a : Rpm.Comp (Input × Execution)) q, a.QueryCostAtMost Rpm.permutationCallCost q →
    let game := do
      let (i, e) ← a
      let some u ← base Rpm.queryPermutation d.program i e d.rate | return (i, e, false)
      let ok ← LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords d.program) (digest i) u
      pure (i, e, ok)
    probability game (fun (i, e, ok) ↦ ExecutionInScope d i e ∧ ok = false) ≤
      ((q : Rat) + 2 ^ 52) / 2 ^ 320 + ((q : Rat) + 2 ^ 82) ^ 2 / 2 ^ 508

/-- The result of an honest chain, the layer that fails or `accepted`. -/
inductive Result where
  | stockFailure | pi1Failure | frameFailure | accepted
  deriving DecidableEq

/-- The honest chain on the adversary's input and execution, which runs the stock prover, π1's honest prover and
`wrap` in turn and checks each result. -/
def honestChain (d : Deployment) (fold : Spec.Pi2.Fold) (base : StockProver) (outer : OuterProver)
    (a : Recursion.Setup → Rpm.Comp (Input × Execution)) : Rpm.Comp ((Input × Execution) × Result) := do
  let some s ← chainSetup d fold | return (← a default, .frameFailure)
  let c ← a s
  let (i, e) := c
  let some u := Id.run (base keccakPerm d.program i e d.rate) | return (c, .stockFailure)
  if !acceptsU d.program i u then return (c, .stockFailure)
  let fixed := Spec.Frame.keccakPermutation (m := Rpm.Comp)
  let some proof ← d.honest fixed s.fixed i u | return (c, .pi1Failure)
  let m : Attempt := ⟨proof, i⟩
  if !(← checked d.toProtocol .verifier fixed s.fixed m) ||
      !(← checked d.toProtocol .recorded fixed s.fixed m) then return (c, .pi1Failure)
  let some frame ← wrap outer d fold s i proof | return (c, .frameFailure)
  return (c, if ← frameAccepts d (d.instanceAt fold s) frame then .accepted else .frameFailure)

/-- The terms for the stock prover and π1 refer to their own, fixed-function runs. -/
def ChainCompleteness (d : Deployment) (fold : Spec.Pi2.Fold) (base : StockProver) (outer : OuterProver) : Prop :=
  ∀ a q, Budget a q →
    let game := honestChain d fold base outer a
    let fails := fun (p : Result → Prop) ((i, e), r) ↦ ExecutionInScope d i e ∧ p r
    probability game (fails (· ≠ .accepted)) ≤ Recursion.completenessBound fold q +
      probability game (fails (· = .pi1Failure)) + probability game (fails (· = .stockFailure))

end Security.Pi1
end
