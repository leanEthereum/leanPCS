module

public import Chain.Trace
public import Pi2.Sound.Cells
public import Pi2.Eval.Sound.Checks

/-!
# π2 on a recorded graph

π2's games (`Pi2.Sound`) use only the fold, a first setup table, and the recorded graph with its IV at the first
setup's root. `Target` names these and states π2's setup, instance and games on them.

π1's deployment is a target when its compiler is π2's compiler on π1's recorded graph at F's root and π1's recorded
reading at Keccak-f[1600] is the graph's run (`Graphed`). `Chain.Bridge` proves π2's soundness on π1 from π2's
soundness on that target.
-/

@[expose] public section

namespace Chain

open Security Security.Pi1 Spec
open Pi2.Sound (Reads TraceOutcome)

/-- π2's target is the fold, the first setup's table, and at the first setup's root the recorded graph that π2's
circuit runs with its IV. -/
structure Target where
  fold : Spec.Pi2.Fold
  shape : Spec.LeanPcs.Shape
  words : Vector LeanVM.Parameters.K (2 ^ shape.n)
  graph : Spec.LeanPcs.Commitment → Spec.Record.Graph
  iv : Spec.LeanPcs.Commitment → Bytes

namespace Target

variable (T : Target)

/-- π2's compiled circuit at the first setup's root. -/
def layoutAt (c : Spec.LeanPcs.Commitment) : Spec.Pi2.Layout.Circuit :=
  Spec.Pi2.compileLayout T.fold.rows (T.graph c) (T.iv c)

/-- π2's circuit at the first setup's root. -/
def circuitAt (c : Spec.LeanPcs.Commitment) : Spec.Pi2.Circuit := Spec.Pi2.adapt (T.layoutAt c)

/-- π2's instance at the setups. -/
def instanceAt (s : Recursion.Setup) : Spec.Pi2.Instance :=
  ⟨T.circuitAt s.fixed, s.pi2, T.iv s.fixed, (T.layoutAt s.fixed).calls⟩

/-- π2's witness plan at the first setup's root. -/
def planAt (c : Spec.LeanPcs.Commitment) : Spec.Pi2.Plan := Spec.Pi2.planOf T.fold.rows (T.graph c) (T.iv c)

/-- Where π2's witness holds the stream at the first setup's root. -/
def cellsAt (c : Spec.LeanPcs.Commitment) : List Spec.Pi2.StreamCell :=
  Pi2.Sound.cellsOf (Pi2.Circuit.runFlow T.fold.rows (T.graph c) (T.iv c))
    (Pi2.Circuit.runTrace T.fold.rows (T.graph c) (T.iv c))

/-- The evaluated check at the first setup's root. It checks the compiled circuit and its
layout on the graph there at its IV, and the block fold's condition on its view. -/
def setupCheck (c : Spec.LeanPcs.Commitment) : Bool :=
  Pi2.Circuit.acceptsCheck T.fold.rows (T.graph c) (T.iv c) &&
    Pi2.Sound.layoutCheck T.fold (T.graph c) (T.layoutAt c) (Pi2.Circuit.runFlow T.fold.rows (T.graph c) (T.iv c))
      (Pi2.Circuit.runTrace T.fold.rows (T.graph c) (T.iv c)) &&
    Pi2.Sound.blockCheck T.fold (T.circuitAt c)

/-- The setup commits the first table by leanPCS over the random permutation, then `σ` of the circuit compiled at
its root. -/
def setup : Rpm.Comp (Option Recursion.Setup) := do
  let (first, firstLog) ← Frame.honestCommitment T.shape T.words
  match first with
  | none => return none
  | some first =>
    let circuit := T.circuitAt first
    let (second, secondLog) ← Frame.honestCommitment circuit.setupShape (Spec.Pi2.setupWords circuit)
    return second.map fun second ↦ ⟨first, second, firstLog ++ secondLog⟩

/-- π2's extractor reads the stream at the cells of the words that leanPCS's extractor reads under `W`'s commitment.
It is `none` without a commitment or words. -/
def streamOf (pcs : Security.LeanPcs.CommitmentExtractor) (s : Recursion.Setup) (data : Bytes) (log : Rpm.Log) :
    Option Bytes := do
  let inst := T.instanceAt s
  let transcript ← Spec.Frame.transcript data
  let root ← inst.witnessCommitment transcript
  let w ← pcs inst.circuit.witnessShape root log
  return Spec.Pi2.innerStreamOf (T.cellsAt s.fixed) (Spec.Pi2.positionValues inst.circuit.logN w.toList)

/-- The traced experiment. -/
def experimentT (a : FrameAdversary) : Rpm.Comp TraceOutcome := do
  let some s ← T.setup | return ⟨none, default, [], none⟩
  let (attempt, calls) ← Frame.recorded (a s)
  let reads ← acceptsT (T.instanceAt s) attempt
  return ⟨some s, attempt, s.log ++ calls, reads⟩

/-- The traced outcome's verdict. -/
def accepted (o : TraceOutcome) : Bool :=
  match o.setup with
  | some s => verdict (T.instanceAt s) o.attempt o.reads
  | none => false

/-- π2's part holds when the graph at the first setup's root, run at its IV on the frame's public input and the
stream of π2's extractor, returns three claims with the `h40` hashes that π2's verifier read. -/
def Pi2Good (pcs : Security.LeanPcs.CommitmentExtractor) (o : TraceOutcome) : Prop :=
  ∃ s reduced stream claims, o.setup = some s ∧ o.reduced = some reduced ∧
    T.streamOf pcs s o.attempt.data o.log = some stream ∧
    (T.graph s.fixed).run (T.iv s.fixed) (Recursion.publicInputOf o.attempt.data) stream = some claims ∧
    claims.length = 3 ∧ reduced.hashes = claims.map Spec.Frame.claimHash

/-- π2 fails. -/
def Pi2Fails (pcs : Security.LeanPcs.CommitmentExtractor) (o : TraceOutcome) : Prop :=
  T.accepted o = true ∧
    (∃ s reduced, o.setup = some s ∧ o.reduced = some reduced ∧
      o.declared.drop (o.declared.length - ((T.instanceAt s).claims reduced).length) =
        (T.instanceAt s).claims reduced) ∧
    ¬ T.Pi2Good pcs o

/-- π2's soundness on the target. -/
def Pi2Sound (pcs : Security.LeanPcs.CommitmentExtractor) : Prop :=
  ∀ a q, Budget a q → probability (T.experimentT a) (T.Pi2Fails pcs) ≤ Recursion.pi2Bound T.fold q

end Target

/-- π1's deployment as a target at a fold, with π1's recorded graph at each F root. -/
def targetOf (d : Deployment) (fold : Spec.Pi2.Fold) (graph : Root → Spec.Record.Graph) : Target :=
  ⟨fold, d.fixedShape, d.fixedWords, graph, d.iv⟩

/-- π1's deployment compiles its recorded graph. At each F root the plan and cells are π2's compiler's on the graph
at π1's IV, and π1's recorded reading at Keccak-f[1600] is the graph's run. -/
structure Graphed (d : Deployment) (fold : Spec.Pi2.Fold) (graph : Root → Spec.Record.Graph) : Prop where
  compiled : ∀ f, d.compiled fold f = ⟨(targetOf d fold graph).planAt f, (targetOf d fold graph).cellsAt f⟩
  recorded : ∀ f i stream, (Id.run (d.claimsWith .recorded Spec.keccakPerm f i stream)).map Vector.toList =
    (graph f).run (d.iv f) i.toList stream

end Chain

end
