-- New here: the honest run's stages and the facts about them the deterministic core is assembled from.
module

public import Pi1.Complete.Core
public import Pi1.Complete.Core.Rel
public import Pi1.Complete.Core.Batch
public import Pi1.Complete.Core.Trace
public import Pi1.Complete.TraceShape

/-!
# The honest run, staged for the verifier

The staged prover's writer phases (`front`, `back`, `Staged.lean`) cut where the verifier's reads meet them:
`frontA` (the row counts, `C1`'s root and out-of-domain answer, the bus's wide draw), Flock's prover, `C2`'s data;
`backPre` (`C2`'s root and out-of-domain answer, the point draw, the values at `t`, the late draw), then the verifier's
combined claims on the stream so far and the batch (`front_eq`, `back_eq`).

**The honest relations** (`honestRels`): the relations at `t` on the honest values (`Core.honestRelations`), then
Flock's ring-switch relation at its slices' point (`ringRelation`). **The honest combined output** (`honestOut`): what
the verifier's prefix (`Spec.Pi1.Prover.reduceCombined`) leaves on the honest stream.

The facts the deterministic core is assembled from (`Glue.lean`'s `CorePieces`) are stated here:
* **`FlockComplete`**: Flock's prover writes what `verifyWalked` reads, every value it requires zero zero, and it
  returns the prover's point and slices (forks FL2, FL3);
* **`PrefixRun`**: the verifier's prefix on the honest stream reads what the writer wrote and returns `honestOut`,
  every value it requires zero zero;
* **`RingReads`**, **`TermsRead`**: the batch reads Flock's ring-switch relation and every term of the other honest
  relations (forks FL3, D3/D4);
* **`TermsGood`**, **`StackSizes`**: the honest combined claims' terms are well placed in their layouts (`TermGood`),
  off the slots' degenerate point draw (`Stages.BadY`), and the honest stacks have their layouts' sizes (fork D4).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Glue

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Security.Pi1
  Pi1.Complete.Core Pi1.Sound.Code Pi1.Ids Pi1.Complete.Weights

/-! ## The writer's phases, cut -/

/-- **The honest stacks' words**: `C1`'s, `C2`'s, the setup's. -/
def stacksOf (c1w fw : Array K) (c2 : C2Data) : Commitment → Array K
  | .c1 => c1w
  | .c2 => c2.words
  | .setup => fw


section Phases

variable {m : Type → Type} [Monad m] (fs : KeccakState → m KeccakState)

/-- **The writer to the bus's draw**: the row counts, `C1`'s root and out-of-domain answer, the wide draw of four. -/
def frontA (trace : Trace) (c1 : LeanPcs.Commitment) : WriterM m (List E) := do
  for rows in trace.shape.tableRows do sendInteger rows 4
  sendRoot (LeanPcs.digestBytes c1.root)
  send c1.oodValue
  sampleWideW fs 4

/-- **The writer from `C2`'s commitment to the late draw**: `C2`'s root and out-of-domain answer, the point draw, the
values at `t`, the late draw; the point draw and the late draw. -/
def backPre (trace : Trace) (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E)
    (c2com : LeanPcs.Commitment) : WriterM m (List E × List E) := do
  sendRoot (LeanPcs.digestBytes c2com.root)
  send c2com.oodValue
  let pointDraw ← sampleWideW fs 5
  sendAll (valuesAt trace c1w fw c2 alphas beta (pointDraw.getD 0 0))
  let late ← sampleWideW fs 4
  pure (pointDraw, late)

/-- The writer after the late draw: the verifier's combined claims on the stream so far, the batch. -/
def backPost (shape : Shape) (seed publicInput : Bytes) (c1w fw : Array K) (c2 : C2Data) :
    WriterM m (Option (List Commitment × List E)) := do
  let some out ← StateT.lift (combinedOn fs shape seed publicInput (← get).stream.toList) | pure none
  let some (point, _) ← batchProve fs out.combined out.layouts out.ringMap out.lambda (stacksOf c1w fw c2) | pure none
  pure (some (out.combined.map (·.1), point))

end Phases

section Eqs

variable {m : Type → Type} [Monad m] [LawfulMonad m] (fs : KeccakState → m KeccakState)

/-- `front`, cut at the bus's draw. -/
theorem front_eq (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace) (z : Array K)
    (c1 : LeanPcs.Commitment) :
    front fs shape program trace z c1 = (do
      let bus ← frontA fs trace c1
      let some _ ← flockProve fs (keccakR1csLogSize + shape.heights.getD opSha3 0) (bus.getD 3 0) z | pure none
      let some c2 := c2Of trace program z (busSquares (bus.getD 0 0) 4) (bus.getD 1 0) (bus.getD 2 0) | pure none
      pure (some (c2, busSquares (bus.getD 0 0) 4, bus.getD 1 0))) := by
  unfold front frontA
  simp only [bind_assoc]
  rfl

/-- `back`, cut at the late draw. -/
theorem back_eq (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) :
    back fs shape seed publicInput trace c1w fw c2 alphas beta c2com =
      (backPre fs trace c1w fw c2 alphas beta c2com >>= fun _ ↦ backPost fs shape seed publicInput c1w fw c2) := by
  unfold back backPre backPost
  simp only [bind_assoc, pure_bind]
  rfl

end Eqs

/-! ## The honest relations and output -/

/-- The ring switch's map: the point draw's `f_0 … f_3`, the late draw's `f_4`, `f_5`. -/
def ringMapOf (pointDraw late : List E) : List E := pointDraw.drop 1 ++ [late.getD 2 0, late.getD 3 0]

/-- **Flock's ring-switch relation** at the slices' point: one term on `q_flock`, its value the ring switch's
target. -/
def ringRelation (point slices ringMap : List E) : Relation E :=
  ⟨[⟨.qflock, point, ringTwist, 1⟩], targetE slices ringMap⟩

/-- **The honest relations**: the relations at `t` on the honest values, then Flock's ring-switch relation. -/
def honestRels (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (bus pointDraw late point slices : List E) :
    List (Relation E) :=
  honestRelations trace program c2 (busSquares (bus.getD 0 0) 4) (bus.getD 1 0) (bus.getD 2 0) (pointDraw.getD 0 0) ++
    [ringRelation point slices (ringMapOf pointDraw late)]

/-- A root's two scalars, as the verifier reads its 40 bytes. -/
def rootScalarsOf (root : Bytes) : E × E := (rootHeadOfBytes (root.take 16), scalarOfBytes (root.drop 16))

/-- **The honest combined output**: the roots and out-of-domain answers as read, the honest relations combined by
`ρ`, the shape's layouts, the ring map and `λ`. -/
def honestOut (shape : Shape) (rels : List (Relation E)) (c1 c2 : LeanPcs.Commitment) (pointDraw late : List E) :
    CombinedOut E :=
  ⟨(rootScalarsOf (LeanPcs.digestBytes c1.root), rootScalarsOf (LeanPcs.digestBytes c2.root)),
    (c1.oodValue, c2.oodValue), rels.length,
    commitments.filterMap fun c ↦ (combineE rels c (late.getD 0 0)).map (c, ·),
    layoutsOf shape, ringMapOf pointDraw late, late.getD 1 0⟩

/-! ## The honest run's stages -/

/-- **The honest run to the bus's draw at `g`**: the placed trace, `C1`'s and the setup's commitments at `g`, the seed
of the contract's IV, the bus's draw and the writer's state after it. -/
structure StagesA (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) where
  trace : Trace
  htrace : traceOf deployment.shape deployment.program choice.publicInput choice.witness = some trace
  c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)
  hc1 : LeanPcs.Prover.commit (permOf g) (c1Shape trace.shape) (c1Words trace (qflockOf trace)) = pure (some c1)
  f : LeanPcs.Prover.Committed (setupShape deployment.shape)
  hf : LeanPcs.Prover.commit (permOf g) (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape) = pure (some f)
  seed : Bytes
  hseed : seedOf (permOf g) deployment.shape deployment.programIv choice.publicInput f.commitment = pure seed
  bus : List E
  cA : KeccakChannel
  hA : (frontA (permOf g) trace c1.commitment).run (KeccakChannel.writer seed) = pure (bus, cA)

/-- **The honest run's stages at `g`**, to the late draw: Flock's point and slices and the writer's state after it
(`cF`), `C2`'s data and its commitment at `g`, the point draw, the late draw and the writer's state after it (`cP`). -/
structure Stages (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) extends
    StagesA g deployment choice where
  point : List E
  slices : List E
  cF : KeccakChannel
  hF : (flockProve (permOf g) (keccakR1csLogSize + deployment.shape.heights.getD opSha3 0) (bus.getD 3 0)
    (qflockOf trace)).run cA = pure (some (point, slices), cF)
  c2 : C2Data
  hc2 : c2Of trace deployment.program (qflockOf trace) (busSquares (bus.getD 0 0) 4) (bus.getD 1 0) (bus.getD 2 0) =
    some c2
  c2c : LeanPcs.Prover.Committed (c2Shape deployment.shape c2)
  hc2c : LeanPcs.Prover.commit (permOf g) (c2Shape deployment.shape c2) (c2Vector deployment.shape c2) =
    pure (some c2c)
  pointDraw : List E
  late : List E
  cP : KeccakChannel
  hP : (backPre (permOf g) trace c1.words.toArray f.words.toArray c2 (busSquares (bus.getD 0 0) 4) (bus.getD 1 0)
    c2c.commitment).run cF = pure ((pointDraw, late), cP)

/-- The stages' honest relations. -/
def Stages.rels {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    (s : Stages g deployment choice) : List (Relation E) :=
  honestRels s.trace deployment.program s.c2 s.bus s.pointDraw s.late s.point s.slices

/-- The stages' honest combined output. -/
def Stages.out {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    (s : Stages g deployment choice) : CombinedOut E :=
  honestOut deployment.shape s.rels s.c1.commitment s.c2c.commitment s.pointDraw s.late

/-- The stages' honest stacks. -/
def Stages.stacks {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    (s : Stages g deployment choice) : Commitment → Array K :=
  stacksOf s.c1.words.toArray s.f.words.toArray s.c2

/-- **The slots' degenerate point draw** (`Z_bad`'s roots): `y_0(t)`, the first coordinate of the point `y(t)` the
`SHA3` slots are read at, is `t` or the first coordinate of Flock's point, so that a slot's point may not be its own
merged point. -/
def Stages.BadY {g : KeccakState → KeccakState} {deployment : Deployment} {choice : CompletenessChoice}
    (s : Stages g deployment choice) : Prop :=
  (yOf s.trace.shape (s.pointDraw.getD 0 0)).getD 0 0 = s.pointDraw.getD 0 0 ∨
    (yOf s.trace.shape (s.pointDraw.getD 0 0)).getD 0 0 = s.point.getD 0 0

/-! ## The facts -/

/-- **Flock's completeness** (forks FL2, FL3): on a placed trace of a valid shape, from a written channel, Flock's
prover writes bytes `B` and returns a point and slices; the verifier's `verifyWalked` reading `B` (any bytes after)
returns them, every value it requires zero being zero. -/
def FlockComplete : Prop :=
  ∀ (g : KeccakState → KeccakState) (trace : Trace), trace.shape.validate = true →
  ∀ (c : KeccakChannel), Written c → ∀ eqFirst : E,
    ∃ (point slices : List E) (c' : KeccakChannel) (B : Bytes) (zs : List E),
      (flockProve (permOf g) (keccakR1csLogSize + trace.shape.heights.getD opSha3 0) eqFirst (qflockOf trace)).run c =
        pure (some (point, slices), c') ∧
      Written c' ∧ c'.stream.toList = c.stream.toList ++ B ∧ (∀ x ∈ zs, x = 0) ∧
      ∀ (rest : Bytes) (Z : Array E),
        runC (verifyWalked (keccakR1csLogSize + trace.shape.heights.getD opSha3 0) skip eqFirst :
            ChannelM Id (List E × List E)) (permOf g) (R c (B ++ rest) Z) =
          pure (.ok (point, slices), R c' rest (Z ++ zs.toArray))

/-- **The verifier's prefix on the honest stream**: at every deployment in scope and choice in scope, on the honest
stages, `reduceCombined` read from the seed on the stream the writer wrote up to the late draw (any bytes after)
returns the honest combined output, every value it requires zero being zero. -/
def PrefixRun : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment →
  ∀ s : Stages g deployment choice, ∃ zs : List E, (∀ x ∈ zs, x = 0) ∧
    ∀ (rest : Bytes) (Z : Array E),
      runC (reduceCombined deployment.shape (publicWords choice.publicInput) : ChannelM Id (CombinedOut E))
          (permOf g) (R (KeccakChannel.writer s.seed) (s.cP.stream.toList ++ rest) Z) =
        pure (.ok s.out, R s.cP rest (Z ++ zs.toArray))

/-- **The batch reads Flock's ring-switch relation** (fork FL3): on the honest stages, the ring-switch weight at the
merged point of `C1`'s relations, summed against `C1`'s words, is the relation's value. -/
def RingReads : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment → ∀ s : Stages g deployment choice,
    RingInnerHolds (Pi1.Complete.layoutOf (layoutsOf deployment.shape) .c1) (ringMapOf s.pointDraw s.late)
      (batchVarsOf (layoutsOf deployment.shape)) s.c1.words.toArray (mergedPoint (mine s.rels .c1) s.point)
      (targetE s.slices (ringMapOf s.pointDraw s.late))

/-- **The batch reads every term of the honest relations at `t`** (forks D3, D4): on the honest stages, off the
slots' degenerate point draw, each term of a relation at `t` of commitment `c` reads its value (`TermReads`) at the
merged point of `c`'s relations. -/
def TermsRead : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment → ∀ s : Stages g deployment choice, ¬ s.BadY →
  ∀ c, ∀ r ∈ mine s.rels c,
    r ∈ honestRelations s.trace deployment.program s.c2 (busSquares (s.bus.getD 0 0) 4) (s.bus.getD 1 0)
      (s.bus.getD 2 0) (s.pointDraw.getD 0 0) →
    ∀ tm ∈ r.terms, TermReads (honestStacks s.trace.shape (c1Of s.trace) (setupOf s.trace deployment.program) s.c2)
      (Pi1.Complete.layoutOf (layoutsOf deployment.shape) c) (ringMapOf s.pointDraw s.late) (batchVarsOf (layoutsOf deployment.shape))
      (s.stacks c) (mergedPoint (mine s.rels c)) tm

/-- **The honest combined claims' terms are well placed** (fork D4), off the slots' degenerate point draw. -/
def TermsGood : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment → ∀ s : Stages g deployment choice, ¬ s.BadY →
  ∀ x ∈ s.out.combined, ∀ tm ∈ x.2.terms, TermGood x.2 (Pi1.Complete.layoutOf (layoutsOf deployment.shape) x.1) tm

/-- **The honest stacks have their layouts' sizes** (fork D4). -/
def StackSizes : Prop :=
  ∀ (g : KeccakState → KeccakState) (deployment : Deployment), deployment.shape ∈ shapes →
  ∀ (choice : CompletenessChoice), choice.Valid deployment → ∀ s : Stages g deployment choice,
  ∀ c, (s.stacks c).size = 2 ^ (Pi1.Complete.layoutOf (layoutsOf deployment.shape) c).vars

end Pi1.Complete.Glue

end

/-- info: 'Pi1.Complete.Glue.front_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.front_eq

/-- info: 'Pi1.Complete.Glue.back_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Glue.back_eq
