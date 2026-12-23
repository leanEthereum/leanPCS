-- New here: the last step's games, `hybT2` and the ideal world written flat, cut at the verifier's claims.
module

public import Membership.Zk.Compose.End.Pre

/-!
# The last step's games

`hybT2With` (`W` and `T` simulated) and `idealWith` (the simulator's proof) are games of the two-oracle random-oracle
model that differ only in what they read of the witness. Here they are written flat, as four games, each a prefix and
a continuation:

| game | the padding words | the revealed values from | the openings claim |
| --- | --- | --- | --- |
| `gameA` | after the index | the witness's columns | the data's values at the points |
| `gameB` | after the index | the witness's columns | the verifier's values |
| `gameLate cells` | after `s` | the columns of the cells `cells` | the verifier's values |

`gameLate` with the witness's cells (`witnessCells`) and with no cell (`fun _ ↦ #[]`).

* `hybT2_pr`: `hybT2With` outputs `true` as `gameA` does (`W`'s Merkle-lazy calls run by the game, `REq.toE`);
* `ideal_pr`: `idealWith` outputs `true` as `gameLate (fun _ ↦ #[])` does.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layouts are instances of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

/-! ## Runs alike -/

section Runs

attribute [local instance] wZkLayout

/-- A sequence whose parts run alike runs alike. -/
theorem REq.bind {α β : Type} {A A' : OracleComp LSpec α} {B B' : α → OracleComp LSpec β} (hA : REq A A')
    (hB : ∀ a, REq (B a) (B' a)) : REq (A >>= B) (A' >>= B') := fun σ c ↦ by
  rw [runR_bind, runR_bind]
  refine relTriple_bind (hA σ c) fun z w h ↦ ?_
  rw [show z = w from h]
  exact hB _ _ _

/-- Two computations that run alike output alike. -/
theorem OEq.of_req {α : Type} {X Y : OracleComp LSpec α} (h : REq X Y) : OEq X Y := fun σ c ↦
  relTriple_post_mono (h σ c) fun _ _ e ↦ by rw [show _ = _ from e]

/-- **Two games that output alike from the first state output `true` alike.** -/
theorem pr_eq_of_oeq {X Y : OracleComp LSpec Bool} (h : OEq X Y) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) X)}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) Y)}[b = true] := by
  rw [runRom_eq_runR, runRom_eq_runR]
  exact prEvent_eq_of_relTriple_eqRel (relTriple_map (h _ _)) fun b ↦ b = true

end Runs

/-! ## The pieces -/

/-- `W`'s Merkle-lazy commitment on the simulator's table. -/
abbrev WCommit : Type :=
  List (Vector K (2 ^ (wDataVars + 2))) → OracleComp LSpec (Option (LazyCommitted wDataVars))

/-- `W`'s Merkle-lazy opening on the simulator's table. -/
abbrev WProve : Type :=
  LazyCommitted wDataVars → Vector E wDataVars → E → OracleComp LSpec (Option Spec.Bytes × History)

/-- `W`'s commitment run by the game. -/
noncomputable def wCommitLazy : WCommit := fun masks ↦
  lazyCommit lazyOps (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks

/-- `W`'s commitment run as an environment's (`envTWith`). -/
noncomputable def wCommitEnv : WCommit := fun masks ↦
  embedE (lazyCommit envOps (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate masks)

/-- `W`'s opening run by the game. -/
noncomputable def wProveLazy : WProve := fun committed p value ↦
  @lazyProve wZkLayout _ _ lazyOps _ (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate committed p value

/-- `W`'s opening run as an environment's (`envTWith`). -/
noncomputable def wProveEnv : WProve := fun committed p value ↦
  embedE (@lazyProve wZkLayout _ _ envOps _ (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate committed p value)

/-- The index committed with the tree hash `H`. -/
noncomputable def indexL : OracleComp LSpec (Option (Prover.Committed indexShapeD)) :=
  embedE (Prover.commitH envOps.hash envOps.perm indexShapeD (toWords deployedIndex.vars deployedIndex.table))

/-- The padding words. -/
noncomputable def padL : OracleComp LSpec (List K) :=
  lazyOps.lift (Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount)

/-- **What is made between the index and the revealed values**: `W`'s commitment, `α`, `T`'s commitment, `s`. -/
structure Mid where
  wC : LazyCommitted wDataVars
  alpha : E
  tC : LazyCommitted tDataVars
  s : E

/-- `W` committed, `α`, `T` committed, `s`. -/
noncomputable def midWith (wc : WCommit) (statement : Statement) (index : Option (Prover.Committed indexShapeD)) :
    OracleComp LSpec Mid := do
  let wMasks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  let wC := (← wc wMasks).getD (LazyCommitted.none wDataVars)
  let ac ← embedE (alphaE statement (indexComOf index) wC.commitment)
  let tMasks ← lazyOps.lift (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
  let tC := (← lazyCommit lazyOps (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate tMasks).getD
    (LazyCommitted.none tDataVars)
  let sc ← embedE ((ac.2.absorbAll [(rootHalves (digestBytes tC.commitment.root)).1,
    (rootHalves (digestBytes tC.commitment.root)).2, tC.commitment.oodValue]).sampleWith envOps.perm)
  return ⟨wC, ac.1, tC, sc.1⟩

/-- The verifier on the stream of the commitments and the revealed values. -/
noncomputable def verifyL (statement : Statement) (index : Option (Prover.Committed indexShapeD)) (m : Mid)
    (revealed : List E) : OracleComp LSpec (Option (Commitments × Claims)) :=
  embedE (verifyWith envOps.perm (indexComOf index) statement (streamOf m.wC.commitment m.tC.commitment revealed)
    deployedIndex.circuit.logRows)

/-- **The run up to the verifier's claims.** -/
structure Run where
  g : GoodStart
  index : Option (Prover.Committed indexShapeD)
  cols : Columns
  m : Mid
  revealed : List E
  r : Option (Commitments × Claims)

/-- `W`'s point: the witness claim's, the default if none. -/
def wPointR (r : Option (Commitments × Claims)) : Vector E wDataVars :=
  match r with
  | some (_, claims) => wPointOf claims.witness.point
  | none => default

/-- `T`'s point: the copy claim's, the default if none. -/
def tPointR (r : Option (Commitments × Claims)) : Vector E tDataVars :=
  match r with
  | some (_, claims) => tPointOf claims.copy.point
  | none => default

/-- The value the verifier's witness claim claims, `0` if none. -/
def wValueR (r : Option (Commitments × Claims)) : E :=
  match r with
  | some (_, claims) => claims.witness.value
  | none => 0

/-- The value the verifier's copy claim claims, `0` if none. -/
def tValueR (r : Option (Commitments × Claims)) : E :=
  match r with
  | some (_, claims) => claims.copy.value
  | none => 0

/-- **The end of a run**: `W`'s opening at its point with the value `wv`, the index's opening, `T`'s opening at its
point with the value `tv`, and the decision on the proof made with `T`'s data `data`. -/
noncomputable def endWith (wp : WProve) (x : Run) (wv tv : E) (data : Option TData) : OracleComp LSpec Bool := do
  let wO ← wp x.m.wC (wPointR x.r) wv
  let iO ← embedE (indexOpenE x.index x.r)
  let tO ← @lazyProve tZkLayout _ _ lazyOps _ (@fakePick tZkLayout tDataVars) Spec.Frame.logInvRate x.m.tC
    (tPointR x.r) tv
  embedE (x.g.1.2.2 (proofOfAll x.index data x.m.wC.commitment x.m.tC.commitment x.revealed x.r wO.1 iO tO.1))

/-- `T`'s data of a run. -/
def dataR (x : Run) : Option TData := tDataAt x.g.1.1 x.cols x.m.alpha

/-- The data's value at `W`'s point. -/
noncomputable def wDataValue (x : Run) : E := @ZkLayout.value wZkLayout _ (wDataOf x.cols) (wPointR x.r)

/-- The data's value at `T`'s point. -/
noncomputable def tDataValue (x : Run) : E := @ZkLayout.value tZkLayout _ (tWordsOf (dataR x)) (tPointR x.r)

/-! ## The games -/

/-- **The prefix of `gameA` and `gameB`**: the first phase, the index, the padding words and the columns, `W`, `α`,
`T`, `s`, the revealed values, the verifier's claims. -/
noncomputable def preAWith (wc : WCommit) (start : OracleComp ESpec GoodStart) : OracleComp LSpec Run := do
  let g ← embedE start
  let index ← indexL
  let padding ← padL
  let cols := columnsFrom g.1.2.1 padding.toArray
  let m ← midWith wc g.1.1 index
  let revealed := revealedAt deployedIndex cols.uC cols.vC m.s
  let r ← verifyL g.1.1 index m revealed
  return ⟨g, index, cols, m, revealed, r⟩

/-- `gameA`'s end: the openings claim the data's values, the proof made with `T`'s data. -/
noncomputable def contA (wp : WProve) (x : Run) : OracleComp LSpec Bool :=
  endWith wp x (wDataValue x) (tDataValue x) (dataR x)

/-- `gameB`'s end: the openings claim the verifier's values, the proof made whatever `T`'s data. -/
noncomputable def contB (wp : WProve) (x : Run) : OracleComp LSpec Bool :=
  endWith wp x (wValueR x.r) (tValueR x.r) (some ⟨#[], #[]⟩)

/-- `gameA` with `W`'s calls `wc`, `wp`. -/
noncomputable def gameAWith (wc : WCommit) (wp : WProve) (start : OracleComp ESpec GoodStart) :
    OracleComp LSpec Bool :=
  preAWith wc start >>= contA wp

/-- **`gameA`**: `hybT2` flat. -/
noncomputable def gameA (start : OracleComp ESpec GoodStart) : OracleComp LSpec Bool :=
  gameAWith wCommitLazy wProveLazy start

/-- **`gameB`**: the openings claim the verifier's values. -/
noncomputable def gameB (start : OracleComp ESpec GoodStart) : OracleComp LSpec Bool :=
  preAWith wCommitLazy start >>= contB wProveLazy

/-- The end of `gameLate`: the padding words, the revealed values of the columns of the cells `cellsOf g`, the
verifier's claims, `gameB`'s end. -/
noncomputable def contLate (cellsOf : GoodStart → Array K) (g : GoodStart)
    (index : Option (Prover.Committed indexShapeD)) (m : Mid) : OracleComp LSpec Bool := do
  let padding ← padL
  let cols := colsOf (cellsOf g) padding.toArray
  let revealed := revealedAt deployedIndex cols.uC cols.vC m.s
  let r ← verifyL g.1.1 index m revealed
  contB wProveLazy ⟨g, index, cols, m, revealed, r⟩

/-- **`gameLate cellsOf`**: the padding words drawn after `s`, the revealed values of the columns of `cellsOf`. -/
noncomputable def gameLate (cellsOf : GoodStart → Array K) (start : OracleComp ESpec GoodStart) :
    OracleComp LSpec Bool := do
  let g ← embedE start
  let index ← indexL
  let m ← midWith wCommitLazy g.1.1 index
  contLate cellsOf g index m

/-- The witness's cells. -/
def witnessCells (g : GoodStart) : Array K := cells deployedIndex.circuit g.1.2.1

/-! ## `hybT2` and the ideal world -/

section T

attribute [local instance] tZkLayout

/-- **`hybT2`'s game is `gameA` with `W`'s calls run as an environment's.** -/
theorem lazyGame_envT (start : OracleComp ESpec GoodStart) :
    lazyGame true (fun n _ ↦ fakePick n) (envTWith (Subtype.val <$> start)) =
      gameAWith wCommitEnv wProveEnv start := by
  have hv : ZkLayout.Valid tDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [lazyGame, lazyWorldWith, lazyOps_env, envTWith, embedE_bind', embedE_pure', bind_assoc, pure_bind,
    embedE_liftE', hv, ↓reduceIte, bind_map_left, prefixE, claimsE, gameAWith, preAWith, contA, endWith, midWith,
    indexL, padL, verifyL, wCommitEnv, wProveEnv, dataR, wDataValue, tDataValue]
  rfl

end T

section W

attribute [local instance] wZkLayout

/-- `gameA`'s prefix runs alike with `W`'s calls run by the game or as an environment's. -/
theorem preA_req (start : OracleComp ESpec GoodStart) :
    REq (preAWith wCommitEnv start) (preAWith wCommitLazy start) := by
  unfold preAWith midWith
  refine REq.bind (REq.refl _) fun g ↦ REq.bind (REq.refl _) fun index ↦ REq.bind (REq.refl _) fun padding ↦ ?_
  simp only [bind_assoc]
  refine REq.bind (REq.refl _) fun masks ↦ REq.bind ?_ fun made ↦ REq.refl _
  show REq (embedE (lazyCommit envOps _ _ masks)) (lazyCommit lazyOps _ _ masks)
  rw [← @toE_lazyCommit wZkLayout Membership.Zk.W.w_facts]
  exact REq.toE _

/-- `gameA`'s end runs alike with `W`'s opening run by the game or as an environment's. -/
theorem contA_req (x : Run) : REq (contA wProveEnv x) (contA wProveLazy x) := by
  unfold contA endWith
  refine REq.bind ?_ fun _ ↦ REq.refl _
  show REq (embedE (lazyProve envOps _ _ _ _ _)) (lazyProve lazyOps _ _ _ _ _)
  rw [← @toE_lazyProve wZkLayout Membership.Zk.W.w_facts]
  exact REq.toE _

/-- **`hybT2` outputs `true` as `gameA` does.** -/
theorem hybT2_pr (start : OracleComp ESpec GoodStart) :
    Pr{let b ← hybT2With (Subtype.val <$> start)}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameA start))}[b = true] := by
  show Pr{let b ← runRom (simulateQ (lazyImpl plainBase)
    (@lazyGame tZkLayout true (fun n _ ↦ @fakePick tZkLayout n) (envTWith (Subtype.val <$> start))))}[b = true] = _
  rw [lazyGame_envT]
  exact pr_eq_of_oeq (OEq.of_req (REq.bind (preA_req start) contA_req))

/-- **The ideal world outputs `true` as `gameLate` with no cell does.** -/
theorem ideal_pr (start : OracleComp ESpec GoodStart) :
    Pr{let b ← idealWith start}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (gameLate (fun _ ↦ #[]) start))}[b = true] := by
  unfold idealWith
  congr 2
  simp only [fakeProof, gameLate, contLate, contB, endWith, midWith, indexL, padL, verifyL, wCommitLazy, wProveLazy,
    blankColumns, bind_assoc, pure_bind]
  rfl

end W

/-- info: 'Membership.Zk.Compose.hybT2_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hybT2_pr

/-- info: 'Membership.Zk.Compose.ideal_pr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ideal_pr

end Membership.Zk.Compose

end
