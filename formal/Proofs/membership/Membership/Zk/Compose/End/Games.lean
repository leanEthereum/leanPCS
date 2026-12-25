-- New here: membership's zero-knowledge hybrids as environments of leanPCS's one-opening steps, for `W` and for `T`.
module

public import Membership.Zk.Compose.End.Sim
public import Membership.Zk.W.Deployed
public import Membership.Zk.T.Req
public import LeanPcs.Zk.Masked.Step.EnvNatural

/-!
# Membership's zero-knowledge hybrids

leanPCS's zero-knowledge steps (`RomCloseLazy`, `LazyCloseFake`, `RefuseClose`) hold for one opening in a masked
layout beside any **environment** (`LeanPcs.Zk.Masked.Environment`): a computation that asks coins, `H`, `π`, `π⁻¹`,
may reprogram `H`, chooses the data, then the point from the commitment, then decides from the opening. Membership's
proof is cut twice into an environment and one opening:

* **`envW`**, around `W`'s commitment and opening (`W`'s layout, `wZkLayout`): the index committed and the padding
  drawn, the columns (`W`'s data); from `W`'s commitment, `α`, `T`'s data, `T`'s honest commitment in its layout
  (`maskedCommitH`), `s`, the revealed values and the verifier's claims (`W`'s point); from `W`'s opening, the
  index's opening, `T`'s honest opening (`zkProveStopH`) and the distinguisher on the proof.
* **`envT`**, around `T`'s (`T`'s layout, `tZkLayout`): as `envW` with `W` simulated, its commitment and opening
  Merkle-lazy on the simulator's table (`lazyCommit`, `lazyProve` with `fakePick`, run with an environment's calls,
  `envOps`).

Both run every commitment and opening, whatever fails: the distinguisher gets `none` if the index's commitment or
an opening gives none, `T`'s data is degenerate (`tableData`) or the verifier rejects the stream; the world is
`false` if `T`'s commitment is refused at every attempt (as `realGameE` is when the opened commitment is). So the
hybrids line up step by step:

| hybrid | world |
| --- | --- |
| `hybW1` | `romWorldE envW`: both commitments and openings honest |
| `hybW2` | `lazyWorld true fakePick envW`: `W` simulated |
| `hybT1` | `romWorldE envT`: the same as `hybW2` (`BoundaryEq`) |
| `hybT2` | `lazyWorld true fakePick envT`: `W` and `T` simulated |

`hybT2` still reads the witness: through `T`'s and `W`'s values at their points (the openings' claimed values) and
the revealed values `X, C, S`; `Steps.lean` states what is left to the ideal world.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Spec.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)

/-! ## The prover's pieces -/

/-- The columns `ũ`, `ṽ` on `T'` and their coefficients. -/
structure Columns where
  u : Array K
  v : Array K
  uC : Array K
  vC : Array K

/-- **The columns of a witness** with the padding words (`columnsOf`), and their coefficients. -/
def columnsFrom (witness : Witness) (padding : Array K) : Columns :=
  let uv := columnsOf (deployedIndex ()) (cells (deployedIndex ()).circuit witness) padding
  ⟨uv.1, uv.2, coefficients ((deployedIndex ()).vars - 1) 0 uv.1, coefficients ((deployedIndex ()).vars - 1) 0 uv.2⟩

/-- The padding words the prover draws: `x, y, c` of each padding row. -/
def paddingCount : Nat := 3 * (2 ^ (deployedIndex ()).circuit.logRows - (deployedIndex ()).circuit.usedRows)

/-- **`W`'s data**: the columns' coefficients, `ũ`'s then `ṽ`'s. -/
def wDataOf (cols : Columns) : Vector K (2 ^ wDataVars) := toWords wDataVars (cols.uC ++ cols.vC)

/-- The index's shape. -/
abbrev indexShapeD : Shape := ⟨(deployedIndex ()).vars, Spec.Frame.logInvRate⟩

/-- **`T`'s data** (`tableData`) at `α`: none where the prover gives no proof. -/
def tDataAt (statement : Statement) (cols : Columns) (alpha : E) : Option TData :=
  let np := 2 ^ ((deployedIndex ()).vars - 1)
  let hC := hCoefficients (deployedIndex ()) cols.u cols.v alpha
  let qd := quotientCoefficients (deployedIndex ()) statement.words cols.uC cols.vC hC alpha
  tableData np qd.1 qd.2 hC ((deployedIndex ()).sigmaU.getD (np - 1) 0 * (deployedIndex ()).sigmaV.getD (np - 1) 0)

/-- **`T`'s data as words** (`tDataOf`'s order): three columns of three limbs of `8 · 2^xb` words, then `B₁`'s limbs;
the zero data for none. -/
def tWordsOf (data : Option TData) : Vector K tDataLen :=
  let d := data.getD ⟨#[], #[]⟩
  let len := 2 ^ (kernelBits tKernel + 3)
  Vector.ofFn fun k ↦
    if k.val < 9 * len then ((d.columns.getD (k.val / len / 3) #[]).getD (k.val / len % 3) #[]).getD (k.val % len) 0
    else d.b1.getD (k.val - 9 * len) 0

/-- **`W`'s data point** of the witness claim's point (`embedPoint` inserts `1, 0` after `19` coordinates). -/
def wPointOf (point : List E) : Vector E wDataVars := toPoint _ (point.take 19 ++ point.drop 21)

/-- **`T`'s data point** of the copy claim's point (`tEmbedPoint` inserts the limb coordinates and `0` after `20`). -/
def tPointOf (point : List E) : Vector E tDataVars := toPoint _ (point.take 20 ++ point.drop 23)

/-- The stream the verifier reads: each root's two scalars and its answer, then the revealed values. -/
def streamOf (wCom tCom : Commitment) (revealed : List E) : List E :=
  [(rootHalves (digestBytes wCom.root)).1, (rootHalves (digestBytes wCom.root)).2, wCom.oodValue,
    (rootHalves (digestBytes tCom.root)).1, (rootHalves (digestBytes tCom.root)).2, tCom.oodValue] ++ revealed

/-- **The proof** (`proveCellsWith`'s end): the transcript, two roots and seven scalars, and the three claims' bytes
with their openings. -/
def proofOf (indexCom wCom tCom : Commitment) (revealed : List E) (commitments : Commitments) (claims : Claims)
    (wO iO tO : Spec.Bytes) : Proof :=
  ⟨digestBytes wCom.root ++ digestBytes tCom.root ++ ([wCom.oodValue, tCom.oodValue] ++ revealed).flatMap elementBytes,
    (claims.pcsClaims indexCom commitments).zip [wO, iO, tO]⟩

/-! ## The phases as an environment's computations -/

section Env

variable (statement : Statement) (witness : Witness) (distinguisher : Security.Membership.Distinguisher)

/-- **The first phase**: the index committed with the tree hash `H`, the padding words drawn, the columns. -/
def prefixE : OracleComp ESpec (Option (Prover.Committed indexShapeD) × Columns) := do
  let index ← Prover.commitH envOps.hash envOps.perm indexShapeD
    (toWords (deployedIndex ()).vars (deployedIndex ()).table)
  let padding ← liftE (Security.Membership.uniformDraw Spec.Chacha.streamPadding paddingCount)
  return (index, columnsFrom witness padding.toArray)

/-- **`α`**: the chain on the label, `W`'s root and answer absorbed, a challenge; the chain after it. -/
def alphaE (indexCom wCom : Commitment) : OracleComp ESpec (E × Chain) := do
  let chain ← Chain.initWith envOps.perm (label indexCom statement)
  (chain.absorbAll [(rootHalves (digestBytes wCom.root)).1, (rootHalves (digestBytes wCom.root)).2,
    wCom.oodValue]).sampleWith envOps.perm

/-- **`s`, the revealed values and the verifier's claims**, after `T`'s commitment. -/
def claimsE (indexCom wCom tCom : Commitment) (chain : Chain) (cols : Columns) :
    OracleComp ESpec (List E × Option (Commitments × Claims)) := do
  let (s, _) ← (chain.absorbAll [(rootHalves (digestBytes tCom.root)).1, (rootHalves (digestBytes tCom.root)).2,
    tCom.oodValue]).sampleWith envOps.perm
  let revealed := revealedAt (deployedIndex ()) cols.uC cols.vC s
  let r ← verifyWith envOps.perm indexCom statement (streamOf wCom tCom revealed) (deployedIndex ()).circuit.logRows
  return (revealed, r)

/-- **The index's opening** at the wiring claim's point; none if the index or the claims are none. -/
def indexOpenE (index : Option (Prover.Committed indexShapeD)) (r : Option (Commitments × Claims)) :
    OracleComp ESpec (Option Spec.Bytes) :=
  match index, r with
  | some idx, some (_, claims) => Prover.proveH envOps.hash envOps.perm idx (toPoint _ claims.wiring.point) grindTries
  | _, _ => pure none

/-- **The proof made**: none if the index, `T`'s data, the claims or an opening is none. -/
def proofOfAll (index : Option (Prover.Committed indexShapeD)) (data : Option TData) (wCom tCom : Commitment)
    (revealed : List E) (r : Option (Commitments × Claims)) (wO iO tO : Option Spec.Bytes) : Option Proof :=
  match index, data, r, wO, iO, tO with
  | some idx, some _, some (commitments, claims), some wO, some iO, some tO =>
    some (proofOf idx.commitment wCom tCom revealed commitments claims wO iO tO)
  | _, _, _, _, _, _ => none

/-- **A first phase's result**: a statement, a witness, and how to decide from the proof (none if none is made). -/
abbrev Start : Type := Statement × Witness × (Option Proof → OracleComp ESpec Bool)

/-- The index's commitment, or the default commitment if it gives none. -/
def indexComOf (index : Option (Prover.Committed indexShapeD)) : Commitment :=
  (index.map (·.commitment)).getD default

section W

attribute [local instance] wZkLayout

/-- **`W`'s environment** after a first phase `start` that gives the statement, the witness and how to decide from
the proof: `W`'s data the columns; from `W`'s commitment, `α`, `T`'s honest commitment, `s` and the claims, `W`'s
point; from `W`'s opening, the index's opening, `T`'s honest opening, the decision. `false` if `T` is refused at every
attempt. -/
noncomputable def envWWith (start : OracleComp ESpec Start) : Environment := do
  let (statement, witness, decide) ← start
  let (index, cols) ← prefixE witness
  return {
    n := wDataVars
    logInvRate := Spec.Frame.logInvRate
    data := wDataOf cols
    choosePoint := fun wCom ↦ do
      let (alpha, ch) ← alphaE statement (indexComOf index) wCom
      let data := tDataAt statement cols alpha
      let masks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
      match ← @maskedCommitH tZkLayout _ _ envOps.hash envOps.perm tDataVars Spec.Frame.logInvRate
          (tWordsOf data) masks with
      | none => return (default, fun _ ↦ pure false)
      | some tCommitted =>
        let (revealed, r) ← claimsE statement (indexComOf index) wCom tCommitted.commitment ch cols
        let wPoint := match r with
          | some (_, claims) => wPointOf claims.witness.point
          | none => default
        return (wPoint, fun wO ↦ do
          let iO ← indexOpenE index r
          let tO ← @zkProveStopH tZkLayout _ _ envOps.hash envOps.perm _ _ tCommitted
            (match r with
              | some (_, claims) => tPointOf claims.copy.point
              | none => default) grindTries
          decide (proofOfAll index data wCom tCommitted.commitment revealed r wO iO tO)) }

/-- **`W`'s environment** for a statement, a witness and a distinguisher. -/
noncomputable def envW : Environment := envWWith (pure (statement, witness, fun proof ↦ liftE (distinguisher proof)))

end W

section T

attribute [local instance] tZkLayout

/-- **`T`'s environment** after a first phase `start` (as `envWWith`): `W`'s masks and its Merkle-lazy commitment on
the simulator's table, `α`, `T`'s data; from `T`'s commitment, `s` and the claims, `W`'s Merkle-lazy opening at its
point with the data's value there, the index's opening, `T`'s point; from `T`'s opening, the decision. `false` if `T`
is refused at every attempt (by the game). -/
noncomputable def envTWith (start : OracleComp ESpec Start) : Environment := do
  let (statement, witness, decide) ← start
  let (index, cols) ← prefixE witness
  let wMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  let made ← lazyCommit envOps (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate wMasks
  let wCommitted := made.getD (LeanPcs.Zk.LazyCommitted.none wDataVars)
  let (alpha, ch) ← alphaE statement (indexComOf index) wCommitted.commitment
  let data := tDataAt statement cols alpha
  return {
    n := tDataVars
    logInvRate := Spec.Frame.logInvRate
    data := tWordsOf data
    choosePoint := fun tCom ↦ do
      let (revealed, r) ← claimsE statement (indexComOf index) wCommitted.commitment tCom ch cols
      let wPoint := match r with
        | some (_, claims) => wPointOf claims.witness.point
        | none => default
      let (wO, _) ← @lazyProve wZkLayout _ _ envOps _ (@fakePick wZkLayout wDataVars) Spec.Frame.logInvRate
        wCommitted wPoint
        (@ZkLayout.value wZkLayout _ (wDataOf cols) wPoint)
      let iO ← indexOpenE index r
      return (match r with
          | some (_, claims) => tPointOf claims.copy.point
          | none => default,
        fun tO ↦ decide (proofOfAll index data wCommitted.commitment tCom revealed r wO iO tO)) }

/-- **`T`'s environment** for a statement, a witness and a distinguisher. -/
noncomputable def envT : Environment := envTWith (pure (statement, witness, fun proof ↦ liftE (distinguisher proof)))

end T

end Env

/-! ## The hybrids -/

section Hybrids

variable (start : OracleComp ESpec Start)

/-- `hybW1` after a first phase. -/
noncomputable def hybW1With : ProbComp Bool := @romWorldE wZkLayout (envWWith start)

/-- `hybW2` after a first phase. -/
noncomputable def hybW2With : ProbComp Bool :=
  @lazyWorld wZkLayout true (fun n _ ↦ @fakePick wZkLayout n) (envWWith start)

/-- `hybT1` after a first phase. -/
noncomputable def hybT1With : ProbComp Bool := @romWorldE tZkLayout (envTWith start)

/-- `hybT2` after a first phase. -/
noncomputable def hybT2With : ProbComp Bool :=
  @lazyWorld tZkLayout true (fun n _ ↦ @fakePick tZkLayout n) (envTWith start)

variable (statement : Statement) (witness : Witness) (distinguisher : Security.Membership.Distinguisher)

/-- **`W` and `T` honest**, the tree hash a call of `H`, in the two-oracle random-oracle model. -/
noncomputable def hybW1 : ProbComp Bool := @romWorldE wZkLayout (envW statement witness distinguisher)

/-- **`W` simulated** (Merkle-lazy, on the simulator's table), `T` honest. -/
noncomputable def hybW2 : ProbComp Bool :=
  @lazyWorld wZkLayout true (fun n _ ↦ @fakePick wZkLayout n) (envW statement witness distinguisher)

/-- **`W` simulated, `T` honest**, cut around `T`. -/
noncomputable def hybT1 : ProbComp Bool := @romWorldE tZkLayout (envT statement witness distinguisher)

/-- **`W` and `T` simulated.** -/
noncomputable def hybT2 : ProbComp Bool :=
  @lazyWorld tZkLayout true (fun n _ ↦ @fakePick tZkLayout n) (envT statement witness distinguisher)

end Hybrids

end Membership.Zk.Compose

end
