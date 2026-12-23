-- New here: the deployed membership prover with leanPCS's tree hash a call of its own, in the games' monads.
module

public import Membership.Zk.Compose.End.Pre
public import Membership.Completeness.Natural

/-!
# The deployed prover with the tree hash a call

`Spec.Membership.proveCellsWith` makes its commitments and openings with leanPCS's prover over `π`, whose Merkle
digests are SHAKE256-320 over `π`. `proveCellsH` is the same prover with those digests a function `H` of its own
(`LeanPcs.Prover.commitH`, `proveH`), as leanPCS's zero-knowledge transfer reads them.

* `proveCellsWith_eq_proveCellsH`: at `H = SHAKE256-320` over `π` it is `proveCellsWith`.
* `proveCellsH_natural`: a monad morphism commutes with it.
* `honestZ`, `honestE`: the deployed prover in the transfer's oracles (`ZSpec`: `H` a call) and in an environment's
  (`ESpec`, `envOps`); `toOracleComp_honestProof`: `Security.Membership.honestProof` is `honestZ` with SHAKE256-320
  the sponge (`toModel`); `embedE_honestE`: in the game, `honestE` is `honestZ` (`embedZ`).
* `honestWith start`: after a first phase, the deployed prover's proof of its statement and its decision, in the
  two-oracle random-oracle model.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanVM.Prover (grindTries)

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (draw : UInt64 → Nat → m (List K))

/-- **The honest prover with the tree hash `H`** (`proveCellsWith`, its commitments and openings by
`LeanPcs.Prover.commitH`, `proveH` at the prover's grinding tries). -/
def proveCellsH (index : Index) (statement : Statement) (cells : Array K) : m (Option Proof) := do
  let mv := index.vars
  let np := 2 ^ (mv - 1)
  let logRows := index.circuit.logRows
  let some indexCommitted ← LeanPcs.Prover.commitH H π ⟨index.vars, Spec.Frame.logInvRate⟩
      (toWords index.vars index.table) | return none
  let indexCom := indexCommitted.commitment
  let padding := (← draw Spec.Chacha.streamPadding (3 * (2 ^ logRows - index.circuit.usedRows))).toArray
  let (u, v) := columnsOf index cells padding
  let (uC, vC) := (coefficients (mv - 1) 0 u, coefficients (mv - 1) 0 v)
  let (lowDraws, highDraws) := wDraws (mv + 2)
  let mut maskLow : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in lowDraws do
    maskLow := maskLow.set! lane (← draw stream count).toArray
  let mut maskHigh : Array (Array K) := Array.replicate 64 #[]
  for (lane, stream, count) in highDraws do
    maskHigh := maskHigh.set! lane (← draw stream count).toArray
  let wWords := wTable (mv + 2) (uC ++ vC) (maskLow.getD · #[]) (maskHigh.getD · #[])
  let some wCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 2, Spec.Frame.logInvRate⟩ (toWords (mv + 2) wWords)
    | return none
  let wRoot := LeanPcs.digestBytes wCommitted.commitment.root
  let wOod := wCommitted.commitment.oodValue
  let chain ← Chain.initWith π (label indexCom statement)
  let (alpha, chain) ← (chain.absorbAll [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod]).sampleWith π
  let hC := hCoefficients index u v alpha
  let (qC, ddC) := quotientCoefficients index statement.words uC vC hC alpha
  let some data := tableData np qC ddC hC (index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0)
    | return none
  let chunks := 2 ^ kernelBits mv / maskChunk mv
  let mut tMasks : Array (Array K) := Array.replicate (64 * chunks) #[]
  for (lane, c, stream, count) in tDraws mv do
    tMasks := tMasks.set! (lane * chunks + c) (← draw stream count).toArray
  let tWords := tTable mv data fun lane c ↦ tMasks.getD (lane * chunks + c) #[]
  let some tCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 4, Spec.Frame.logInvRate⟩ (toWords (mv + 4) tWords)
    | return none
  let tRoot := LeanPcs.digestBytes tCommitted.commitment.root
  let tOod := tCommitted.commitment.oodValue
  let (s, _) ← (chain.absorbAll [(rootHalves tRoot).1, (rootHalves tRoot).2, tOod]).sampleWith π
  let revealed := revealedAt index uC vC s
  let stream := [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod, (rootHalves tRoot).1, (rootHalves tRoot).2,
    tOod] ++ revealed
  let some (commitments, claims) ← verifyWith π indexCom statement stream logRows | return none
  let some wOpening ← LeanPcs.Prover.proveH H π wCommitted (toPoint _ claims.witness.point) grindTries
    | return none
  let some iOpening ← LeanPcs.Prover.proveH H π indexCommitted (toPoint _ claims.wiring.point) grindTries
    | return none
  let some tOpening ← LeanPcs.Prover.proveH H π tCommitted (toPoint _ claims.copy.point) grindTries
    | return none
  let pcsClaims := claims.pcsClaims indexCom commitments
  return some ⟨wRoot ++ tRoot ++ ([wOod, tOod] ++ revealed).flatMap elementBytes,
    pcsClaims.zip [wOpening, iOpening, tOpening]⟩

end With

/-- **At SHAKE256-320 over `π`, the prover with the tree hash a call is the honest prover.** -/
theorem proveCellsWith_eq_proveCellsH {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)
    (draw : UInt64 → Nat → m (List K)) (index : Index) (statement : Statement) (cells : Array K) :
    proveCellsWith π draw index statement cells =
      proveCellsH (LeanPcs.shake256_320With π) π draw index statement cells := by
  unfold proveCellsWith proveCellsH Index.commitWith
  simp only [LeanPcs.Prover.commit_eq_commitH, LeanPcs.Prover.prove_eq_proveH]
  rfl

section Natural

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind in
/-- **A monad morphism commutes with the prover with the tree hash a call.** -/
theorem proveCellsH_natural (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
    (draw : UInt64 → Nat → m (List K)) (index : Index) (statement : Statement) (cells : Array K) :
    φ (proveCellsH H π draw index statement cells) =
      proveCellsH (fun x ↦ φ (H x)) (fun y ↦ φ (π y)) (fun s c ↦ φ (draw s c)) index statement cells := by
  unfold proveCellsH
  repeat' (first
    | exact hpure _
    | (refine bind_congr fun _ ↦ ?_)
    | split
    | (simp only [hbind, hpure, Membership.Completeness.forIn_natural φ hpure hbind,
        LeanPcs.Prover.commitH_natural φ hpure hbind, Membership.Completeness.initWith_natural φ hpure hbind,
        Membership.Completeness.sampleWith_natural φ hpure hbind,
        Membership.Completeness.verifyWith_natural φ hpure hbind,
        LeanPcs.Prover.proveH_natural φ hpure hbind]))

end Natural

/-! ## In the games' monads -/

/-- **The deployed prover in the transfer's oracles**: the tree hash a call of `H` (`callH`), `π` a call
(`callPi`), the coins fresh uniform words (`Security.Membership.uniformDraw`). -/
def honestZ (statement : Statement) (witness : Witness) : OracleComp ZSpec (Option Proof) :=
  proveCellsH callH callPi (fun s c ↦ liftZ (Security.Membership.uniformDraw s c)) deployedIndex statement
    (cells deployedIndex.circuit witness)

/-- **The deployed prover in an environment's oracles** (`envOps`). -/
def honestE (statement : Statement) (witness : Witness) : OracleComp ESpec (Option Proof) :=
  proveCellsH envOps.hash envOps.perm (fun s c ↦ liftE (Security.Membership.uniformDraw s c)) deployedIndex
    statement (cells deployedIndex.circuit witness)

/-- **The deployed prover after a first phase, in the two-oracle random-oracle model**: the phase, the deployed
prover's proof of its statement from its witness (`honestE`), its decision. -/
noncomputable def honestWith (start : OracleComp ESpec Start) : ProbComp Bool :=
  runRom (simulateQ (lazyImpl plainBase) (embedE (start >>= fun s ↦ honestE s.1 s.2.1 >>= s.2.2)))

/-- **The honest proof, read in VCVio, is `honestZ` with SHAKE256-320 the sponge over the permutation.** -/
theorem toOracleComp_honestProof (statement : Statement) (witness : Witness) :
    Rpm.toOracleComp (Security.Membership.honestProof statement witness) =
      simulateQ toModel (honestZ statement witness) := by
  rw [Security.Membership.honestProof, proveWith, proveIndexWith, proveCellsWith_eq_proveCellsH,
    proveCellsH_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl) Rpm.toOracleComp_bind, honestZ,
    proveCellsH_natural (fun x ↦ simulateQ toModel x) (fun _ ↦ simulateQ_pure _ _)
      (fun _ _ ↦ simulateQ_bind _ _ _)]
  have hL : (fun (s : UInt64) (c : Nat) ↦ simulateQ toModel (liftZ (Security.Membership.uniformDraw s c))) =
      fun s c ↦ Rpm.toOracleComp (Security.Membership.uniformDraw s c) := by
    funext s c
    rw [liftZ, Rpm.Free.map_interp askZ (m := OracleComp ZSpec)
      (n := OracleComp Common.RandomPermutationOracles) (fun x ↦ simulateQ toModel x)
      (fun _ ↦ simulateQ_pure _ _) (fun _ _ ↦ simulateQ_bind _ _ _), Rpm.toOracleComp]
    congr 1
    funext q
    rcases q with n | x | y <;> simp [askZ, toModel, Rpm.askOracle]
  have hH : (fun x ↦ simulateQ toModel (callH x)) = LeanPcs.shake256_320With Common.queryPermutation := by
    funext x; simp [callH, toModel]
  have hF : (fun x ↦ simulateQ toModel (callPi x)) = Common.queryPermutation := by
    funext x; simp [callPi, toModel, Common.queryPermutation]
  have hS : (fun x ↦ Rpm.toOracleComp (LeanPcs.shake256_320With Rpm.queryPermutation x)) =
      LeanPcs.shake256_320With Common.queryPermutation := by
    funext x
    rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ Rpm.toOracleComp x) (fun _ ↦ rfl)
      Rpm.toOracleComp_bind]
    simp only [Rpm.toOracleComp_queryPermutation]
  rw [hL, hH, hF, hS]
  simp only [Rpm.toOracleComp_queryPermutation]

/-- **In the game, the deployed prover in an environment is the deployed prover in the transfer's oracles.** -/
theorem embedE_honestE (statement : Statement) (witness : Witness) :
    embedE (honestE statement witness) = embedZ (honestZ statement witness) := by
  have _ : ZkLayout := Membership.Zk.W.wZkLayout
  rw [honestE, honestZ, proveCellsH_natural (fun x ↦ embedE x) embedE_pure' embedE_bind',
    proveCellsH_natural (fun x ↦ embedZ x) embedZ_pure embedZ_bind, embedE_envOps_hash, embedE_envOps_perm,
    ← lazyOps_hash, ← lazyOps_perm]
  congr 1
  funext s c
  rw [← lazyOps_lift]
  exact embedE_liftE _

/-- info: 'Membership.Zk.Compose.toOracleComp_honestProof' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms toOracleComp_honestProof

/-- info: 'Membership.Zk.Compose.embedE_honestE' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms embedE_honestE

end Membership.Zk.Compose

end
