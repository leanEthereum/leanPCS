-- New here: the deployed prover's reports, with the ones a union over the game's calls bounds set apart.
module

public import Membership.Zk.Compose.Real.Flags

/-!
# The reports set apart

The reporting prover with a second report (`proveCellsHFG2`): `T`'s data missing (`α ∈ alphaBad`), or a coordinate
`1` in the witness claim's data point (`t = 1`). Each is a Keccak-256 challenge of the transcript in a set of at most
`2^24 + 7` values, so a union over the game's calls bounds them (`Causes` in `BadAt.lean`); every other report shows
in the masked prover's own run (`KFlags`, `Couple2.lean`).

* `proveCellsHFG2`, `deployedF2`, `deployedGameF2`; their first outputs are `proveCellsHFG`'s, `deployedF`'s and
  `deployedGameF`'s (`fst_proveCellsHFG2`, `fst_deployedF2`, `fst_deployedGameF2`).
* `relTriple_proveCellsHFG2`: tables coupled equal give one law.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Keccak
  Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs LeanPcs.Zk.Masked Spec.LeanPcs.Prover LeanPcs.Prover Spec.Membership
open Spec.Prover (grindTries)

/-- **The second report of a claim**: a coordinate `1` in the witness claim's data point. -/
def tOneOf (claims : Claims) : Bool := !((wPointOf claims.witness.point).toList.all (· != 1))

section With

variable {m : Type → Type} [Monad m] (H : List UInt8 → m Digest320) (π : KeccakState → m KeccakState)
  (draw : UInt64 → Nat → m (List K))

/-- **The second reporting prover after `T`'s commitment**: `s`, the revealed values, the verifier's claims (none:
no report), the openings (`openingsHFG`) and the second report `tOneOf` of the claims. -/
def tailHFG2 (index : Index) (statement : Statement) {nI nW nT : Nat}
    (indexCommitted : Prover.Committed ⟨nI, Spec.Frame.logInvRate⟩)
    (wCommitted : Prover.Committed ⟨nW, Spec.Frame.logInvRate⟩)
    (tCommitted : Prover.Committed ⟨nT, Spec.Frame.logInvRate⟩) (uC vC : Array K) (chain : Chain) :
    m ((Option Proof × Bool) × Bool) := do
  let wRoot := Spec.LeanPcs.digestBytes wCommitted.commitment.root
  let wOod := wCommitted.commitment.oodValue
  let tRoot := Spec.LeanPcs.digestBytes tCommitted.commitment.root
  let tOod := tCommitted.commitment.oodValue
  let (s, _) ← (chain.absorbAll [(rootHalves tRoot).1, (rootHalves tRoot).2, tOod]).sampleWith π
  let revealed := revealedAt index uC vC s
  let stream := [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod, (rootHalves tRoot).1, (rootHalves tRoot).2,
    tOod] ++ revealed
  let some (commitments, claims) ← verifyWith π indexCommitted.commitment statement stream index.circuit.logRows
    | return ((none, false), false)
  (fun r ↦ (r, tOneOf claims)) <$> openingsHFG H π indexCommitted wCommitted tCommitted commitments claims
    (wRoot ++ tRoot ++ ([wOod, tOod] ++ revealed).flatMap elementBytes)

/-- **The reporting prover with the second report** (`proveCellsHFG`'s steps; the second report `true` where `T`'s
data is missing, and `tOneOf` of the verifier's claims). -/
def proveCellsHFG2 (wTbl : Array K → m (Array K)) (tTbl : TData → m (Array K)) (mv : Nat) (index : Index)
    (statement : Statement) (cells : Array K) : m ((Option Proof × Bool) × Bool) := do
  let np := 2 ^ (mv - 1)
  let logRows := index.circuit.logRows
  let some indexCommitted ← LeanPcs.Prover.commitH H π ⟨index.vars, Spec.Frame.logInvRate⟩
      (toWords index.vars index.table) | return ((none, true), false)
  let indexCom := indexCommitted.commitment
  let padding := (← draw Spec.Chacha.streamPadding (3 * (2 ^ logRows - index.circuit.usedRows))).toArray
  let (u, v) := columnsOf index cells padding
  let (uC, vC) := (coefficients (mv - 1) 0 u, coefficients (mv - 1) 0 v)
  let wWords ← wTbl (uC ++ vC)
  let some wCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 2, Spec.Frame.logInvRate⟩ (toWords (mv + 2) wWords)
    | return ((none, true), false)
  let wBad ← oodBad π wCommitted
  (fun r ↦ ((r.1.1, wBad || r.1.2), r.2)) <$> do
  let wRoot := Spec.LeanPcs.digestBytes wCommitted.commitment.root
  let wOod := wCommitted.commitment.oodValue
  let chain ← Chain.initWith π (label indexCom statement)
  let (alpha, chain) ← (chain.absorbAll [(rootHalves wRoot).1, (rootHalves wRoot).2, wOod]).sampleWith π
  let hC := hCoefficients index u v alpha
  let (qC, ddC) := quotientCoefficients index statement.words uC vC hC alpha
  let some data := tableData np qC ddC hC (index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0)
    | return ((none, true), true)
  let tWords ← tTbl data
  let some tCommitted ← LeanPcs.Prover.commitH H π ⟨mv + 4, Spec.Frame.logInvRate⟩ (toWords (mv + 4) tWords)
    | return ((none, true), false)
  let tBad ← oodBad π tCommitted
  (fun r ↦ ((r.1.1, tBad || r.1.2), r.2)) <$>
    tailHFG2 H π index statement indexCommitted wCommitted tCommitted uC vC chain

variable [LawfulMonad m]

/-- **The first output of `proveCellsHFG2` is `proveCellsHFG`.** -/
theorem fst_proveCellsHFG2 (wTbl : Array K → m (Array K)) (tTbl : TData → m (Array K)) (mv : Nat) (index : Index)
    (statement : Statement) (cells : Array K) :
    Prod.fst <$> proveCellsHFG2 H π draw wTbl tTbl mv index statement cells =
      proveCellsHFG H π draw wTbl tTbl mv index statement cells := by
  unfold proveCellsHFG2 proveCellsHFG tailHFG2
  simp only [map_bind]
  repeat' (first
    | (refine bind_congr fun _ ↦ ?_)
    | (split <;> simp_all only [map_bind, map_pure, Functor.map_map]))

end With

/-- **The tables respected**: the second reporting prover with two table draws coupled equal has one law. -/
theorem relTriple_proveCellsHFG2 (H : List UInt8 → ProbComp Digest320) (π : KeccakState → ProbComp KeccakState)
    (draw : UInt64 → Nat → ProbComp (List K)) {w₁ w₂ : Array K → ProbComp (Array K)}
    {t₁ t₂ : TData → ProbComp (Array K)} (hw : ∀ d, RelTriple (w₁ d) (w₂ d) (EqRel _))
    (ht : ∀ d, RelTriple (t₁ d) (t₂ d) (EqRel _)) (mv : Nat) (index : Index) (statement : Statement)
    (cells : Array K) :
    RelTriple (proveCellsHFG2 H π draw w₁ t₁ mv index statement cells)
      (proveCellsHFG2 H π draw w₂ t₂ mv index statement cells) (EqRel _) := by
  unfold proveCellsHFG2 tailHFG2 openingsHFG
  simp only [map_eq_bind_pure_comp, bind_assoc]
  repeat' (first
    | exact relTriple_refl _
    | (refine relTriple_bind (hw _) fun _ _ h ↦ ?_; cases h)
    | (refine relTriple_bind (ht _) fun _ _ h ↦ ?_; cases h)
    | (refine relTriple_bind (relTriple_refl _) fun _ _ h ↦ ?_; cases h)
    | (split <;> try simp_all only [bind_assoc]))

/-- **The second reporting prover in the random-permutation model** (`deployedF`'s, with the second report). -/
def deployedF2 (statement : Statement) (witness : Witness) : Rpm.Comp ((Option Proof × Bool) × Bool) :=
  proveCellsHFG2 (Spec.LeanPcs.shake256_320With Rpm.queryPermutation) Rpm.queryPermutation
    Security.Membership.uniformDraw (deployedWTbl Security.Membership.uniformDraw (deployedIndex ()).vars)
    (deployedTTbl Security.Membership.uniformDraw (deployedIndex ()).vars) (deployedIndex ()).vars (deployedIndex ())
    statement (cells (deployedIndex ()).circuit witness)

/-- `deployedF2`'s first output is `deployedF`. -/
theorem fst_deployedF2 (statement : Statement) (witness : Witness) :
    Prod.fst <$> deployedF2 statement witness = deployedF statement witness := by
  unfold deployedF2 deployedF proveCellsHF proveCellsHFAt
  exact fst_proveCellsHFG2 _ _ _ _ _ _ _ _ _

section Games

variable {γ : Type} (pre : Rpm.Comp γ) (sel : γ → Option (Statement × Witness))
  (dec : γ → Option Proof → Rpm.Comp Bool)

/-- **The deployed game with both reports**: its bit, the report, the second report. -/
def deployedGameF2 : Rpm.Comp ((Bool × Bool) × Bool) :=
  pre >>= fun c ↦ match sel c with
    | none => pure ((false, false), false)
    | some (st, w) => deployedF2 st w >>= fun pb ↦ (fun b ↦ ((b, pb.1.2), pb.2)) <$> dec c pb.1.1

/-- `deployedGameF2`'s first output is `deployedGameF`. -/
theorem fst_deployedGameF2 : Prod.fst <$> deployedGameF2 pre sel dec = deployedGameF pre sel dec := by
  unfold deployedGameF2 deployedGameF
  simp only [map_bind]
  refine bind_congr fun c ↦ ?_
  rcases sel c with _ | ⟨st, w⟩
  · rfl
  · simp only [← fst_deployedF2 st w, bind_map_left, map_bind, Functor.map_map]

end Games

end Membership.Zk.Compose

end
