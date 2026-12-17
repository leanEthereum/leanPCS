-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsPhaseF.lean` (the current protocol's phase).
-- The transcript is `formal/Statement5`'s (`reduceWith5`, label `membership-v5z`); Keccak-256 over a permutation and
-- the lazily sampled permutation are leanerVM's (branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import ZK.PcsFSClosed
import PcsQuotient5

/-!
# v5z's challenge phase, with tracked queries

The transcript `membership-v5z` (`V5zCore.transcript5`, `PcsQuotient5.reduceWith5`): `W`'s commitment (root, its
out-of-domain point, its answer), `α`; `T`'s commitment, `s`; `X, C, Y, V, next_u, next_v`; `c₀`, `c₂₃`, `r`.

* **`challengePhase5 c stmt rv`**: the phase of a prover whose roots are uniform and whose revealed scalars (the two
  out-of-domain answers and `X, C, Y, V` at `s`) come from `rv`, over the model's permutation (`edgePerm`): the
  index's commitment (public), the chain, the challenges, and **the claims, a function of the transcript prefix**
  (`claimsAt5` of the challenges, the revealed scalars and the public `next_u, next_v`; `claims_of_prefix`).
* **`phaseF5 c stmt`**: the same with each permutation call of the out-of-domain points and of the chain's
  challenges a tracked query (`FProg.q`) and each revealed scalar a drawn element (`FProg.r`).
  **`interpR_phaseF5`**: run for real, it is `challengePhase5 c stmt uniformReveal5`.

The revealed scalars are drawn in the order `W`'s answer, `T`'s, then `C, Y, V`, then `X` (each drawn last before
the Fiat–Shamir input it must make unpredictable: `X` is in the first block of `c₀`'s input). After a squeeze the
chain is `⟨state, []⟩` (`Chain.squeezeWith`'s), written so, so that each squeeze has a fixed number of blocks.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.Domain PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

open FProg

/-! ### The challenges, the revealed scalars, the phase's output -/

/-- **The challenges of a v5z proof**: `W`'s out-of-domain point (`m + 2` coordinates), `α`, `T`'s (`m + 4`), `s`,
`c₀`, `c₂₃`, `r`. -/
structure Challenges5 where
  zW : List E
  α : E
  zT : List E
  s : E
  c0 : E
  c23 : E
  r : E

/-- **A revealed scalar, as a query**: `W`'s out-of-domain answer at `z`; `T`'s (its table at `α`) at `z`; the
value `j` of `X, C, Y, V` at `s`. -/
inductive Reveal5 where
  | oodW (z : List E)
  | oodT (α : E) (z : List E)
  | value (j : Fin 4) (s : E)

/-- What the challenge phase leaves for the openings: the index's commitment and tree, the reduction's proof, the
commitments and the claims (`none` if a denominator vanishes). -/
structure PhaseOut5 where
  indexTree : LeanVM.Prover.Tree
  index : Commitment
  proof : V5zCore.ReductionProof5
  reduced : Option Reduced

/-- **The revealed scalars of a phase's output**, in the order they are drawn: `W`'s and `T`'s out-of-domain answers,
then `C, Y, V`, then `X`. -/
def answersOf5 (out : PhaseOut5) : List E :=
  [out.proof.witness.ood, out.proof.table.ood, out.proof.vals 1, out.proof.vals 2, out.proof.vals 3,
    out.proof.vals 0]

/-- **`next_u, next_v`**: the public wiring columns at `s` (`valuesAt5`'s second part). -/
def nextAt5 (c : HalfCircuit) (s : E) : E × E :=
  let h := c.cellVars - 1
  let digits := (digitsOf s h).take h
  (novelEval c.sigmaCoeffs.1 0 1 digits, novelEval c.sigmaCoeffs.2 0 1 digits)

theorem valuesAt5_next (c : HalfCircuit) (uC vC : Array K) (s : E) :
    ((valuesAt5 c uC vC s).2.1, (valuesAt5 c uC vC s).2.2) = nextAt5 c s := by
  simp only [valuesAt5, nextAt5]

/-- The values `X, C, Y, V` from the drawn `X` and `C, Y, V`. -/
def vals5 (vX vC vY vV : E) : Fin 4 → E := ![vX, vC, vY, vV]

/-- The chain after `X, C, Y, V, next_u, next_v`. -/
def absorbValues (ch : Chain) (vals : Fin 4 → E) (nx : E × E) : Chain :=
  (((List.ofFn vals).foldl Chain.absorb ch).absorb nx.1).absorb nx.2

/-- **The phase's output** from the challenges, the commitments, the revealed values and the index. -/
def phaseOut5 (c : HalfCircuit) (stmt : Statement) (indexTree : LeanVM.Prover.Tree) (index : Commitment)
    (wCom tCom : Commitment) (ch : Challenges5) (vals : Fin 4 → E) : PhaseOut5 :=
  ⟨indexTree, index, ⟨CommitmentScalars.of wCom, CommitmentScalars.of tCom, vals, (nextAt5 c ch.s).1,
      (nextAt5 c ch.s).2⟩,
    (claimsAt5 c.logRows stmt ch.α ch.s ch.c0 ch.c23 ch.r vals (nextAt5 c ch.s).1 (nextAt5 c ch.s).2).map
      fun cl ↦ ⟨⟨wCom, tCom⟩, cl⟩⟩

/-- **The challenge phase** of a prover whose revealed scalars come from `rv`, over the model's permutation: the
index's commitment (public); each secret table's root uniform, its out-of-domain point from the root, its answer
from `rv`; the chain (`α` after `W`, `s` after `T`), `X, C, Y, V` from `rv`, `next_u, next_v` public, `c₀, c₂₃, r`;
the challenges, and the proof, commitments and claims. -/
noncomputable def challengePhase5 {A : Type} (c : HalfCircuit) (stmt : Statement)
    (rv : Reveal5 → StateT (Edges × A) ProbComp E) : StateT (Edges × A) ProbComp (Challenges5 × PhaseOut5) := do
  let mv := c.cellVars
  let ix ← commitmentWith edgePerm mv c.wiringTable5
  let rW ← simulateQ edgeOracle sampleDigest
  let zW ← oodPointWith edgePerm (mv + 2) rW
  let d ← keccak256With edgePerm (label5 ix.2 stmt)
  let oW ← rv (.oodW zW)
  let wCom : Commitment := ⟨rW, oW⟩
  let pα ← ((⟨d, []⟩ : Chain).absorbCommitment (CommitmentScalars.of wCom)).squeezeWith edgePerm
  let rT ← simulateQ edgeOracle sampleDigest
  let zT ← oodPointWith edgePerm (mv + 4) rT
  let oT ← rv (.oodT pα.1 zT)
  let tCom : Commitment := ⟨rT, oT⟩
  let ps ← ((⟨pα.2.state, []⟩ : Chain).absorbCommitment (CommitmentScalars.of tCom)).squeezeWith edgePerm
  let vC ← rv (.value 1 ps.1)
  let vY ← rv (.value 2 ps.1)
  let vV ← rv (.value 3 ps.1)
  let vX ← rv (.value 0 ps.1)
  let p0 ← (absorbValues ⟨ps.2.state, []⟩ (vals5 vX vC vY vV) (nextAt5 c ps.1)).squeezeWith edgePerm
  let p23 ← (⟨p0.2.state, []⟩ : Chain).squeezeWith edgePerm
  let pr ← (⟨p23.2.state, []⟩ : Chain).squeezeWith edgePerm
  return (⟨zW, pα.1, zT, ps.1, p0.1, p23.1, pr.1⟩,
    phaseOut5 c stmt ix.1 ix.2 wCom tCom ⟨zW, pα.1, zT, ps.1, p0.1, p23.1, pr.1⟩ (vals5 vX vC vY vV))

/-- The simulator's revealed scalars: each uniform, from the model's coins. -/
noncomputable def uniformReveal5 {A : Type} (_ : Reveal5) : StateT (Edges × A) ProbComp E :=
  simulateQ edgeOracle coinE

/-- **The claims are a function of the transcript prefix**: the roots and answers (the commitments), the
challenges and the revealed values (`next_u, next_v` are the public wiring's at `s`). -/
theorem claims_of_prefix (c : HalfCircuit) (stmt : Statement) (indexTree : LeanVM.Prover.Tree) (index : Commitment)
    (wCom tCom : Commitment) (ch : Challenges5) (vals : Fin 4 → E) :
    (phaseOut5 c stmt indexTree index wCom tCom ch vals).reduced =
      (claimsAt5 c.logRows stmt ch.α ch.s ch.c0 ch.c23 ch.r vals (nextAt5 c ch.s).1 (nextAt5 c ch.s).2).map
        fun cl ↦ ⟨⟨wCom, tCom⟩, cl⟩ := rfl

/-! ### The phase with tracked queries -/

variable {A : Type}

/-- **The challenge phase with tracked queries.** -/
noncomputable def phaseF5 (c : HalfCircuit) (stmt : Statement) : FProg A (Challenges5 × PhaseOut5) :=
  let mv := c.cellVars
  .step (commitmentWith edgePerm mv c.wiringTable5) fun ix ↦
  .step (simulateQ edgeOracle sampleDigest) fun rW ↦
  (oodF (mv + 2) rW).bind fun zW ↦
  .step (keccak256With edgePerm (label5 ix.2 stmt)) fun d ↦
  .r fun oW ↦
  let wCom : Commitment := ⟨rW, oW⟩
  (squeezeF ((⟨d, []⟩ : Chain).absorbCommitment (CommitmentScalars.of wCom))).bind fun pα ↦
  .step (simulateQ edgeOracle sampleDigest) fun rT ↦
  (oodF (mv + 4) rT).bind fun zT ↦
  .r fun oT ↦
  let tCom : Commitment := ⟨rT, oT⟩
  (squeezeF ((⟨pα.2.state, []⟩ : Chain).absorbCommitment (CommitmentScalars.of tCom))).bind fun ps ↦
  .r fun vC ↦
  .r fun vY ↦
  .r fun vV ↦
  .r fun vX ↦
  (squeezeF (absorbValues ⟨ps.2.state, []⟩ (vals5 vX vC vY vV) (nextAt5 c ps.1))).bind fun p0 ↦
  (squeezeF ⟨p0.2.state, []⟩).bind fun p23 ↦
  (squeezeF ⟨p23.2.state, []⟩).bind fun pr ↦
  .ret (⟨zW, pα.1, zT, ps.1, p0.1, p23.1, pr.1⟩,
    phaseOut5 c stmt ix.1 ix.2 wCom tCom ⟨zW, pα.1, zT, ps.1, p0.1, p23.1, pr.1⟩ (vals5 vX vC vY vV))

/-- The simulator's revealed scalar is a drawn uniform element of `E`. -/
theorem uniformReveal5_eq_rDraw (q : Reveal5) : uniformReveal5 (A := A) q = rDraw := by
  funext s
  exact indep_coinE _ edge_coin s

/-- **The program run for real is the challenge phase.** -/
theorem interpR_phaseF5 (c : HalfCircuit) (stmt : Statement) :
    interpR (phaseF5 (A := A) c stmt) = challengePhase5 c stmt uniformReveal5 := by
  simp only [phaseF5, interpWith, interpWith_bind, interpR_oodF, interpR_squeezeF, challengePhase5,
    uniformReveal5_eq_rDraw]

end Zk5FS
