module

public import LeanPcs.Complete.Experiment
public import LeanPcs.Zk.Alg.Layout
import Common.QueryCost

/-!
# The completeness experiment of the zero-knowledge layout, cut

In the zero-knowledge layout the honest prover gives no opening in two cases: a proof-of-work
search finds no nonce (as in `Security.LeanPcs.Completeness`), or a fold challenge of level `0`
lies in `K`, the refusal (`zkRefusalExperiment`).

`prEvent_zkExperiment_le`: the event of `Security.LeanPcs.ZkCompleteness` has at most the probability of
a refusal plus that of the cut experiment's event, the honest side (`honestV`) saying false on
the ticket of `zkTicketOf`. On every path, when an opening is made the verifier accepts it
(`verifyFoldsWith_prove`) and its claim is the value of the data at the point
(`multilinearEval_table`).
-/

@[expose] public section

open Security

namespace LeanPcs.Complete

open LeanVM.Prover (grindTries)

open Spec.LeanPcs Security.LeanPcs LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
  LeanVM.Protocol.Verifier
open LeanVM.Semantics (KeccakState)
open LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Rpm LeanVM.Protocol.KeccakHash
open LeanVM.Prover hiding Tree Tree.root Tree.openingBytes levelsM buildTreeM runFrom
open Spec.LeanPcs.Prover (Committed)
open LeanPcs.Natural
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The refusals -/

/-- **The refusal experiment of the zero-knowledge layout**: the experiment of
`Security.LeanPcs.ZkCompleteness` up to whether the opening is good (`Prover.Zk.goodOpening`). The outcome is
whether the layout is admitted, whether the chosen point hides the data, and whether the honest prover refuses:
it makes no commitment (on a layout that is not admitted), or the verifier accepts the opening it makes and a
fold challenge of level `0` lies in `K`. -/
def zkRefusalExperiment (adversary : ZkCompletenessAdversary) : Rpm.Comp (Bool × Bool × Bool) := do
  let choice ← adversary
  let masks ← Rpm.liftCoins (uniformTable (choice.n + 2))
  let valid := decide (ZkValid choice.n)
  match ← Prover.Zk.commit Rpm.queryPermutation choice.data masks with
  | none => return (valid, true, true)
  | some committed =>
    let p ← choice.choosePoint committed.commitment
    if Zk.hides p then
      match ← Prover.prove Rpm.queryPermutation committed (Zk.point p) with
      | none => return (valid, true, false)
      | some proof =>
        let claim := committed.claimAt (Zk.point p)
        let good ← Prover.Zk.goodOpening Rpm.queryPermutation
          ⟨committed.commitment, claim.point.toList, claim.value⟩ proof
        return (valid, true, good = some false)
    else return (valid, false, false)

/-! ## Facts in `Id` -/

/-- **The table takes at `Zk.point p` the value of the data at `p`**, for data of at least `2^5`
words. -/
theorem multilinearEval_table {n : ℕ} (hn : 5 ≤ n) (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) (p : Vector E n) :
    multilinearEval ((Zk.table data masks).toList.map ofK) (Zk.point p).toList =
      multilinearEval (data.toList.map ofK) p.toList := by
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 5 := ⟨n - 5, by omega⟩
  exact Zk.multilinearEval_table_point data masks p

section ZkCommit

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- The commitment in the zero-knowledge layout: the commitment to the table, on enough words. -/
theorem zkCommit_eq {n : ℕ} (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) :
    Prover.Zk.commit π data masks =
      if n + 2 < Spec.LeanPcs.Zk.minVariables then pure none else
        Prover.commit π ⟨n + 2⟩ (Spec.LeanPcs.Zk.table data masks) := by
  rw [Prover.Zk.commit]

end ZkCommit

/-- **A commitment of the zero-knowledge layout is the commitment to the table of its masks.** -/
theorem zkCommit_some (π : KeccakState → Id KeccakState) {n : ℕ}
    (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) (c : Committed ⟨n + 2⟩)
    (h : Prover.Zk.commit (M := Id) π data masks = some c) :
    Prover.commit (M := Id) π ⟨n + 2⟩ (Zk.table data masks) = some c := by
  rw [zkCommit_eq] at h
  by_cases hmin : n + 2 < Spec.LeanPcs.Zk.minVariables
  · simp only [hmin, ↓reduceIte] at h
    cases h
  · simpa only [hmin, ↓reduceIte] using h

/-! ## The layout's functions, three ways -/

/-- Evaluating the zero-knowledge commitment with a function is that commitment with it. -/
theorem evalK_zkCommit (g : KeccakState → KeccakState) {n : ℕ}
    (data : Vector K (2 ^ n)) (masks : Vector K (2 ^ (n + 2))) :
    evalK g (Prover.Zk.commit LeanVM.callKeccakF1600 data masks) =
      Prover.Zk.commit (M := Id) g data masks := by
  rw [zkCommit_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- Evaluating whether an opening is good with a function is that with the function. -/
theorem evalK_goodOpening (g : KeccakState → KeccakState) (claim : Claim) (proof : Proof) :
    evalK g (Prover.Zk.goodOpening LeanVM.callKeccakF1600 claim proof) =
      Prover.Zk.goodOpening (M := Id) g claim proof := by
  rw [goodOpening_natural (evalK g) (evalK_pure g) (evalK_bind g), evalK_F]
  rfl

/-- The zero-knowledge commitment in the random-permutation model is the simulated commitment. -/
theorem toOracleComp_zkCommit {n : ℕ} (data : Vector K (2 ^ n))
    (masks : Vector K (2 ^ (n + 2))) :
    Rpm.toOracleComp (Prover.Zk.commit Rpm.queryPermutation data masks) =
      simulateQ LeanVM.keccakCallsOverQueryPermutation
        (Prover.Zk.commit LeanVM.callKeccakF1600 data masks) := by
  rw [zkCommit_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    zkCommit_natural (fun x ↦ simulateQ LeanVM.keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-- The zero-knowledge proof in the random-permutation model is the simulated proof. -/
theorem toOracleComp_zkProve {n : ℕ} (c : Committed ⟨n + 2⟩)
    (p : Vector E n) :
    Rpm.toOracleComp (Prover.Zk.prove Rpm.queryPermutation c p) =
      simulateQ LeanVM.keccakCallsOverQueryPermutation (Prover.Zk.prove LeanVM.callKeccakF1600 c p) := by
  rw [zkProve_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    zkProve_natural (fun x ↦ simulateQ LeanVM.keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-- Whether an opening is good, in the random-permutation model, is the simulated computation. -/
theorem toOracleComp_goodOpening (claim : Claim) (proof : Proof) :
    Rpm.toOracleComp (Prover.Zk.goodOpening Rpm.queryPermutation claim proof) =
      simulateQ LeanVM.keccakCallsOverQueryPermutation
        (Prover.Zk.goodOpening LeanVM.callKeccakF1600 claim proof) := by
  rw [goodOpening_natural (fun x ↦ Rpm.toOracleComp x) (fun a ↦ Rpm.toOracleComp_pure a)
    (fun x f ↦ Rpm.toOracleComp_bind x f),
    goodOpening_natural (fun x ↦ simulateQ LeanVM.keccakCallsOverQueryPermutation x)
      (fun a ↦ simulateQ_pure _ a) (fun x f ↦ simulateQ_bind _ x f), toOracleComp_F]

/-! ## The cut -/

/-- A ticket of a shape that is not valid, which the cut experiment's event never meets. -/
def badTicket : Ticket := ⟨⟨0⟩, Vector.replicate _ 0, Vector.replicate _ 0, ⟨default, []⟩⟩

/-- **The adversary's side in the zero-knowledge layout**: the adversary's choice, the masks, the
commitment over `π`, the point the adversary chooses from it, and, if the point hides the data,
the honest opening of the table over `π` with what it hashes. -/
def zkTicketOf (adversary : ZkCompletenessAdversary) : Rpm.Comp Ticket := do
  let choice ← adversary
  let masks ← Rpm.liftCoins (uniformTable (choice.n + 2))
  match ← Prover.Zk.commit Rpm.queryPermutation choice.data masks with
  | none => pure badTicket
  | some committed =>
    let p ← choice.choosePoint committed.commitment
    if Zk.hides p then do
      let r ← proveLog Rpm.queryPermutation committed (Zk.point p) grindTries
      pure ⟨⟨choice.n + 2⟩, committed.words, Zk.point p, r.2⟩
    else pure badTicket

/-- Whether the claim on the table is the value of the data at the point. -/
def claimsData (choice : ZkCompletenessChoice)
    (c : Committed ⟨choice.n + 2⟩) (p : Vector E choice.n) : Bool :=
  decide ((c.claimAt (Zk.point p)).value = multilinearEval (choice.data.toList.map ofK) p.toList)

section Tails

variable {n : ℕ} (c : Committed ⟨n + 2⟩) (p : Vector E n)

/-- The statement's experiment after the inner opening: whether the opening is good, the
prover's refusal if it is not, and the verdict; false if no opening. -/
noncomputable def sTail (o : Option Proof) : OracleComp Common.RandomPermutationOracles Bool :=
  match o with
  | none => pure false
  | some proof =>
    simulateQ LeanVM.keccakCallsOverQueryPermutation (Prover.Zk.goodOpening LeanVM.callKeccakF1600
      ⟨c.commitment, (c.claimAt (Zk.point p)).point.toList, (c.claimAt (Zk.point p)).value⟩ proof) >>= fun good ↦
    if good = some true then
      simulateQ LeanVM.keccakCallsOverQueryPermutation (Spec.LeanPcs.verifyWith LeanVM.callKeccakF1600
        ⟨n + 2⟩ c.commitment (c.claimAt (Zk.point p)) proof)
    else pure false

/-- The refusal experiment after the inner opening: whether the verifier accepts the opening and
a fold challenge of level `0` lies in `K`; false if no opening. -/
noncomputable def rTail (o : Option Proof) : OracleComp Common.RandomPermutationOracles Bool :=
  match o with
  | none => pure false
  | some proof =>
    simulateQ LeanVM.keccakCallsOverQueryPermutation (Prover.Zk.goodOpening LeanVM.callKeccakF1600
      ⟨c.commitment, (c.claimAt (Zk.point p)).point.toList, (c.claimAt (Zk.point p)).value⟩ proof) >>= fun good ↦
    pure (good = some false)

end Tails

/-- The rest of the statement's experiment after the choice: whether the point hides, the
verdict, and whether the claim is the data's value. -/
noncomputable def zkInnerS (choice : ZkCompletenessChoice) :
    OracleComp Common.RandomPermutationOracles (Bool × Bool × Bool) :=
  Rpm.toOracleComp (Rpm.liftCoins (uniformTable (choice.n + 2))) >>= fun masks ↦
  simulateQ LeanVM.keccakCallsOverQueryPermutation
    (Prover.Zk.commit LeanVM.callKeccakF1600 choice.data masks) >>= fun o ↦
  match o with
  | none => pure (true, false, false)
  | some c =>
    Rpm.toOracleComp (choice.choosePoint c.commitment) >>= fun p ↦
    if Zk.hides p then
      simulateQ LeanVM.keccakCallsOverQueryPermutation
        (proveLog LeanVM.callKeccakF1600 c (Zk.point p) grindTries) >>= fun r ↦
      sTail c p r.1 >>= fun acc ↦ pure (true, acc, claimsData choice c p)
    else pure (false, false, claimsData choice c p)

/-- The rest of the refusal experiment after the choice: whether the point hides, and whether
the honest prover refuses. -/
noncomputable def zkInnerR (choice : ZkCompletenessChoice) :
    OracleComp Common.RandomPermutationOracles (Bool × Bool) :=
  Rpm.toOracleComp (Rpm.liftCoins (uniformTable (choice.n + 2))) >>= fun masks ↦
  simulateQ LeanVM.keccakCallsOverQueryPermutation
    (Prover.Zk.commit LeanVM.callKeccakF1600 choice.data masks) >>= fun o ↦
  match o with
  | none => pure (true, true)
  | some c =>
    Rpm.toOracleComp (choice.choosePoint c.commitment) >>= fun p ↦
    if Zk.hides p then
      simulateQ LeanVM.keccakCallsOverQueryPermutation
        (proveLog LeanVM.callKeccakF1600 c (Zk.point p) grindTries) >>= fun r ↦
      rTail c p r.1 >>= fun refused ↦ pure (true, refused)
    else pure (false, false)

/-- The rest of the cut experiment after the choice: the ticket's shape and the honest side's
verdict on it. -/
noncomputable def zkInnerC (choice : ZkCompletenessChoice) :
    OracleComp Common.RandomPermutationOracles (Shape × Bool) :=
  Rpm.toOracleComp (Rpm.liftCoins (uniformTable (choice.n + 2))) >>= fun masks ↦
  simulateQ LeanVM.keccakCallsOverQueryPermutation
    (Prover.Zk.commit LeanVM.callKeccakF1600 choice.data masks) >>= fun o ↦
  match o with
  | none => (fun v ↦ (badTicket.shape, v)) <$> honestM badTicket
  | some c =>
    Rpm.toOracleComp (choice.choosePoint c.commitment) >>= fun p ↦
    if Zk.hides p then
      simulateQ LeanVM.keccakCallsOverQueryPermutation
        (proveLog LeanVM.callKeccakF1600 c (Zk.point p) grindTries) >>= fun r ↦
      (fun v ↦ ((⟨choice.n + 2⟩ : Shape), v)) <$>
        honestM ⟨⟨choice.n + 2⟩, c.words, Zk.point p, r.2⟩
    else (fun v ↦ (badTicket.shape, v)) <$> honestM badTicket

end LeanPcs.Complete

end
