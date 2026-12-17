-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `formal/EndToEnd/Soundness/PcsVH.lean` of this repository (`reduceWithH`, `verifyWithH`,
-- `setupWithH`, their `_eqH` and `simulateQ_` lemmas) to v5z (`formal/Statement5`: `reduceWith5`, `verifyWith5`;
-- `Security.lean`'s `setupWith5`). The protocol-independent pieces (`startWithH`, `squeezeWithH`,
-- `commitmentWithH`, `checkAllWithH`, …) are `PcsKS.VH`'s.
import Soundness5.Security
import Soundness.PcsVH

/-!
# v5z's verifier with Keccak-256 an explicit call

* `reduceWithH5`, `verifyWithH5`, `setupWithH5`: `reduceWith5`, `verifyWith5`, `setupWith5` with Keccak-256 a
  separate function `H` (the openings are `PcsKS.VH.checkAllWithH`);
* **`…_eqH5`**: at `H = keccak256With F` they are the Statement's;
* **`simulateQ_…5`**: over the two calls they commute with any simulation;
* `claimsAt5_lengths`: the claims' points have `m + 2`, `m`, `m + 4` coordinates (`m = logRows + 2`).
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript PcsQuotient5 PcsKS.VH
open LeanVM.Protocol.Compile.Rom (implH implF simulateQ_queryH simulateQ_queryF)

set_option autoImplicit false

namespace PcsKS5.VH

section With

variable {m : Type → Type} [Monad m] (H : Bytes → m Digest) (F : KeccakState → m KeccakState)

/-- `reduceWith5` with Keccak-256 `H`. -/
def reduceWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    m (Option Reduced) := do
  if ¬ Supported logRows then return none
  let c ← startWithH H (label5 index stmt)
  let some (witness, c) := readCommitment c p.witness | return none
  let (α, c) ← squeezeWithH H c
  let some (table, c) := readCommitment c p.table | return none
  let (s, c) ← squeezeWithH H c
  let c := (((List.ofFn p.vals).foldl Chain.absorb c).absorb p.nextU).absorb p.nextV
  let (c0, c) ← squeezeWithH H c
  let (c23, c) ← squeezeWithH H c
  let (r, _) ← squeezeWithH H c
  return (claimsAt5 logRows stmt α s c0 c23 r p.vals p.nextU p.nextV).map fun claims ↦ ⟨⟨witness, table⟩, claims⟩

/-- `verifyWith5` with Keccak-256 `H`. -/
def verifyWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) : m Bool := do
  match ← reduceWithH5 H logRows index stmt proof.reduction with
  | none => return false
  | some r => checkAllWithH H F (r.checks index proof.openings)

/-- `setupWith5` with Keccak-256 `H`. -/
def setupWithH5 : m (Tree × Commitment) :=
  commitmentWithH H 24 PcsBridge5.halfCircuit22.wiringTable5

end With

/-! ## At `H = keccak256With F` -/

section Eq

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

theorem reduceWith5_eqH (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    reduceWith5 F logRows index stmt p = reduceWithH5 (keccak256With F) logRows index stmt p := rfl

theorem verifyWith5_eqH (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    verifyWith5 F logRows index stmt proof = verifyWithH5 (keccak256With F) F logRows index stmt proof := by
  simp only [PcsQuotient5.verifyWith5, verifyWithH5, reduceWith5_eqH, checkAllWith_eqH]
  rfl

theorem setupWith5_eqH : setupWith5 F = setupWithH5 (keccak256With F) := by
  simp only [setupWith5, setupWithH5, commitmentWith_eqH]

end Eq

/-! ## Simulation -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_reduceWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement)
    (p : V5zCore.ReductionProof5) :
    simulateQ impl (reduceWithH5 callKeccak256 logRows index stmt p) =
      reduceWithH5 (implH impl) logRows index stmt p := by
  unfold reduceWithH5
  by_cases hs : Supported logRows
  · simp only [hs, not_true_eq_false, ite_false, simulateQ_bind, simulateQ_startWithH]
    congr 1; funext c
    rcases hw : readCommitment c p.witness with _ | ⟨w, c₁⟩
    · simp
    simp only [simulateQ_bind, simulateQ_squeezeWithH]
    congr 1; funext x₁
    rcases hh : readCommitment x₁.2 p.table with _ | ⟨h, c₂⟩
    · simp
    simp only [simulateQ_bind, simulateQ_squeezeWithH, simulateQ_pure]
  · simp [hs]

theorem simulateQ_verifyWithH5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    simulateQ impl (verifyWithH5 callKeccak256 callKeccakF1600 logRows index stmt proof) =
      verifyWithH5 (implH impl) (implF impl) logRows index stmt proof := by
  unfold verifyWithH5
  simp only [simulateQ_bind, simulateQ_reduceWithH5]
  congr 1; funext z
  split
  · simp
  · exact simulateQ_checkAllWithH impl _

theorem simulateQ_setupWithH5 :
    simulateQ impl (setupWithH5 callKeccak256) = setupWithH5 (implH impl) :=
  simulateQ_commitmentWithH impl _ _

end Commute

/-! ## The claims' points -/

theorem length_embedPoint (p : List E) : (MaskHA.embedPoint p).length = p.length + 2 := by
  simp only [MaskHA.embedPoint, List.length_append, List.length_take, List.length_drop, List.length_cons,
    List.length_nil]
  omega

/-- **The claims' points**: `W`'s `m + 2` coordinates (`m = logRows + 2`), the index's `m`, `T`'s `m + 4`. -/
theorem claimsAt5_lengths {logRows : ℕ} {stmt : Statement} {α s c0 c23 r : E} {vals : Fin 4 → E}
    {nU nV : E} {cl : Claims} (hm : 6 ≤ logRows) (h : claimsAt5 logRows stmt α s c0 c23 r vals nU nV = some cl) :
    cl.witness.point.length = cellVars logRows + 2 ∧ cl.wiring.point.length = cellVars logRows ∧
      cl.copy.point.length = cellVars logRows + 4 := by
  unfold claimsAt5 at h
  dsimp only at h
  split at h
  · cases h
  · obtain rfl := Option.some.inj h
    simp only [length_embedPoint, MaskKer.point, MaskKer.kernelBits, List.length_append, List.length_cons,
      List.length_nil, List.length_take, List.length_drop, List.length_map, List.length_range, cellVars, coords5]
    refine ⟨?_, ?_, ?_⟩ <;> omega

end PcsKS5.VH
