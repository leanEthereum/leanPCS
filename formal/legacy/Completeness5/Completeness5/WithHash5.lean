-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsWithHash.lean` (today's protocol) to v5z; leanerVM `mumbai` 6175f1a0, MIT OR
-- Apache-2.0 (https://github.com/Verified-zkEVM/leanerVM: the runners with a hash and their simulation lemmas,
-- through `PcsWithHash`'s `…_eqH` and `simulateQ_…`).
import Completeness5.Defs

/-!
# v5z's code with Keccak-256 an explicit call

v5z's setup, honest prover and verifier (`formal/Statement5`) are written over a permutation `F`, Keccak-256 the
sponge over it (`keccak256With F`). `Completeness5/Defs.lean` rewrites each with Keccak-256 a separate function `H`
(`…5H H F`). Here:

* **`…_eqH`**: at `H = keccak256With F` each is v5z's (`reduceWith5_eqH`, `verifyWith5_eqH`, `proveWithPcs5_eqH`,
  `proveWith5_eqH`, `setupWith5_eqH`);
* **`simulateQ_…`**: over the two calls (`callKeccak256`, `callKeccakF1600`) each commutes with any simulation
  (`implH`, `implF`): `simulateQ_reduceWith5H`, `simulateQ_verifyWith5H`, `simulateQ_proveWith5H`,
  `simulateQ_setupWith5H`.

So v5z's code over `π` is the two-call code answered over `π`.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile (Bytes)
open LeanVM.Prover (Tree)
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript
open LeanVM.Protocol.Compile.Rom (implH implF)
open E2ECompleteness.Pcs (startWithH squeezeWithH commitmentWithH proveClaimWithH realPcsH checkAllWithH
  startWith_eqH squeezeWith_eqH commitmentWith_eqH proveClaimWith_eqH checkAllWith_eqH simulateQ_startWithH
  simulateQ_squeezeWithH simulateQ_commitmentWithH simulateQ_proveClaimWithH simulateQ_checkAllWithH)

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

namespace PcsQuotient5

/-! ## At `H = keccak256With F` -/

section Eq

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

theorem reduceWith5_eqH (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    reduceWith5 F lr index stmt p = reduceWith5H (keccak256With F) lr index stmt p := rfl

theorem verifyWith5_eqH (lr : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    verifyWith5 F lr index stmt proof = verifyWith5H (keccak256With F) F lr index stmt proof := by
  simp only [verifyWith5, verifyWith5H, reduceWith5_eqH, checkAllWith_eqH]
  rfl

theorem proveWithPcs5_eqH {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement)
    (cells₀ : Array K) (coins : RunCoins) :
    proveWithPcs5 F pcs fuel c stmt cells₀ coins =
      proveWithPcs5H (keccak256With F) F pcs fuel c stmt cells₀ coins := by
  simp only [proveWithPcs5, proveWithPcs5H, commitmentWith_eqH, proveClaimWith_eqH, startWith_eqH, squeezeWith_eqH,
    reduceWith5_eqH]
  rfl

theorem realPcs_eqH (fuel : ℕ) : realPcs F fuel = realPcsH (keccak256With F) F fuel := by
  simp only [realPcs, realPcsH, commitmentWith_eqH, proveClaimWith_eqH]

theorem proveWith5_eqH (fuel : ℕ) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    proveWith5 F fuel c stmt cells₀ coins = proveWith5H (keccak256With F) F fuel c stmt cells₀ coins := by
  rw [proveWith5, proveWith5H, proveWithPcs5_eqH, realPcs_eqH]

theorem setupWith5_eqH : setupC5 F = setupWith5H (keccak256With F) := by
  simp only [setupC5, setupWith5H, commitmentWith_eqH]

end Eq

/-! ## Simulation -/

section Commute

variable {r : Type → Type} [Monad r] [LawfulMonad r] (impl : QueryImpl KeccakCalls r)

theorem simulateQ_reduceWith5H (lr : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    simulateQ impl (reduceWith5H callKeccak256 lr index stmt p) = reduceWith5H (implH impl) lr index stmt p := by
  unfold reduceWith5H
  by_cases hs : Supported lr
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

theorem simulateQ_verifyWith5H (lr : ℕ) (index : Commitment) (stmt : Statement) (proof : Proof5) :
    simulateQ impl (verifyWith5H callKeccak256 callKeccakF1600 lr index stmt proof) =
      verifyWith5H (implH impl) (implF impl) lr index stmt proof := by
  unfold verifyWith5H
  simp only [simulateQ_bind, simulateQ_reduceWith5H]
  congr 1; funext z
  split
  · simp
  · exact simulateQ_checkAllWithH impl _

theorem simulateQ_setupWith5H : simulateQ impl (setupWith5H callKeccak256) = setupWith5H (implH impl) :=
  simulateQ_commitmentWithH impl _ _

theorem simulateQ_proveWith5H (fuel : ℕ) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K)
    (coins : RunCoins) :
    simulateQ impl (proveWith5H callKeccak256 callKeccakF1600 fuel c stmt cells₀ coins) =
      proveWith5H (implH impl) (implF impl) fuel c stmt cells₀ coins := by
  unfold proveWith5H proveWithPcs5H
  simp only [simulateQ_bind, simulateQ_commitmentWithH, simulateQ_startWithH, simulateQ_squeezeWithH,
    simulateQ_pure, realPcsH]
  congr 1; funext x₀; congr 1; funext x₁; congr 1; funext ch; congr 1; funext a
  split
  swap
  · simp
  simp only [simulateQ_bind, simulateQ_commitmentWithH, simulateQ_squeezeWithH, simulateQ_reduceWith5H]
  congr 1; funext x₂; congr 1; funext x₃; congr 1; funext o
  rcases o with _ | rd
  · simp
  simp only [simulateQ_bind, simulateQ_proveClaimWithH]
  congr 1; funext o₁
  rcases o₁ with _ | o₁
  · simp
  simp only [simulateQ_bind, simulateQ_proveClaimWithH]
  congr 1; funext o₂
  rcases o₂ with _ | o₂
  · simp
  simp only [simulateQ_bind, simulateQ_proveClaimWithH]
  congr 1; funext o₃
  rcases o₃ with _ | o₃ <;> simp

end Commute

end PcsQuotient5

/-- info: 'PcsQuotient5.proveWith5_eqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.proveWith5_eqH

/-- info: 'PcsQuotient5.verifyWith5_eqH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.verifyWith5_eqH

/-- info: 'PcsQuotient5.simulateQ_proveWith5H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.simulateQ_proveWith5H

/-- info: 'PcsQuotient5.simulateQ_verifyWith5H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.simulateQ_verifyWith5H
