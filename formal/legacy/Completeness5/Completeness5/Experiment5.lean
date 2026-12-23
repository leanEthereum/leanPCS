-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Adapted from `E2ECompleteness/PcsExperiment.lean` (today's protocol) to v5z; leanerVM `mumbai` 6175f1a0, MIT OR
-- Apache-2.0 (https://github.com/Verified-zkEVM/leanerVM: the two calls answered over `π`,
-- `keccakCallsOverQueryPermutation`, and the lazy permutation after them,
-- `simulateQ_lazy_keccakCallsOverQueryPermutation`).
import Completeness5.WithHash5

/-!
# v5z's completeness experiment, coins first, with two calls

`completenessExperiment5` runs, against the lazily sampled permutation, the setup, the coins (`sampleCoins5`:
`coinWords5` uniform words), the honest prover and the verifier. Here:

* **the coins are drawn first** (`completenessExperiment5_eq`): the coins touch no edge of the permutation, and two
  draws of countable outcomes commute in distribution (the raw coin words in place of the function-typed coins);
* **with two calls** (`experimentBody5_eq`): for fixed coins the setup, the prover and the verifier over `π` are the
  two-call experiment `expH5` answered over `π`;
* together (`completenessExperiment5_eq_expH`): the experiment is, in distribution, the raw coins `rawDist5`, then
  `expH5` at their coins over the random permutation.
-/

open OracleComp OracleSpec
open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient
open Common (RandomPermutationOracles lazyRandomPermutationOracles runWithRandomPermutation
  queryPermutation PermutationEdges)
open E2ECompleteness.Pcs (CoinsOnly coinsOnly_mapM coinsOnly_coinWord run_lazy_of_coinsOnly
  countable_commitment_edges implH_keccakCallsOverQueryPermutation implF_keccakCallsOverQueryPermutation)
open scoped ENNReal

set_option autoImplicit false

attribute [local irreducible] PcsQuotient.membershipBuilder PcsQuotient5.membership5 PcsQuotient5.circuitV5c

-- The coins' number is a closed term of about `2^26`: never evaluate `List.range coinWords5`.
attribute [local irreducible] PcsQuotient5.coinWords5

namespace PcsQuotient5

/-! ## Coins first -/

theorem coinsOnly_rawCoins5 : CoinsOnly rawCoins5 := by
  unfold rawCoins5
  exact coinsOnly_mapM _ (fun _ ↦ coinsOnly_coinWord) _

/-- The raw coins' distribution. -/
noncomputable def rawDist5 : ProbComp (List UInt64) :=
  (simulateQ lazyRandomPermutationOracles rawCoins5).run' []

/-- The setup's commitment over `π`. -/
def setupIndex5 : OracleComp RandomPermutationOracles Commitment :=
  Prod.snd <$> setupC5 queryPermutation

/-- The experiment's body after the setup, for given coins. -/
noncomputable def body5 (stmt : Statement) (w : Secret) (idx : Commitment) (coins : V5zCore.Coins5) :
    OracleComp RandomPermutationOracles Bool := do
  match ← prover5 queryPermutation stmt w coins with
  | none => return false
  | some proof => verifierC5 queryPermutation idx stmt proof

/-- **The coins first**: the completeness experiment is, in distribution, the raw coins, then the setup, the prover
and the verifier against the lazy permutation. -/
theorem completenessExperiment5_eq (stmt : Statement) (w : Secret) :
    completenessExperiment5 stmt w =ᵈ rawDist5 >>= fun c ↦
      runWithRandomPermutation (setupIndex5 >>= fun idx ↦ body5 stmt w idx (coins5Of c)) := by
  have hc : Countable (Commitment × PermutationEdges KeccakState) := countable_commitment_edges
  have e0 : completenessExperiment5 stmt w = runWithRandomPermutation (setupIndex5 >>= fun idx ↦
      sampleCoins5 >>= fun coins ↦ body5 stmt w idx coins) := by
    simp only [completenessExperiment5, setupIndex5, body5, map_eq_bind_pure_comp, bind_assoc,
      Function.comp_apply, pure_bind]
    rfl
  have e1 : completenessExperiment5 stmt w =
      (simulateQ lazyRandomPermutationOracles setupIndex5).run [] >>= fun p ↦
        rawDist5 >>= fun c ↦
          (simulateQ lazyRandomPermutationOracles (body5 stmt w p.1 (coins5Of c))).run' p.2 := by
    rw [e0]
    simp only [runWithRandomPermutation, sampleCoins5, simulateQ_bind, StateT.run'_eq,
      StateT.run_bind, map_bind, bind_map_left]
    refine bind_congr fun p ↦ ?_
    rw [run_lazy_of_coinsOnly _ coinsOnly_rawCoins5 p.2, bind_map_left]
    simp only [rawDist5, StateT.run'_eq, bind_map_left]
  have e2 : (rawDist5 >>= fun c ↦ runWithRandomPermutation (setupIndex5 >>= fun idx ↦
      body5 stmt w idx (coins5Of c))) = rawDist5 >>= fun c ↦
        (simulateQ lazyRandomPermutationOracles setupIndex5).run [] >>= fun p ↦
          (simulateQ lazyRandomPermutationOracles (body5 stmt w p.1 (coins5Of c))).run' p.2 := by
    simp only [runWithRandomPermutation, simulateQ_bind, StateT.run'_eq, StateT.run_bind, map_bind]
  rw [e1, e2]
  let : MeasurableSpace (Commitment × PermutationEdges KeccakState) := ⊤
  let : MeasurableSpace (List UInt64) := ⊤
  let : MeasurableSpace Bool := ⊤
  exact EvalDistEq.of_evalDist_eq (evalDist_bind_bind_swap_of_countable _ _ _)

/-! ## With two calls -/

/-- **For given coins, the body over `π` is the two-call experiment answered over `π`.** -/
theorem experimentBody5_eq (stmt : Statement) (w : Secret) (coins : V5zCore.Coins5) :
    (setupIndex5 >>= fun idx ↦ body5 stmt w idx coins) =
      simulateQ keccakCallsOverQueryPermutation (expH5 stmt w coins) := by
  simp only [expH5, setupIndex5, simulateQ_bind, simulateQ_map, simulateQ_setupWith5H,
    simulateQ_proveWith5H, implH_keccakCallsOverQueryPermutation,
    implF_keccakCallsOverQueryPermutation, body5, prover5, verifierC5,
    setupWith5_eqH, proveWith5_eqH, verifyWith5_eqH]
  refine bind_congr fun idx ↦ bind_congr fun o ↦ ?_
  cases o with
  | none => simp
  | some proof => simp [simulateQ_verifyWith5H, implH_keccakCallsOverQueryPermutation,
      implF_keccakCallsOverQueryPermutation]

/-- **The completeness experiment, coins first, with two calls.** -/
theorem completenessExperiment5_eq_expH (stmt : Statement) (w : Secret) :
    completenessExperiment5 stmt w =ᵈ rawDist5 >>= fun c ↦
      (simulateQ keccakCallsOverRandomPermutation (expH5 stmt w (coins5Of c))).run' [] := by
  refine (completenessExperiment5_eq stmt w).trans ?_
  have e : (fun c ↦ runWithRandomPermutation (setupIndex5 >>= fun idx ↦
      body5 stmt w idx (coins5Of c))) = fun c ↦
        (simulateQ keccakCallsOverRandomPermutation (expH5 stmt w (coins5Of c))).run' [] := by
    funext c
    rw [runWithRandomPermutation, experimentBody5_eq,
      simulateQ_lazy_keccakCallsOverQueryPermutation]
  rw [e]

end PcsQuotient5

/-- info: 'PcsQuotient5.completenessExperiment5_eq_expH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsQuotient5.completenessExperiment5_eq_expH
