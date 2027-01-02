-- New here: π1-rec4's completeness in two statements: the deterministic core and the degenerate challenges.
module

public import Pi1.Complete.Openings

/-!
# The deterministic core and the degenerate challenges

The residual (`Residual ε`: a choice in scope rejected with no opening refused) is bounded by two statements (proved
in `Glue` and `Bad`):

* **`CoreFacts Bad`** (deterministic, the algebra): at every function `g` (the permutation as the run reads it) and
  every choice in scope whose run's challenges at `g` are not degenerate (`¬ Bad g …`), the honest staged prover at
  `g` (`proveAt`) stops at most at an opening, and on the proof it makes the verifier at `g` returns exactly the three
  claims the openings prove, each well-formed;
* **`BadBound Bad ε`** (probabilistic, the challenges' freshness): in the experiment against the lazily sampled
  permutation, a choice in scope whose challenges at the final edges' function (`LeanPcs.Complete.gOf`) are
  degenerate has probability at most `ε Q`.

From them, the residual follows by the run at the final edges' function (`PcsUse.Honest.bridge`), as the
honest part commutes with monad morphisms (the phases' naturality and the verifier's: `proveAll_natural`,
`verifyWith_natural`), and an honest opening that is made is accepted at every function
(`LeanPcs.Complete.verifyFoldsWith_prove`).
-/

@[expose] public section

namespace Pi1.Complete

open OracleComp
open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec Spec.Pi1 Security.Pi1

/-- **The staged prover at a function `g`**: its Fiat–Shamir and its commitments and openings over `g`. -/
def proveAt (g : KeccakState → KeccakState) (deployment : Deployment) (choice : CompletenessChoice) :
    Except IOut Proof :=
  Id.run (proveAll (m := Id) (fun x ↦ pure (g x)) (fun x ↦ pure (g x)) (failOut choice) deployment.shape
    deployment.programIv deployment.program choice.publicInput choice.witness).run

/-- **The deterministic core**: at every function `g` and choice in scope whose challenges at `g` are not
degenerate (`Bad`), the honest run stops at most at an opening, and the verifier at `g`, with the setup committed at
`g`, returns on its proof's stream exactly the claims its openings prove, each well-formed. -/
def CoreFacts (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop) : Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (g : KeccakState → KeccakState)
    (choice : CompletenessChoice), choice.Valid deployment → ¬ Bad g deployment choice →
    (∀ e, proveAt g deployment choice = .error e → ∃ b1 b2 b3, e.fail = some (.opening b1 b2 b3)) ∧
    ∀ proof, proveAt g deployment choice = .ok proof →
      ∃ setup : Spec.LeanPcs.Prover.Committed (setupShape deployment.shape),
        Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (setupShape deployment.shape)
          (setupWords deployment.program deployment.shape)) = some setup ∧
        Id.run (verifyWith (m := Id) (fun x ↦ pure (g x)) deployment.shape setup.commitment deployment.programIv
          choice.publicInput proof.stream) = some (proof.openings.map Prod.fst) ∧
        (proof.openings.map Prod.fst).all Spec.Frame.wellFormed = true

/-- **The degenerate challenges' bound**: against the lazily sampled permutation, a choice in scope whose
challenges at the final edges' function are degenerate has probability at most `ε Q`. -/
def BadBound (Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop) (ε : Nat → ℚ) :
    Prop :=
  ∀ deployment : Deployment, deployment.shape ∈ shapes → ∀ (adversary : CompletenessAdversary) (Q : Nat),
    Within adversary Q → Q < 2 ^ 200 →
      Pr{let r ← (simulateQ Common.lazyRandomPermutationOracles
          (Rpm.toOracleComp (expI deployment adversary))).run []}[r.1.choice.Valid deployment ∧
            Bad (LeanPcs.Complete.gOf r.2) deployment r.1.choice] ≤ ENNReal.ofReal (ε Q)

end Pi1.Complete

end
