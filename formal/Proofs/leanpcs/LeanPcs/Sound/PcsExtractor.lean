module

public import LeanPcs.Sound.RootHit
public import LeanPcs.Sound.Rpm.Commit

/-!
# leanPCS's extractor

`pcsExtractor`, the straight-line extractor of `Security.LeanPcs.Extraction`
(`LeanPCS/Security/LeanPcs.lean`): the extractor on hash answers (`extractOn`,
`LeanPcs.Sound.Extractor`) at the word under the root (`wordUnder`), on the hash evaluations of
the commit log (`commitEvals`).

Its correctness given the static condition is `extract_of_static` (`LeanPcs.Sound.Extractor`), on
a commit log whose hash evaluations are the hash answers of the oracles' log at the commitment.

* `commitExperiment_eq`, `prEvent_rootHit_commitExperiment_le`: the experiment split at the
  commitment (`commitExperiment`) is `commitRun` at the opening phase followed by the verifier,
  and the probability of the extractor's event in it (`LeanPcs.Sound.RootHit`).
-/

open LeanPCS

@[expose] public section

namespace LeanPcs

open Spec.LeanPcs Security.LeanPcs LeanPcs.Protocol
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-- **leanPCS's extractor**: `extractOn` at the word under the root, on the hash evaluations of
the commit log (`commitEvals`). -/
noncomputable def pcsExtractor : CommitmentExtractor := fun shape commitment log ↦
  extractOn wordUnder shape commitment (Rpm.lookupEval (commitEvals log))

/-! ## The events in the experiment split at the commitment -/

/-- **The experiment split at the commitment is `commitRun`** at the opening phase followed by the
verifier. -/
theorem commitExperiment_eq {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) :
    commitExperiment A₁ A₂ V = commitRun A₁ fun c ↦ A₂ c >>= fun a ↦ (a, ·) <$> V a :=
  rfl

/-- **(iii) in the experiment split at the commitment**: the root is hit after the commitment with
probability at most `(Q + QV)/2^320`, for an opening phase of at most `Q` queries and a verifier
of at most `QV`. -/
theorem prEvent_rootHit_commitExperiment_le {γ α : Type} (A₁ : OracleComp PcsCalls γ)
    (A₂ : γ → OracleComp PcsCalls α) (V : α → OracleComp PcsCalls Bool) (root : γ → Digest320)
    (Q QV : ℕ) (hA₂ : ∀ c, IsTotalQueryBound (A₂ c) Q) (hV : ∀ a, IsTotalQueryBound (V a) QV) :
    Pr{let z ← commitExperiment A₁ A₂ V}[RootHit (root z.1.1) z.2.1 z.2.2] ≤
      ((Q + QV : ℕ) : ℝ≥0∞) / 2 ^ 320 := by
  rw [commitExperiment_eq]
  exact prEvent_rootHit_le A₁ _ root (Q + QV) fun c ↦
    isTotalQueryBound_bind (hA₂ c) fun a ↦ (isQueryBound_map_iff (V a) _ QV _ _).mpr (hV a)

end LeanPcs

end
