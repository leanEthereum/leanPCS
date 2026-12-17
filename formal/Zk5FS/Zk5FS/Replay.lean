-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-O), after `formal/EndToEnd/ZK/PcsHybrid.lean`'s `reduceWith_replay`.
import Zk5FS.Openings
import ZK.PcsHybrid

/-!
# v5z's reduction replayed

The prover (`proveWithPcs5`) draws `α` and `s` on its own chain, then runs the verifier's reduction
(`reduceWith5`), which recomputes the chain from the label. In the lazily sampled permutation the recomputed seed and
challenges are the recorded ones (`Replay`), so the reduction only draws `c₀, c₂₃, r` and gives the claims at the
prover's `α, s` (**`reduceWith5_replay`**): the claims are a function of the transcript prefix.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Transcript PcsQuotient.EndToEnd PcsQuotient5
open scoped ENNReal

namespace Zk5FS

/-- **The reduction replayed**: from a state where its chain's seed and the challenges `α`, `s` are recorded, the
reduction's verifier draws `c₀, c₂₃, r` and gives the claims at `α, s`. -/
theorem reduceWith5_replay {A γ' : Type} {s : Edges × A} {lr : ℕ} (hS : Supported lr) {index : Commitment}
    {stmt : Statement} {wCom tCom : Commitment} {vals : Fin 4 → E} {nU nV : E} {ch0 ch1 ch2 : Chain} {α σ : E}
    (h0 : (Chain.startWith edgePerm (label5 index stmt)).run s = pure (ch0, s))
    (h1 : (Chain.squeezeWith edgePerm (ch0.absorbCommitment (CommitmentScalars.of wCom))).run s =
      pure ((α, ch1), s))
    (h2 : (Chain.squeezeWith edgePerm (ch1.absorbCommitment (CommitmentScalars.of tCom))).run s =
      pure ((σ, ch2), s))
    (f : Option Reduced → StateT (Edges × A) ProbComp γ') :
    (reduceWith5 edgePerm lr index stmt ⟨CommitmentScalars.of wCom, CommitmentScalars.of tCom, vals, nU, nV⟩ >>=
        f).run s =
      (do
        let p0 ← (((List.ofFn vals).foldl Chain.absorb ch2).absorb nU).absorb nV |>.squeezeWith edgePerm
        let p23 ← p0.2.squeezeWith edgePerm
        let pr ← p23.2.squeezeWith edgePerm
        f ((claimsAt5 lr stmt α σ p0.1 p23.1 pr.1 vals nU nV).map fun cl ↦ ⟨⟨wCom, tCom⟩, cl⟩)).run s := by
  simp only [reduceWith5, hS, not_true_eq_false, ite_false, bind_assoc]
  rw [StateT.run_bind, h0, pure_bind]
  simp only [readCommitment_of, bind_assoc]
  rw [StateT.run_bind, h1, pure_bind]
  rw [StateT.run_bind, h2, pure_bind]
  simp only [pure_bind]

end Zk5FS
