module

public import Spec.Verifier.Lib
public import Security.Model
public import LeanPcs.Protocol.WithHash
public import LeanVM.Protocol.Errors
public import VCVio.OracleComp.QueryTracking.RandomOracle.Basic
public import VCVio.EvalDist.ProbabilityNotation
public import LeanPcs.Protocol.Rpm.Lanes
public import Clean.Circuit.Explicit
import VCVio.EvalDist.Monad.Basic
public import LeanVM.Protocol.Rpm.Game

/-!
# The random-permutation experiment as a transfer game

An adversary with coins against the random oracles does no better than a deterministic one
(`exists_det_ro`).
-/

namespace LeanPcs.Protocol.Rpm
open LeanVM.Protocol

@[expose] public section

/-!
## Adversaries with coins

Against the random oracles, an adversary with coins does no better than some deterministic
adversary of as many oracle queries, coins not counted (`exists_det_ro`). This is an instance of
upstream's `LeanVM.RpmVcv.exists_det_of`, whose oracle state is the query cache (`stepCache`). The
random-oracle adversary that the random-permutation transfer produces (`Common.advS2`, the
adversary with the indifferentiability simulator) also flips coins, and the random-oracle bound
is for adversaries that query the two oracles only.
-/

section

open OracleComp OracleSpec
open scoped ENNReal
open LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Compile
  LeanVM.Protocol.Compile
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Protocol (Digest256)

/-- Oracle calls of any oracles beside coins, coins free. -/
def oracleCalls {ι : Type} : ℕ ⊕ ι → ℕ
  | .inl _ => 0
  | .inr _ => 1

section RandomOracle

variable {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
  [∀ t : spec.Domain, SampleableType (spec.Range t)]

theorem romImpl_inl_run (n : ℕ) (c : spec.QueryCache) :
    (spec.romImpl (.inl n)).run c = (fun x => (x, c)) <$> (unifSpec.query n : ProbComp _) := by
  simp [unifFwdImpl]

/-- The cache after a random-oracle step answering `u` at `t` from `c`. -/
def stepCache (c : spec.QueryCache) (t : spec.Domain) (u : spec.Range t) : spec.QueryCache :=
  match c t with
  | some _ => c
  | none => c.cacheQuery t u

theorem snd_eq_stepCache {c : spec.QueryCache} {t : spec.Domain}
    {z : spec.Range t × spec.QueryCache} (hz : z ∈ support ((spec.randomOracle t).run c)) :
    z.2 = stepCache c t z.1 := by
  rw [randomOracle.run_eq] at hz
  unfold stepCache
  cases h : c t with
  | some u =>
    simp only [h, support_pure, Set.mem_singleton_iff] at hz
    subst hz; rfl
  | none =>
    simp only [h, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl

end RandomOracle

/-- **Derandomization against random oracles**: an adversary with coins does no better than
some deterministic adversary of the same query budget, for any continuation and any event. -/
theorem exists_det_ro {ι : Type} [DecidableEq ι] {spec : OracleSpec.{0, 0} ι}
    [∀ t : spec.Domain, SampleableType (spec.Range t)] {α γ : Type}
    (g : α × spec.QueryCache → ProbComp γ) (E : γ → Prop)
    (X : OracleComp (unifSpec + spec) α) :
    ∀ (Q : ℕ), Common.QueryCostAtMost X oracleCalls Q → ∀ c : spec.QueryCache,
      ∃ A : OracleComp spec α, IsTotalQueryBound A Q ∧
        Pr{let y ← (simulateQ spec.romImpl X).run c >>= g}[E y] ≤
          Pr{let y ← (simulateQ spec.randomOracle A).run c >>= g}[E y] :=
  LeanVM.RpmVcv.exists_det_of spec.romImpl stepCache
    (fun n c z hz ↦ by
      rw [romImpl_inl_run, support_map] at hz
      obtain ⟨u, -, rfl⟩ := hz
      rfl)
    (fun _ _ _ hz ↦ snd_eq_stepCache hz) oracleCalls (fun _ ↦ rfl) (fun _ ↦ rfl) g E X

end

end

end LeanPcs.Protocol.Rpm
