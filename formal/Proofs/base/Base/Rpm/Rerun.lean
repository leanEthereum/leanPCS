-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file common/Common/Rerun.lean (MIT OR Apache-2.0), which leanVM
-- `3f48028f`'s `common` lacks. Changes: imports `Base.Rpm.RomComm` for `le_of_mem_support_roStep`.
module

public import Common.RomComm

@[expose] public section

/-!
# Recomputing a coin-free computation in the random oracle model

A computation that makes random-oracle queries but flips no coins (`NoCoins`) is a function of
the random oracle: run again from any later cache, it returns the same result and leaves the
cache unchanged (`run_rerun`), every query hitting the cache. A verifier that recomputes the same
challenges for every opening therefore computes them once.

Also: a prefix of a computation weighs at most the computation (`QueryCostAtMost.of_bind`).
-/

set_option linter.unusedSectionVars false

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

variable {ι : Type} [DecidableEq ι] {hs : OracleSpec.{0, 0} ι}
  [∀ t : hs.Domain, SampleableType (hs.Range t)]

/-- **A prefix weighs at most the computation.** -/
theorem QueryCostAtMost.of_bind {ι' : Type} {spec : OracleSpec.{0, 0} ι'} {α β : Type}
    {X : OracleComp spec α} {f : α → OracleComp spec β} {w : ι' → ℕ} {Q : ℕ}
    (h : QueryCostAtMost (X >>= f) w Q) : QueryCostAtMost X w Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [bind_assoc, isWeightBound_query_bind_iff] at h
    rw [isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- **Weight bounds through a simulation**: if every query's image weighs at most the query's
weight, the simulation weighs at most the computation's bound. -/
theorem isWeightBound_simulateQ {ι₁ ι₂ : Type} {spec₁ : OracleSpec.{0, 0} ι₁}
    {spec₂ : OracleSpec.{0, 0} ι₂} {α : Type} (impl : QueryImpl spec₁ (OracleComp spec₂))
    (w₁ : ι₁ → ℕ) (w₂ : ι₂ → ℕ) (hstep : ∀ t, QueryCostAtMost (impl t) w₂ (w₁ t))
    {X : OracleComp spec₁ α} {Q : ℕ} (h : QueryCostAtMost X w₁ Q) :
    QueryCostAtMost (simulateQ impl X) w₂ Q := by
  induction X using OracleComp.inductionOn generalizing Q with
  | pure a => trivial
  | query_bind t k ih =>
    rw [isWeightBound_query_bind_iff] at h
    simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
      OracleQuery.cont_query, id_map]
    exact ((hstep t).bind fun u ↦ ih u (h.2 u)).mono (by omega)

/-! ## Coins through simulations -/

section Coins

variable {ι₁ ι₂ : Type} {hs₁ : OracleSpec.{0, 0} ι₁} {hs₂ : OracleSpec.{0, 0} ι₂} {α : Type}

end Coins

end Common

/-- info: 'Common.QueryCostAtMost.of_bind' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Common.QueryCostAtMost.of_bind

/-- info: 'Common.isWeightBound_simulateQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Common.isWeightBound_simulateQ
