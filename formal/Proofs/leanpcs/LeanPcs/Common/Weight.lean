-- Ported from leanerVM (https://github.com/Verified-zkEVM/leanerVM), branch `mumbai`, commit
-- 6175f1a07f0dc33bd3d640de0063d1006143ee91, file common/Common/Rerun.lean (MIT OR Apache-2.0). Changes: its prefix
-- weight lemma only.
module

public import LeanPcs.Common.RomComm

@[expose] public section

/-!
# Query weights

A prefix of a computation weighs at most the computation (`QueryCostAtMost.of_bind`).
-/

open OracleComp OracleSpec
open scoped ENNReal

namespace LeanPcs.Common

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

end LeanPcs.Common
