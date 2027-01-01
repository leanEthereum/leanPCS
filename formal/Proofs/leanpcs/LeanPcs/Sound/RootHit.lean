module

public import LeanPcs.Sound.Extractor
public import LeanPcs.Protocol.ToVCVio.Rom.FreshEvent
import LeanPcs.Protocol.Compile.Rom.Encoding

/-!
# The commitment binds: the probability of a root hit

The event of `extract_of_static` (`LeanPcs.Sound.Extractor`) is rare in the random-oracle
experiment split at the commitment (`commitRun`): a commit phase `A₁`, then a second phase `B` (the
opening phase and the verifier) from the log the commit phase left, against the lazily sampled
hash oracle and permutation over one ordered log (`Rom.loggedRO`); the outcome holds the two
outputs, the length `k` of the log at the commitment and the final log.

* `prEvent_rootHit_le` (iii): each fresh hash answer after the commitment is the committed root
  with probability `2^-320`, so `RootHit` has probability at most `Q/2^320` over the `Q` queries
  of the second phase.
-/

@[expose] public section

/- The enumerations of the digests and of the states must never be unfolded by unification. -/
attribute [local irreducible] LeanPcs.Protocol.Compile.instFintypeDigest
  LeanVM.Protocol.Compile.instFintypeKState instFintypeVector

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters LeanPcs.Protocol LeanVM.Protocol
open LeanPcs.Protocol.Compile
open OracleComp OracleSpec MeasureTheory
open scoped ENNReal

/-! ## The experiment split at the commitment -/

/-- **The logged experiment split at the commitment**: the commit phase `A₁` against the logged
oracles (`Rom.loggedRO`) from the empty log, then the second phase `B` on its output, from the log
the commit phase left. The outcome is the two outputs, the length of the log at the commitment,
and the final log. -/
noncomputable def commitRun {γ β : Type} (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) : ProbComp ((γ × β) × ℕ × Rom.Log 5) :=
  (simulateQ Rom.loggedRO A₁).run [] >>= fun p ↦
    (fun r : β × Rom.Log 5 ↦ ((p.1, r.1), p.2.length, r.2)) <$>
      (simulateQ Rom.loggedRO (B p.1)).run p.2

/-- **(iii) The root is hit after the commitment** with probability at most `Q/2^320`, `Q` the
queries of the second phase. -/
theorem prEvent_rootHit_le {γ β : Type} (A₁ : OracleComp PcsCalls γ)
    (B : γ → OracleComp PcsCalls β) (root : γ → Digest320) (Q : ℕ)
    (hB : ∀ a, IsTotalQueryBound (B a) Q) :
    Pr{let z ← commitRun A₁ B}[RootHit (root z.1.1) z.2.1 z.2.2] ≤ (Q : ℝ≥0∞) / 2 ^ 320 := by
  classical
  unfold commitRun
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun p _ ↦ ?_
  rw [prEvent_map]
  obtain ⟨bad, hbad⟩ : ∃ bad : Rom.Log 5 → Rom.Entry 5 → Prop, ∀ ℓ e,
      bad ℓ e ↔ p.2.length ≤ ℓ.length ∧ ∃ x, e = .inl (x, root p.1) := ⟨_, fun _ _ ↦ Iff.rfl⟩
  have hstep : Rom.LogFreshStepBound (fun ℓ : Rom.Log 5 ↦ if Rom.BadAt bad ℓ then (1 : ℝ≥0∞) else 0)
      (1 / 2 ^ 320) := by
    refine Rom.logFreshStepBound_badAt bad _ (fun ℓ e h ↦ ?_) fun ℓ x _ ↦ ?_
    · obtain ⟨-, _, h⟩ := (hbad ℓ _).mp h
      cases h
    rw [Compile.Rom.card_vec 5 _, Nat.cast_pow, Nat.cast_ofNat]
    gcongr
    refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun a ha b hb ↦ ?_)
    obtain ⟨-, _, ha⟩ := (hbad ℓ _).mp (Finset.mem_filter.mp ha).2
    obtain ⟨-, _, hb⟩ := (hbad ℓ _).mp (Finset.mem_filter.mp hb).2
    rw [(Prod.mk.inj (Sum.inl.inj ha)).2, (Prod.mk.inj (Sum.inl.inj hb)).2]
  have h := Rom.prEvent_run_loggedRO_le_of_freshStepBound hstep (B p.1) Q (hB p.1) p.2
    (fun _ ℓ ↦ RootHit (root p.1) p.2.length ℓ) fun z _ ⟨j, hj, hkj, hx⟩ ↦
      (ite_eq_left (show Rom.BadAt bad z.2 from
        ⟨j, hj, (hbad _ _).mpr ⟨by rw [List.length_take, min_eq_left hj.le]; exact hkj, hx⟩⟩)).ge
  have hnot : ¬ Rom.BadAt bad p.2 := fun ⟨j, hj, hb⟩ ↦ by
    have hkj := ((hbad _ _).mp hb).1
    rw [List.length_take, min_eq_left hj.le] at hkj
    omega
  rw [ite_eq_right hnot, zero_add, mul_one_div] at h
  exact h

end LeanPcs

end
