module

public import PcsUse.Frame
public import PcsUse.Complete

/-!
# A protocol's game in the shapes of `PcsUse`

A protocol's experiment records its setup (`Security.Frame.honestCommitment`, itself recorded) and its adversary
separately and hands their logs' concatenation to the extractor. `recorded_seq`: recording both at once records
that concatenation, so the experiment is a recorded game (`bind_recorded_seq`), the shape of `frameExperiment`,
`openingExperiment` and `fresh_le`; recording a computation keeps its distribution (`Pr_run_recorded`). The calls:
a sequence costs the sum (`queryCostAtMost_bind`), a record its computation's (`queryCostAtMost_recorded`), an
honest commitment at most `2^40` (`honestCommitment_cost`).
-/

@[expose] public section

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics
open Security.Frame (recorded)

/-! ## Calls -/

/-- **A sequence costs at most the sum.** -/
theorem queryCostAtMost_bind {Q' : Type} {A : Q' → Type} {α β : Type} (cost : Q' → ℕ) :
    ∀ {c : Rpm.Free Q' A α} {f : α → Rpm.Free Q' A β} {a b : ℕ}, c.QueryCostAtMost cost a →
      (∀ x, (f x).QueryCostAtMost cost b) → (c >>= f).QueryCostAtMost cost (a + b)
  | .pure x, _, _, _, _, hf => queryCostAtMost_mono cost (hf x) (Nat.le_add_left _ _)
  | .query q k, f, a, b, hc, hf => ⟨by have := hc.1; omega, fun r ↦ by
      have hq := hc.1
      have h := queryCostAtMost_bind cost (c := k r) (hc.2 r) hf
      rw [show a + b - cost q = a - cost q + b by omega]
      exact h⟩

/-- **A record costs its computation's calls.** -/
theorem queryCostAtMost_recorded_run {α : Type} :
    ∀ {c : Rpm.Comp α} {a : ℕ} (l : Rpm.Log), c.QueryCostAtMost Rpm.permutationCallCost a →
      ((c.interp Rpm.recordQuery).run l).QueryCostAtMost Rpm.permutationCallCost a
  | .pure _, _, _, _ => trivial
  | .query q k, _, l, h => by
    have e : ((Rpm.Free.query q k).interp Rpm.recordQuery).run l =
        Rpm.Free.query q fun r ↦ ((k r).interp Rpm.recordQuery).run (l ++ [⟨q, r⟩]) := rfl
    rw [e]
    exact ⟨h.1, fun r ↦ queryCostAtMost_recorded_run _ (h.2 r)⟩

theorem queryCostAtMost_recorded {α : Type} {c : Rpm.Comp α} {a : ℕ}
    (h : c.QueryCostAtMost Rpm.permutationCallCost a) :
    (recorded c).QueryCostAtMost Rpm.permutationCallCost a :=
  queryCostAtMost_recorded_run [] h

/-- **An honest commitment makes at most `2^40` calls.** -/
theorem honestCommitment_cost (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    (Security.Frame.honestCommitment shape words).QueryCostAtMost Rpm.permutationCallCost (2 ^ 40) :=
  queryCostAtMost_recorded (by
    rw [map_eq_bind_pure_comp]
    exact queryCostAtMost_mono _ (queryCostAtMost_bind _ (b := 0) (commit_cost shape words)
      (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega))

/-! ## Two recorded parts -/

/-- A setup's record, then an adversary's record on its value. -/
def recordedSeq {σ α : Type} (S : Rpm.Comp σ) (A : σ → Rpm.Comp α) :
    Rpm.Comp ((σ × Rpm.Log) × (α × Rpm.Log)) :=
  recorded S >>= fun p ↦ recorded (A p.1) >>= fun q ↦ pure (p, q)

/-- **Recording a setup's record and an adversary's records their logs one after the other.** -/
theorem recorded_seq {σ α : Type} (S : Rpm.Comp σ) (A : σ → Rpm.Comp α) :
    recorded (recordedSeq S A) = (fun z ↦ (z, z.1.2 ++ z.2.2)) <$> recordedSeq S A := by
  simp only [recordedSeq, recorded_bind, recorded_recorded, recorded_pure, bind_map_left, map_bind,
    map_pure, List.append_nil]

/-- **A game with a recorded setup and a recorded adversary is a recorded game**, its log the two logs one
after the other. -/
theorem bind_recordedSeq {σ α β : Type} (S : Rpm.Comp σ) (A : σ → Rpm.Comp α)
    (k : (σ × Rpm.Log) × (α × Rpm.Log) → Rpm.Comp β) :
    recordedSeq S A >>= k = recorded (recordedSeq S A) >>= fun z ↦ k z.1 := by
  rw [recorded_seq, bind_map_left]

/-- The calls of a setup's and an adversary's records. -/
theorem recordedSeq_cost {σ α : Type} {S : Rpm.Comp σ} {A : σ → Rpm.Comp α} {a b : ℕ}
    (hS : S.QueryCostAtMost Rpm.permutationCallCost a)
    (hA : ∀ s, (A s).QueryCostAtMost Rpm.permutationCallCost b) :
    (recordedSeq S A).QueryCostAtMost Rpm.permutationCallCost (a + b) :=
  queryCostAtMost_bind _ (queryCostAtMost_recorded hS) fun p ↦
    queryCostAtMost_mono _ (queryCostAtMost_bind _ (b := 0) (queryCostAtMost_recorded (hA p.1))
      (fun _ ↦ (trivial : Rpm.Free.QueryCostAtMost _ (Rpm.Free.pure _) 0))) (by omega)

/-- **Recording a game keeps its probabilities.** -/
theorem Pr_run_recorded {α : Type} (c : Rpm.Comp α) (p : α → Prop) :
    Rpm.Pr (Rpm.run c) p = Rpm.Pr (Rpm.run (recorded c)) fun z ↦ p z.1 := by
  conv_lhs => rw [← fst_recorded c]
  rw [Pr_run_map]

end PcsUse

/-- info: 'PcsUse.recorded_seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.recorded_seq

end
