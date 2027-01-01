module

public import VerifierCircuit.Proof.BusSidesUCount
public import VerifierCircuit.Proof.KeccakUMask

open LeanPCS

/-! # The widths of the evaluations of the table sumcheck

Each run of the table sumcheck of a range returns, for each table, evaluations of its width
(`tableSumcheckU_widths`). -/

@[expose] public section

namespace VerifierCircuit.Proof

open Spec.Field Spec.VerifierCircuit

theorem walkForall₂ {α β : Type} {f : α → Walk β} {R : α → β → Prop} (xs : List α)
    (each : ∀ x, WalkReturns (f x) (R x)) : WalkReturns (xs.mapM f) (List.Forall₂ R xs) := by
  induction xs with
  | nil => exact WalkReturns.pure .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact (each x).bind fun _ h => ih.bind fun _ hs => WalkReturns.pure (.cons h hs)

/-- The heights of `counts` are one for each table. -/
theorem tableSumcheckU_widths (counts : Universal.Counts) (forms : Array (Array SymForm)) (cp fp point : List Val)
    (target : Val) (heights : counts.heights.length = Spec.Verifier.tables.length) :
    WalkReturns (Universal.tableSumcheck Spec.Verifier.tables counts forms cp fp point target)
      (fun ev => ev.map (·.2.length) = Spec.Verifier.tableWidths) := by
  unfold Universal.tableSumcheck
  refine (BuildReturns.liftWalk ⟨fun run => mapM_run_length _ _ run⟩).bind fun below hbelow => ?_
  iterate 3 refine WalkReturns.skip _ fun _ => ?_
  refine (walkForall₂ (R := fun (p : Spec.Verifier.Table × List Val) (row : TableEvaluations) =>
    row.2.length = p.1.width) _ fun p =>
      WalkReturns.skip _ fun _ => (nextScalars_length _).bind fun _ h => WalkReturns.pure h).bind
    fun rows hrows => ?_
  refine WalkReturns.skip _ fun _ => WalkReturns.skip _ fun _ => WalkReturns.pure ?_
  have zipped : (Spec.Verifier.tables.zip below).map (·.1.width) = Spec.Verifier.tableWidths := by
    have fst := List.map_fst_zip (l₁ := Spec.Verifier.tables) (l₂ := below) (by omega)
    rw [show (fun x : Spec.Verifier.Table × List Val => x.1.width) = Spec.Verifier.Table.width ∘ Prod.fst from rfl,
      ← List.map_map, fst]
    rfl
  rw [← zipped]
  clear zipped
  generalize Spec.Verifier.tables.zip below = ps at hrows ⊢
  induction hrows with
  | nil => rfl
  | cons h _ ih => simp [h, ih]

end VerifierCircuit.Proof
