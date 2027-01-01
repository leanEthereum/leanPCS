module

public import Stock.Bridge
import PcsUse.Basic

/-! # The two stock theorems for a fixed chain program

The pinned theorems of the stock system give `Security.Pi1.StockKnowledgeSoundness` and
`Security.Pi1.StockCompleteness` at the stock extractor and prover of `Stock.Bridge`. Specializing the
adversary preserves its query log. Both games use the same permutation for the adversary and for every
subsequent prover or verifier call.
-/

@[expose] public noncomputable section

namespace Stock
open Spec LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Security Security.Pi1
open LeanVM (bytecodeWords)
open LeanVM (StraightLineExtractor)

private theorem digest_lanes (i : Input) : LeanVM.publicInputDigest (lanes i) = digest i := by
  apply Vector.ext
  intro j hj
  interval_cases j <;> rfl

private theorem valid_iff (p : LeanIsaProgram) (i : Input) (e : Trace p) :
    LeanVM.Semantics.ValidExecution p (lanes i) e ↔ ValidExecution p i (execution e) := by
  exact ⟨fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨a, b, c, d, h⟩,
    fun ⟨a, b, c, d, h⟩ ↦ ⟨⟨a, b, c, d⟩, h⟩⟩

private theorem verify_eq (p : LeanIsaProgram) (i : Input) (u : Bytes) :
    LeanVM.leanVmVerifier Rpm.queryPermutation p (lanes i) u =
      LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords p) (digest i) u := by
  unfold LeanVM.leanVmVerifier
  rw [digest_lanes]

private def soundRun (p : LeanIsaProgram) (a : Rpm.Comp Choice) := do
  let ((i, u), log) ← Security.Frame.recorded a
  let ok ← LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords p) (digest i) u
  pure (i, u, log, ok)

private theorem soundOf (p : LeanIsaProgram) (E : StraightLineExtractor)
    (h : LeanVM.KnowledgeSoundness E) : StockKnowledgeSoundness p (fromExtractor E p) := by
  intro a q hq
  let choose : Choice → LeanVM.ProgramAndInput × Bytes := fun (i, u) ↦ ((p, lanes i), u)
  let result : Input × Bytes × Rpm.Log × Bool → LeanVM.ExperimentOutcome :=
    fun (i, u, log, ok) ↦ LeanVM.ExperimentOutcome.mk p (lanes i) u ok log
  let localResult : Input × Bytes × Rpm.Log × Bool → Bool × Input × Option Pi1.Execution :=
    fun (i, u, log, ok) ↦ (ok, i, fromExtractor E p i log u)
  have bound := h (choose <$> a) q ((LeanPcs.queryCostAtMost_map _ _ _ _).2 hq)
  have same : LeanVM.knowledgeSoundnessExperiment (choose <$> a) = result <$> soundRun p a := by
    change (Security.Frame.recorded (choose <$> a) >>= _) = _
    rw [PcsUse.recorded_map, bind_map_left]
    simp only [soundRun, map_bind]
    apply bind_congr
    rintro ⟨⟨i, u⟩, log⟩
    change (LeanVM.leanVmVerifier _ p (lanes i) u >>= _) =
      (LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords p) (digest i) u >>= _)
    rw [verify_eq]
    rfl
  rw [same, PcsUse.Pr_run_map] at bound
  change Rpm.Pr (Rpm.run _) _ ≤ _
  have localGame : (do
      let ((i, u), log) ← Security.Frame.recorded a
      let ok ← LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords p) (digest i) u
      pure (ok, i, fromExtractor E p i log u)) = localResult <$> soundRun p a := by
    simp only [soundRun, map_bind]
    apply bind_congr
    rintro ⟨⟨i, u⟩, log⟩
    rfl
  rw [localGame, PcsUse.Pr_run_map]
  apply le_trans (Rpm.Pr_mono _ _) bound
  rintro ⟨i, u, log, ok⟩ ⟨hok, bad⟩
  refine ⟨hok, ?_⟩
  rintro ⟨t, ht, hv⟩
  exact bad ⟨execution t, congrArg (Option.map execution) ht, (valid_iff _ _ _).1 hv⟩

open LeanVM.Arithmetization (tableOpcode)
open LeanVM.Semantics (opcodeCountInRun)

private theorem counts_succ (p : LeanIsaProgram) (e : Pi1.Execution) (op : Opcode)
    (n : Nat) (r : Registers LeanVM.Parameters.K) :
    opcodeCountInRun p e.memory op (n + 1) r =
      match p.fetch r.pc, step p e.memory r with
      | some ins, some next =>
        (if LeanVM.Semantics.LeanIsaInstruction.opcode ins = op then 1 else 0) +
          opcodeCountInRun p e.memory op n next
      | _, _ => 0 := by
  unfold opcodeCountInRun
  simp only [LeanVM.Semantics.opcodeCountInRun._f]
  cases p.fetch r.pc <;> cases step p e.memory r <;> rfl

private theorem counts (p : LeanIsaProgram) (e : Pi1.Execution) (n : Nat) (r : Registers LeanVM.Parameters.K) :
    rowCounts p e n r = List.ofFn fun j ↦ opcodeCountInRun p e.memory (tableOpcode j) n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    simp only [rowCounts, counts_succ p e]
    cases p.fetch r.pc with
    | none => rfl
    | some ins =>
      cases step p e.memory r with
      | none => rfl
      | some next =>
        simp only [ih]
        apply List.ext_getElem
        · simp
        · intro j hj hj'
          have hj6 : j < 6 := by simpa using hj'
          have hop : opcode ins = j ↔ LeanVM.Semantics.LeanIsaInstruction.opcode ins =
              tableOpcode ⟨j, hj6⟩ := by
            interval_cases j <;> cases ins <;> exact of_decide_eq_true rfl
          simp only [List.getElem_modify, List.getElem_ofFn]
          split <;> rename_i hh
          · rw [ite_eq_left (hop.mp hh), Nat.add_comm]
          · rw [ite_eq_right (fun h ↦ hh (hop.mpr h)), Nat.zero_add]

private def honestRun (d : Deployment) (a : Rpm.Comp (Input × Pi1.Execution)) := do
  let (i, e) ← a
  let some u ← prover Rpm.queryPermutation d.program i e d.rate | return (i, e, false)
  let ok ← LeanVM.Protocol.Verifier.verifyWith Rpm.queryPermutation (bytecodeWords d.program) (digest i) u
  pure (i, e, ok)

private def choice (d : Deployment) (c : Input × Pi1.Execution) :=
  LeanVM.CompletenessChoice.mk d.program (lanes c.1) (trace d.program c.2) d.rate

private theorem completeOf (d : Deployment) (h : LeanVM.Completeness) (sizeOfLayout : ∀ (p : LeanIsaProgram) (e : Trace
                                                                                                               p) (l :
                                                                                                                    LeanVM.Protocol.Verifier.Layout),
      0 < e.logMemorySize →
      LeanVM.Protocol.Verifier.buildLayout (bytecodeWords p) e.logMemorySize
        (List.ofFn fun j ↦ LeanVM.Semantics.Execution.opcodeCount e (tableOpcode j)) = some l →
      l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack →
        LeanVM.Semantics.Execution.committedSize e ≤ LeanVM.Prover.maxCommitted) :
    StockCompleteness d prover := by
  intro a q hq
  let result : Input × Pi1.Execution × Bool → LeanVM.CompletenessChoice × Bool :=
    fun (i, e, b) ↦ (choice d (i, e), b)
  have bound := h (choice d <$> a) q ((LeanPcs.queryCostAtMost_map _ _ _ _).2 hq)
  have same : LeanVM.completenessExperiment (choice d <$> a) = result <$> honestRun d a := by
    unfold LeanVM.completenessExperiment honestRun
    rw [bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨i, e⟩
    change ((LeanVM.proveAndVerify _ _ _ _) >>= _) = _ <$> (_ >>= _)
    rw [LeanVM.proveAndVerify, bind_assoc, map_bind]
    apply bind_congr
    rintro (_ | proof)
    · rfl
    · change (LeanVM.leanVmVerifier _ d.program (lanes i) proof >>= _) = result <$> (_ >>= _)
      rw [verify_eq]
      rw [map_bind]
      rfl
  rw [same, PcsUse.Pr_run_map] at bound
  change Rpm.Pr (Rpm.run (honestRun d a)) _ ≤ _
  apply le_trans (Rpm.Pr_mono _ _) bound
  rintro ⟨i, e, b⟩ ⟨⟨hv, hr, hr', l, hl, hcap, _⟩, hb⟩
  refine ⟨⟨(valid_iff _ _ _).2 hv, ?_, hr, hr'⟩, hb⟩
  apply sizeOfLayout d.program (trace d.program e) l hv.1 _ hcap
  rw [counts] at hl
  exact hl

/-- A fixed program has the stock knowledge-soundness bound for every adaptive adversary. -/
theorem stockKnowledgeSoundness (p : LeanIsaProgram) : StockKnowledgeSoundness p (extractor p) :=
  soundOf p _ Stock.Reference.knowledge

/-- Every in-scope execution has the stock adaptive completeness bound. -/
theorem stockCompleteness (d : Deployment) : StockCompleteness d prover :=
  completeOf d Stock.Reference.complete Stock.Reference.size_of_layout

end Stock
end
