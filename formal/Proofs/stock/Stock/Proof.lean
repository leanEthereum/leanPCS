module

public import Stock.Bridge
import PcsUse.Basic

/-! # The two stock theorems for a fixed chain program

The pinned theorems of the stock system give `Security.Middle.StockKnowledgeSoundness` and
`Security.Middle.StockCompleteness` at the stock extractor and prover of `Stock.Bridge`. Specializing the
adversary preserves its query log. Both games use the same permutation for the adversary and for every
subsequent prover or verifier call.
-/

open LeanPCS

@[expose] public noncomputable section

namespace Stock
open Spec Spec.LeanIsa Security Security.Middle
open Image.LeanVM (StraightLineExtractor)

private theorem digest_lanes (i : Input) : Image.LeanVM.publicInputDigest (lanes i) = digest i := by
  apply Vector.ext
  intro j hj
  interval_cases j <;> rfl

private theorem valid_iff (p : LeanIsaProgram) (i : Input) (e : Trace p) :
    Image.LeanVM.Semantics.ValidExecution p (lanes i) e ↔ ValidExecution p i (execution e) := by
  exact ⟨fun ⟨⟨a, b, c, d⟩, h⟩ ↦ ⟨a, b, c, d, h⟩,
    fun ⟨a, b, c, d, h⟩ ↦ ⟨⟨a, b, c, d⟩, h⟩⟩

private theorem verify_eq (p : LeanIsaProgram) (i : Input) (u : Bytes) :
    Image.LeanVM.leanVmVerifier Security.Rpm.queryPermutation p (lanes i) u =
      Verifier.verifyWith Security.Rpm.queryPermutation (bytecodeWords p) (digest i) u := by
  unfold Image.LeanVM.leanVmVerifier
  rw [digest_lanes]

private def soundRun (p : LeanIsaProgram) (a : Security.Rpm.Comp Choice) := do
  let ((i, u), log) ← Security.Frame.recorded a
  let ok ← Verifier.verifyWith Security.Rpm.queryPermutation (bytecodeWords p) (digest i) u
  pure (i, u, log, ok)

private theorem soundOf (p : LeanIsaProgram) (E : StraightLineExtractor)
    (h : Image.LeanVM.KnowledgeSoundness E) : StockKnowledgeSoundness p (fromExtractor E p) := by
  intro a q hq
  let choose : Choice → Image.LeanVM.ProgramAndInput × Bytes := fun (i, u) ↦ ((p, lanes i), u)
  let result : Input × Bytes × Security.Rpm.Log × Bool → Image.LeanVM.ExperimentOutcome :=
    fun (i, u, log, ok) ↦ Image.LeanVM.ExperimentOutcome.mk p (lanes i) u ok log
  let localResult : Input × Bytes × Security.Rpm.Log × Bool → Bool × Input × Option Middle.Execution :=
    fun (i, u, log, ok) ↦ (ok, i, fromExtractor E p i log u)
  have bound := h (choose <$> a) q ((LeanPcs.queryCostAtMost_map _ _ _ _).2 hq)
  have same : Image.LeanVM.knowledgeSoundnessExperiment (choose <$> a) = result <$> soundRun p a := by
    change (Security.Frame.recorded (choose <$> a) >>= _) = _
    rw [PcsUse.recorded_map, bind_map_left]
    simp only [soundRun, map_bind]
    apply bind_congr
    rintro ⟨⟨i, u⟩, log⟩
    change (Image.LeanVM.leanVmVerifier _ p (lanes i) u >>= _) =
      (Verifier.verifyWith Security.Rpm.queryPermutation (bytecodeWords p) (digest i) u >>= _)
    rw [verify_eq]
    rfl
  rw [same, PcsUse.Pr_run_map] at bound
  change Security.Rpm.Pr (Security.Rpm.run _) _ ≤ _
  have localGame : (do
      let ((i, u), log) ← Security.Frame.recorded a
      let ok ← Verifier.verifyWith Security.Rpm.queryPermutation (bytecodeWords p) (digest i) u
      pure (ok, i, fromExtractor E p i log u)) = localResult <$> soundRun p a := by
    simp only [soundRun, map_bind]
    apply bind_congr
    rintro ⟨⟨i, u⟩, log⟩
    rfl
  rw [localGame, PcsUse.Pr_run_map]
  apply le_trans (Security.Rpm.Pr_mono _ _) bound
  rintro ⟨i, u, log, ok⟩ ⟨hok, bad⟩
  refine ⟨hok, ?_⟩
  rintro ⟨t, ht, hv⟩
  exact bad ⟨execution t, congrArg (Option.map execution) ht, (valid_iff _ _ _).1 hv⟩

open Image.LeanVM.Arithmetization (tableOpcode)
open Image.LeanVM.Semantics (opcodeCountInRun)

private theorem counts_succ (p : LeanIsaProgram) (e : Middle.Execution) (op : Opcode)
    (n : Nat) (r : Registers Field.K) :
    opcodeCountInRun p e.memory op (n + 1) r =
      match p.fetch r.pc, step p e.memory r with
      | some ins, some next =>
        (if Image.LeanVM.Semantics.LeanIsaInstruction.opcode ins = op then 1 else 0) +
          opcodeCountInRun p e.memory op n next
      | _, _ => 0 := by
  unfold opcodeCountInRun
  simp only [Image.LeanVM.Semantics.opcodeCountInRun._f]
  cases p.fetch r.pc <;> cases step p e.memory r <;> rfl

private theorem counts (p : LeanIsaProgram) (e : Middle.Execution) (n : Nat) (r : Registers Field.K) :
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
          have hop : opcode ins = j ↔ Image.LeanVM.Semantics.LeanIsaInstruction.opcode ins =
              tableOpcode ⟨j, hj6⟩ := by
            interval_cases j <;> cases ins <;> exact of_decide_eq_true rfl
          simp only [List.getElem_modify, List.getElem_ofFn]
          split <;> rename_i hh
          · rw [ite_eq_left (hop.mp hh), Nat.add_comm]
          · rw [ite_eq_right (fun h ↦ hh (hop.mpr h)), Nat.zero_add]

private def honestRun (d : Deployment) (a : Security.Rpm.Comp (Input × Middle.Execution)) := do
  let (i, e) ← a
  let some u ← prover Security.Rpm.queryPermutation d.program i e d.rate | return (i, e, false)
  let ok ← Verifier.verifyWith Security.Rpm.queryPermutation (bytecodeWords d.program) (digest i) u
  pure (i, e, ok)

private def choice (d : Deployment) (c : Input × Middle.Execution) :=
  Image.LeanVM.CompletenessChoice.mk d.program (lanes c.1) (trace d.program c.2) d.rate

private theorem completeOf (d : Deployment) (h : Image.LeanVM.Completeness)
    (sizeOfLayout : ∀ (p : LeanIsaProgram) (e : Trace p) (l : Verifier.Layout),
      0 < e.logMemorySize →
      Verifier.buildLayout (bytecodeWords p) e.logMemorySize
        (List.ofFn fun j ↦ Image.LeanVM.Semantics.Execution.opcodeCount e (tableOpcode j)) = some l →
      l.stackLog ≤ 30 → Image.LeanVM.Semantics.Execution.committedSize e ≤ 2 ^ 30) :
    StockCompleteness d prover := by
  intro a q hq
  let result : Input × Middle.Execution × Bool → Image.LeanVM.CompletenessChoice × Bool :=
    fun (i, e, b) ↦ (choice d (i, e), b)
  have bound := h (choice d <$> a) q ((LeanPcs.queryCostAtMost_map _ _ _ _).2 hq)
  have same : Image.LeanVM.completenessExperiment (choice d <$> a) = result <$> honestRun d a := by
    unfold Image.LeanVM.completenessExperiment honestRun
    rw [bind_map_left, map_bind]
    apply bind_congr
    rintro ⟨i, e⟩
    change ((Image.LeanVM.proveAndVerify _ _ _ _) >>= _) = _ <$> (_ >>= _)
    rw [Image.LeanVM.proveAndVerify, bind_assoc, map_bind]
    apply bind_congr
    rintro (_ | proof)
    · rfl
    · change (Image.LeanVM.leanVmVerifier _ d.program (lanes i) proof >>= _) = result <$> (_ >>= _)
      rw [verify_eq]
      rw [map_bind]
      rfl
  rw [same, PcsUse.Pr_run_map] at bound
  change Security.Rpm.Pr (Security.Rpm.run (honestRun d a)) _ ≤ _
  apply le_trans (Security.Rpm.Pr_mono _ _) bound
  rintro ⟨i, e, b⟩ ⟨⟨hv, hr, hr', l, hl, hcap, _⟩, hb⟩
  refine ⟨⟨(valid_iff _ _ _).2 hv, ?_, hr, hr'⟩, hb⟩
  apply sizeOfLayout d.program (trace d.program e) l hv.1 _ hcap
  rw [counts] at hl
  exact hl

/-- A fixed program has the stock knowledge-soundness bound for every adaptive adversary. -/
theorem stockKnowledgeSoundness (p : LeanIsaProgram) : StockKnowledgeSoundness p (extractor p) :=
  soundOf p _ Image.Stock.Reference.knowledge

/-- Every in-scope execution has the stock adaptive completeness bound. -/
theorem stockCompleteness (d : Deployment) : StockCompleteness d prover :=
  completeOf d Image.Stock.Reference.complete Image.Stock.Reference.size_of_layout

end Stock
end
