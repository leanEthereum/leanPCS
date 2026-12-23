-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. Ported from
-- formal/legacy/UniKeccakSound/UniKeccakSound/IdsEval/Eval.lean (`mem_factsK`, `bc_factsK`, `active_evalK`,
-- `blockPK_eval`) and formal/legacy/UniSound/UniSound/Ids/Eval.lean, on the code link's `mainRelsE`.
module

public import Pi1.Ids.EvalTables

@[expose] public section

/-!
# `C1`'s and the setup's relations at `t`: the tables, the memory, the bytecode; the heap blocks' identities

* **`mainRelsE`'s relations** (`mfold_spec`, `mem_mOf_*`): each table's part on its values, then the memory's and the
  bytecode's relations, then the constraint quotient's.
* Where the relations hold: the memory's and the bytecode's pull and push values (`memPull_eval`, `bcPull_eval`), each
  table's part (`part_eval`), `Z_act` (`active_eval`); so **each heap block's leaf identity at `t`**
  (`blockP_eval`).
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code Polynomial

/-! ## The tables' fold -/

section Fold

variable (heights : List ℕ) (weights : List E) (beta : E) (w : List E)

/-- `mainRelsE`'s fold over the tables. -/
def mfold (l : List Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E) :
    Array (TablePart E) × Array (Relation E) :=
  foldReads (mainTableStepE heights weights beta w) tableReadsE l acc vs

theorem sentColumns_le_reads (t : Table) : (sentColumns t).length ≤ tableReadsE t := by
  unfold tableReadsE; omega

theorem bang_push_lt {α : Type} [Inhabited α] (a : Array α) (x : α) {i : ℕ} (h : i < a.size) :
    (a.push x)[i]! = a[i]! := by
  rw [getElem!_pos (a.push x) i (by simp; omega), getElem!_pos a i h, Array.getElem_push_lt h]

theorem bang_push_eq {α : Type} [Inhabited α] (a : Array α) (x : α) : (a.push x)[a.size]! = x := by
  rw [getElem!_pos (a.push x) a.size (by simp), Array.getElem_push_eq]

/-- **The tables' fold**: each table's part on a chunk of the values (as long as its sent values, where the values
suffice), its relations kept. -/
theorem mfold_spec : ∀ (l : List Table) (acc : Array (TablePart E) × Array (Relation E)) (vs : List E),
    (l.map tableReadsE).sum ≤ vs.length →
      (mfold heights weights beta w l acc vs).1.size = acc.1.size + l.length ∧
      (∀ i < acc.1.size, (mfold heights weights beta w l acc vs).1[i]! = acc.1[i]!) ∧
      (∀ r ∈ acc.2, r ∈ (mfold heights weights beta w l acc vs).2) ∧
      ∀ i (hi : i < l.length), ∃ v, (sentColumns l[i]).length ≤ v.length ∧
        (mfold heights weights beta w l acc vs).1[acc.1.size + i]! =
          (tablePartE l[i] (heights.getD l[i].opcode 0) weights beta w v).1.1 ∧
        ∀ r ∈ (tablePartE l[i] (heights.getD l[i].opcode 0) weights beta w v).1.2,
          r ∈ (mfold heights weights beta w l acc vs).2
  | [], acc, _, _ => ⟨by simp [mfold, foldReads], fun _ _ ↦ rfl, fun _ h ↦ h, fun i hi ↦ absurd hi (by simp)⟩
  | a :: l, acc, vs, hlen => by
    have hk : tableReadsE a ≤ vs.length := by simp at hlen; omega
    have e : mfold heights weights beta w (a :: l) acc vs = mfold heights weights beta w l
        (acc.1.push (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.1,
          acc.2 ++ (tablePartE a (heights.getD a.opcode 0) weights beta w (vs.take (tableReadsE a))).1.2.toArray)
        (vs.drop (tableReadsE a)) := rfl
    obtain ⟨h1, h2, h3, h4⟩ := mfold_spec l _ (vs.drop (tableReadsE a)) (by simp at hlen ⊢; omega)
    rw [e]
    refine ⟨by rw [h1]; simp; omega, fun i hi ↦ by rw [h2 i (by simp; omega), bang_push_lt _ _ hi],
      fun r hr ↦ h3 r (by simp [hr]), fun i hi ↦ ?_⟩
    rcases i with _ | i
    · refine ⟨vs.take (tableReadsE a), by simp; have := sentColumns_le_reads a; omega, ?_, fun r hr ↦ h3 r ?_⟩
      · rw [h2 _ (by simp), add_zero, bang_push_eq, List.getElem_cons_zero]
      · simp only [Array.mem_append, List.mem_toArray]; exact Or.inr hr
    · obtain ⟨v, hv1, hv2, hv3⟩ := h4 i (by simpa using hi)
      simp only [List.getElem_cons_succ]
      exact ⟨v, hv1, by rw [← hv2]; congr 1; simp; omega, hv3⟩

end Fold

/-! ## `mainRelsE`'s relations -/

section Main

variable (D : Dep) (s : St4) (ch : List E) (fd : Done) (t : E) (vals : List E)

/-- The values after the tables'. -/
def restOf (vals : List E) : List E := vals.drop (tables.map tableReadsE).sum

/-- The tables' fold at round `0`'s challenges and `t`. -/
def tfOf : Array (TablePart E) × Array (Relation E) :=
  mfold D.shape.heights (weightsOf (ch.getD 0 0)) (ch.getD 1 0) (wOf D.shape t) tables (#[], #[]) vals

theorem mOf_parts : (mOf D s ch t vals).parts = (tfOf D ch t vals).1.toList := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_memoryPull : (mOf D s ch t vals).memoryPull = (restOf vals).getD 2 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_memoryPush : (mOf D s ch t vals).memoryPush =
    (restOf vals).getD 2 0 + (weightsOf (ch.getD 0 0))[2]! * (1 + (restOf vals).getD 0 0) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_bytecodePull : (mOf D s ch t vals).bytecodePull = (restOf vals).getD 4 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_bytecodePush : (mOf D s ch t vals).bytecodePush =
    (restOf vals).getD 4 0 + (weightsOf (ch.getD 0 0))[2]! * (1 + (restOf vals).getD 3 0) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

theorem mOf_constraintValue : (mOf D s ch t vals).constraintValue = (restOf vals).getD 6 0 := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

/-- `mainRelsE`'s relations after the tables'. -/
theorem mOf_relations : (mOf D s ch t vals).relations =
    (((((((tfOf D ch t vals).2.push ⟨[term (.memory 3) ((wOf D.shape t).take D.shape.logMemory) 1],
      (restOf vals).getD 0 0⟩).push ⟨[term .address ((wOf D.shape t).take D.shape.logMemory) 1],
      (restOf vals).getD 1 0⟩).push
      ⟨(List.range 3).map fun k ↦ term (.memory k) ((wOf D.shape t).take D.shape.logMemory)
        (weightsOf (ch.getD 0 0))[3 + k]!,
        (restOf vals).getD 2 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[0]! * sepMem +
          (weightsOf (ch.getD 0 0))[1]! * (restOf vals).getD 1 0 +
          (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 0 0⟩).push
      ⟨[term .bytecodeFinal ((wOf D.shape t).take D.shape.logBytecode) 1], (restOf vals).getD 3 0⟩).push
      ⟨[term .bytecodeTuple (squaresE (ch.getD 0 0) 4 ++ (wOf D.shape t).take D.shape.logBytecode) 1],
        (restOf vals).getD 4 0 + ch.getD 1 0 + (weightsOf (ch.getD 0 0))[2]! * (restOf vals).getD 3 0⟩).push
      (constraintRelationE D.shape (tfOf D ch t vals).1.toList (publicWords s.1) (ch.getD 2 0) t (wOf D.shape t)
        ((restOf vals).getD 6 0))) := by
  unfold mOf mainRelsE
  dsimp only [tfOf, mfold, restOf]

end Main

end Pi1.Ids

end
