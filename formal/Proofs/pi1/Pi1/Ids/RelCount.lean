-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. The count is legacy
-- `b928045d:formal/legacy/UniKeccakSound/UniKeccakSound/IdsNum/Counts.lean`'s (`relCountK_of`, `tablePartPure_rels_len`), on
-- the code link's relations (`Pi1.Sound.Code`: `tablePartE`, `mainRelsE`, `heapRelationsE`).
module

public import Pi1.Ids.Model

@[expose] public section

/-!
# The relations' number (`Bridges4.relCount`)

`relsAt` is the tables' parts (each its sent values, then at most two relations a flush: `tablePartE_rels_le`), the
memory's three, the bytecode's two, the constraint quotient's (`mainRelsE`), the heap's `3 + |blocks| + 1`
(`heapRelationsE`) and Flock's ring-switch relation: at most `relCountOf S` (**`relCount`**), `177 + |blocks|`.
-/

namespace Pi1.Ids

open LeanVM.Parameters UniSound Spec Spec.Pi1 Spec.KeccakVm Pi1.Sound.Code

/-! ## Loops of fixed reads, counted -/

/-- **A measure grows by at most `c a` a step** of a loop of fixed reads, so by `Σ c a` over the loop. -/
theorem foldReads_le {σ α : Type} (step : σ → α → List E → σ) (k : α → ℕ) (f : σ → ℕ) (c : α → ℕ)
    (h : ∀ s a vs, f (step s a vs) ≤ f s + c a) :
    ∀ (l : List α) (s : σ) (vs : List E), f (foldReads step k l s vs) ≤ f s + (l.map c).sum
  | [], s, _ => by simp [foldReads]
  | a :: l, s, vs => by
    simp only [foldReads, List.map_cons, List.sum_cons]
    have h1 := foldReads_le step k f c h l (step s a (vs.take (k a))) (vs.drop (k a))
    have h2 := h s a (vs.take (k a))
    omega

theorem sum_map_const {α : Type} (l : List α) (c : ℕ) : (l.map fun _ ↦ c).sum = c * l.length := by
  induction l with
  | nil => simp
  | cons _ l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    ring

/-! ## A table's relations -/

/-- A table's relations, bounded: its sent values', two a flush. -/
def tabRels (t : Table) : ℕ := (sentColumns t).length + 2 * (t.flushes.pull.zip t.flushes.push).length

theorem tableSent_size (t : Table) (pt : List E) :
    ∀ (l : List (ℕ × E)) (acc : Array (Option E) × Array (Relation E)),
      (l.foldl (fun (acc : Array (Option E) × Array (Relation E)) cv ↦
        (acc.1.set! cv.1 (some cv.2), acc.2.push ⟨[term (.table t.opcode cv.1) pt 1], cv.2⟩)) acc).2.size =
        acc.2.size + l.length
  | [], acc => by simp
  | cv :: l, acc => by
    rw [List.foldl_cons, tableSent_size t pt l]
    simp only [Array.size_push, List.length_cons]
    omega

theorem tableSentE_size (t : Table) (pt vals : List E) :
    (tableSentE t pt vals).2.size ≤ (sentColumns t).length := by
  unfold tableSentE
  rw [tableSent_size]
  simp

theorem flushStepE_size (t : Table) (pt weights : List E) (beta : E) (sent : Array (Option E))
    (acc : E × E × Array (Relation E)) (pp : List Form × List Form) (vs : List E) :
    (flushStepE t pt weights beta sent acc pp vs).2.2.size ≤ acc.2.2.size + 2 := by
  obtain ⟨pull, push, rels⟩ := acc
  unfold flushStepE
  dsimp only
  split_ifs <;> simp

/-- **A table's part's relations**: its sent values', at most two a flush. -/
theorem tablePartE_rels_le (t : Table) (lh : ℕ) (weights : List E) (beta : E) (point vals : List E) :
    (tablePartE t lh weights beta point vals).1.2.length ≤ tabRels t := by
  unfold tablePartE tabRels
  dsimp only
  rw [Array.length_toList]
  have h1 := tableSentE_size t (point.take lh) (vals.take (sentColumns t).length)
  have h2 := foldReads_le (flushStepE t (point.take lh) weights beta
      (tableSentE t (point.take lh) (vals.take (sentColumns t).length)).1)
    (flushReadsE (sentPatternE t)) (fun s ↦ s.2.2.size) (fun _ ↦ 2)
    (fun s a vs ↦ flushStepE_size _ _ _ _ _ s a vs) (t.flushes.pull.zip t.flushes.push)
    (1, 1, (tableSentE t (point.take lh) (vals.take (sentColumns t).length)).2) (vals.drop (sentColumns t).length)
  rw [sum_map_const] at h2
  dsimp only at h2
  refine h2.trans ?_
  omega

/-- The tables' relations, bounded. -/
def tablesRels : ℕ := (tables.map tabRels).sum

/-- The tables' loop: at most `tablesRels` relations. -/
theorem tablesRels_size (heights : List ℕ) (weights : List E) (beta : E) (w vs : List E) :
    (foldReads (mainTableStepE heights weights beta w) tableReadsE tables
      ((#[] : Array (TablePart E)), (#[] : Array (Relation E))) vs).2.size ≤ tablesRels := by
  have h := foldReads_le (mainTableStepE heights weights beta w) tableReadsE (fun s ↦ s.2.size) tabRels
    (fun s a vs ↦ by
      simp only [mainTableStepE, Array.size_append, List.size_toArray]
      exact Nat.add_le_add_left (tablePartE_rels_le _ _ _ _ _ _) _) tables (#[], #[]) vs
  simpa [tablesRels] using h

/-- **`mainRelsE`'s relations**: the tables', then six. -/
theorem mainRelsE_size (S : Shape) (pw alphas weights : List E) (beta gamma t : E) (w vals : List E) :
    (mainRelsE S pw alphas weights beta gamma t w vals).relations.size ≤ tablesRels + 6 := by
  unfold mainRelsE
  dsimp only
  simp only [Array.size_push]
  have h := tablesRels_size S.heights weights beta w vals
  omega

/-! ## `C2`'s relations -/

theorem heapBlockStepE_size (h : ℕ) (active w : List E) (m : MainRels)
    (acc : Array (Relation E) × Array (ℕ × List ℕ)) (bi : Block × ℕ) :
    (heapBlockStepE h active w m acc bi).1.size = acc.1.size + 1 := by
  obtain ⟨rels, lc⟩ := acc
  obtain ⟨b, i⟩ := bi
  unfold heapBlockStepE
  dsimp only
  split <;> simp

theorem heapBlocks_size (h : ℕ) (active w : List E) (m : MainRels) :
    ∀ (l : List (Block × ℕ)) (acc : Array (Relation E) × Array (ℕ × List ℕ)),
      (l.foldl (heapBlockStepE h active w m) acc).1.size = acc.1.size + l.length
  | [], acc => by simp
  | bi :: l, acc => by
    rw [List.foldl_cons, heapBlocks_size h active w m l, heapBlockStepE_size]
    simp only [List.length_cons]
    omega

/-- **`C2`'s relations**: the heap's value, tree and root, one a block, the constraint quotient's. -/
theorem heapRelationsE_size (S : Shape) (active weights : List E) (beta : E) (w : List E) (m : MainRels)
    (relations : Array (Relation E)) :
    (heapRelationsE S active weights beta w m relations).1.size = relations.size + 4 + S.heap.blocks.length := by
  unfold heapRelationsE
  dsimp only
  rw [Array.size_push, heapBlocks_size]
  simp only [Array.size_push, List.length_zipIdx]
  omega

/-! ## The relations at `t` -/

/-- **The relations' number, bounded**: the tables', `6` more of `mainRelsE`, `C2`'s `4 + |blocks|`, Flock's one. -/
def relCountOf (S : Shape) : ℕ := tablesRels + 11 + S.heap.blocks.length

/-- **`relCount`**: at most `relCountOf S` relations at `t`. -/
theorem relCount (D : Dep) : ∀ s ch fd t vals, (relsAt D s ch fd t vals).length ≤ relCountOf D.shape := by
  intro s ch fd t vals
  unfold relsAt relCountOf
  dsimp only
  rw [Array.length_toList, Array.size_push, heapRelationsE_size]
  have := mainRelsE_size D.shape (publicWords s.1) (squaresE (ch.getD 0 0) 4)
    (UniStatement.eqKernel (squaresE (ch.getD 0 0) 4)).toList (ch.getD 1 0) (ch.getD 2 0) t (wOf D.shape t) vals
  omega

end Pi1.Ids

end

/-- info: 'Pi1.Ids.relCount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Ids.relCount
