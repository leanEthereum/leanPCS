-- New here: every relation `mainRelsE` states on the honest values holds, but the bytecode tuple's and the
-- constraint relation.
module

public import Pi1.Complete.Core.Rel.Values.Tables

/-!
# The main relations at `t`

**`mainRels_holds`**: on the values the honest prover sends (`valuesAt`), every relation of the verifier's main part
(`Pi1.Sound.Code.mainRelsE`: the tables' parts, the memory's and the bytecode's relations, the constraint relation)
holds on the honest stacks, but two: the bytecode tuple's relation (its slot `2`) and the constraint relation (the
constraint quotient's identity), which are stated by name. Given the evaluated `flushesAgree` and
`α` of four coordinates.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Core.Values

open LeanVM.Parameters Spec Spec.Pi1 Spec.Pi1.Prover Spec.KeccakVm Pi1.Sound.Code

theorem size_eqTableE : ∀ (r : List E) (acc : Array E),
    (r.foldl (fun acc x ↦ Array.ofFn (n := 2 * acc.size) fun k ↦
      if k.val < acc.size then acc.getD k.val 0 * (1 + x) else acc.getD (k.val - acc.size) 0 * x) acc).size =
      2 ^ r.length * acc.size
  | [], acc => by simp
  | x :: r, acc => by
    simp only [List.foldl_cons]
    rw [size_eqTableE r, Array.size_ofFn, List.length_cons, pow_succ]
    ring

/-- `eqTableE` of `4` points has size `16`. -/
theorem eqTableE_size (alphas : List E) (h : alphas.length = 4) : (eqTableE alphas).size = 16 := by
  unfold eqTableE
  rw [size_eqTableE, h]
  rfl

/-- If `flushesAgree`, every table passes `tableAgrees`. -/
theorem tableAgrees_of {t : Spec.KeccakVm.Table} (h : flushesAgree = true) (ht : t ∈ Spec.KeccakVm.tables) :
    tableAgrees t = true := by
  unfold flushesAgree at h
  exact List.all_eq_true.mp h t ht

section Main

variable (trace : Trace) (program : Spec.KeccakVm.Program) (c2 : C2Data) (alphas : List E) (beta gamma t : E)

/-- A table's chunk of the honest values at `t`. -/
def honestChunk (w : List E) (table : Spec.KeccakVm.Table) : List E :=
  tableChunk table (fun c ↦ (atArr trace.shape (c1Of trace) w table).getD c 0)
    fun tuple ↦ fingerprintAt tuple (eqTableE alphas) beta fun c ↦ (atArr trace.shape (c1Of trace) w table).getD c 0

/-- The tables' values are the honest chunks, table by table. -/
theorem tableValuesOf_eq (w : List E) :
    tableValuesOf trace.shape (c1Of trace) alphas beta w =
      Spec.KeccakVm.tables.flatMap (honestChunk trace alphas beta w) := rfl

/-- The bytecode tuple's relation (`mainRelsE`'s fifth after the tables'). -/
def tupleRel (w : List E) (vals : List E) : Relation E :=
  let weights := (UniStatement.eqKernel alphas).toList
  ⟨[term .bytecodeTuple (alphas ++ w.take trace.shape.logBytecode) 1],
    vals.getD 4 0 + beta + weights[2]! * vals.getD 3 0⟩

/-- **Every main relation at `t` holds** on the honest stacks, but the bytecode tuple's and the constraint
relation. -/
theorem mainRels_holds (hFA : flushesAgree = true) (hα : alphas.length = 4) :
    let w := digitsAt trace.shape t
    let weights := (UniStatement.eqKernel alphas).toList
    let vals := valuesAt trace (c1Of trace) (setupOf trace program) c2 alphas beta t
    let m := mainRelsE trace.shape (publicWords trace.publicInput) alphas weights beta gamma t w vals
    ∀ r ∈ m.relations, RelationHolds (hst trace program c2) r ∨
      r = tupleRel trace alphas beta w (seven trace program c2 alphas beta t) ∨
      r = constraintRelationE trace.shape m.parts (publicWords trace.publicInput) gamma t w
        ((seven trace program c2 alphas beta t).getD 6 0) := by
  intro w weights vals m
  have hw : weights = (eqTableE alphas).toList := by
    show (UniStatement.eqKernel alphas).toList = _
    rw [uniEqKernel_eq]
  have hsize := eqTableE_size alphas hα
  have hvals : vals = Spec.KeccakVm.tables.flatMap (honestChunk trace alphas beta w) ++
      seven trace program c2 alphas beta t := by
    show valuesAt _ _ _ _ _ _ _ = _
    rw [valuesAt_split, ← digitsAt_eq, tableValuesOf_eq]
  have hlen : ∀ table ∈ Spec.KeccakVm.tables, (honestChunk trace alphas beta w table).length = tableReadsE table :=
    fun table ht ↦ length_tableChunk (tableAgrees_of hFA ht) _ _
  have hlenT : (Spec.KeccakVm.tables.flatMap (honestChunk trace alphas beta w)).length =
      (Spec.KeccakVm.tables.map tableReadsE).sum := by
    rw [List.length_flatMap]
    exact congrArg List.sum (List.map_congr_left hlen)
  -- the tables' fold
  have hfold := foldReads_flatMap (mainTableStepE trace.shape.heights weights beta w) tableReadsE
    (honestChunk trace alphas beta w) Spec.KeccakVm.tables ((#[] : Array (TablePart E)), (#[] : Array (Relation E)))
    (seven trace program c2 alphas beta t) hlen
  have hinv := foldl_inv (fun acc : Array (TablePart E) × Array (Relation E) ↦
      ∀ r ∈ acc.2, RelationHolds (hst trace program c2) r)
    (fun s a ↦ mainTableStepE trace.shape.heights weights beta w s a (honestChunk trace alphas beta w a))
    Spec.KeccakVm.tables ((#[] : Array (TablePart E)), (#[] : Array (Relation E))) (by simp)
    (fun s table ht hs ↦ by
      intro r hr
      simp only [mainTableStepE, Array.mem_append] at hr
      rcases hr with hr | hr
      · exact hs r hr
      · rw [hw] at hr
        exact tablePart_holds (hst trace program c2) (tableAgrees_of hFA ht) _ (eqTableE alphas) hsize beta w
          _ (fun c ↦ table_value trace program c2 ht w c) r (List.mem_toArray.mp hr))
  have hdrop : vals.drop (Spec.KeccakVm.tables.map tableReadsE).sum = seven trace program c2 alphas beta t := by
    rw [hvals, ← hlenT, List.drop_left]
  intro r hr
  have hm : m = mainRelsE trace.shape (publicWords trace.publicInput) alphas weights beta gamma t w vals := rfl
  simp only [hm, mainRelsE] at hr ⊢
  rw [hdrop] at hr
  rw [hvals, hfold] at hr ⊢
  simp only [Array.mem_push] at hr
  rcases hr with ((((((hr | hr) | hr) | hr) | hr) | hr) | hr)
  · exact Or.inl (hinv r hr)
  · subst hr
    exact Or.inl (memoryFinal_holds trace program c2 alphas beta t)
  · subst hr
    exact Or.inl (address_holds trace program c2 alphas beta t)
  · subst hr
    exact Or.inl (memory_holds trace program c2 alphas beta t)
  · subst hr
    exact Or.inl (bytecodeFinal_holds trace program c2 alphas beta t)
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr hr)

end Main

end Pi1.Complete.Core.Values

end

/-- info: 'Pi1.Complete.Core.Values.mainRels_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Core.Values.mainRels_holds
