-- New here: two traces bound to one bus message, of one shape, have the same degenerate β's.
module

public import Pi1.Complete.Bad.Bus.Unique.Words
public import Pi1.Complete.Core.Rel.Values.Tuple

/-!
# One trace a bus message, at a shape

Two traces bound to one bus message (`Bound`) have the same row counts (the message's bytes `32 … 56`,
`countsBytes_inj`) and, if their memory and bytecode sizes agree, the same shape; then the same `C1` root and recorded
commitment calls give the same `C1` words (`commit_unique`), hence the same tables, memory and bytecode final counts
(`column_eq_of_words`), hence the same degenerate `β`s (**`treeUnique_keyed`**), unless some edge is a binding
collision.

The memory's and the bytecode's sizes are not in the message (its seed binds them only through a hash), and the
degenerate `β`s depend on them, so the statement is keyed (**`TreeUniqueKeyed`**, `treeUniqueKeyed`): the two traces'
memory and bytecode sizes equal, `C1`'s shape valid, the sizes of at most `31` variables (as at the deployed shapes;
`BoundAt` names the deployment's sizes).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace Pi1.Complete.Bad

open Common LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol
open Spec.Pi1 Spec.Pi1.Prover Security.Pi1 LeanPcs LeanPcs.Complete Pi1.Complete.Glue

/-! ## The row counts -/

theorem integerBytes_inj {v w : ℕ} (hv : v < 2 ^ 32) (hw : w < 2 ^ 32) (h : integerBytes v 4 = integerBytes w 4) :
    v = w := by
  have h1 := beWord_integerBytes hv
  rw [h, beWord_integerBytes hw] at h1
  have := congrArg UInt64.toNat h1
  simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this.symm

/-- **Row counts below `2^32` are read back from their bytes.** -/
theorem countsBytes_inj : ∀ {a b : List ℕ}, a.length = b.length → (∀ v ∈ a, v < 2 ^ 32) →
    (∀ v ∈ b, v < 2 ^ 32) →
    countsBytes a = countsBytes b → a = b
  | [], [], _, _, _, _ => rfl
  | v :: a, w :: b, hl, ha, hb, h => by
    simp only [countsBytes, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [length_integerBytes, length_integerBytes])
    rw [integerBytes_inj (ha v List.mem_cons_self) (hb w List.mem_cons_self) h1,
      countsBytes_inj (by simpa using hl) (fun x hx ↦ ha x (List.mem_cons_of_mem _ hx))
        (fun x hx ↦ hb x (List.mem_cons_of_mem _ hx)) h2]

/-- A valid shape's row counts are below `2^32`. -/
theorem rows_lt {S : Spec.Pi1.Shape} (hv : S.validate = true) : ∀ v ∈ S.tableRows, v < 2 ^ 32 := by
  intro v hv'
  simp only [Spec.Pi1.Shape.validate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  have h31 := hv.1.2 (Spec.Pi1.log2Ceil v) (List.mem_map.mpr ⟨v, hv', rfl⟩)
  have := Pi1.Complete.Core.HeapProof.log2Ceil_spec v
  have : 2 ^ Spec.Pi1.log2Ceil v ≤ 2 ^ 31 := Nat.pow_le_pow_right (by norm_num) h31
  omega

theorem length_rows {S : Spec.Pi1.Shape} (hv : S.validate = true) : S.tableRows.length = Spec.KeccakVm.nTables := by
  simp only [Spec.Pi1.Shape.validate, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
  exact hv.1.1.1

theorem heights_le {S : Spec.Pi1.Shape} (hv : S.validate = true) (t : ℕ) : S.heights.getD t 0 ≤ 31 := by
  simp only [Spec.Pi1.Shape.validate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hv
  rw [List.getD_eq_getElem?_getD]
  rcases h : S.heights[t]? with _ | x
  · simp
  · exact hv.1.2 x (List.mem_of_getElem? h)

/-! ## `C1`'s columns -/

theorem opcode_tables {t : ℕ} (ht : t < Spec.KeccakVm.nTables) :
    (Spec.KeccakVm.tables.getD t default).opcode = t := by
  unfold Spec.KeccakVm.nTables at ht
  interval_cases t <;> rfl

theorem mem_tables {t : ℕ} (ht : t < Spec.KeccakVm.nTables) :
    Spec.KeccakVm.tables.getD t default ∈ Spec.KeccakVm.tables := by
  rw [List.getD_eq_getElem _ _ (by unfold Spec.KeccakVm.nTables at ht; exact ht)]
  exact List.getElem_mem _

theorem table_mem_c1 (S : Spec.Pi1.Shape) {t c : ℕ} (ht : t < Spec.KeccakVm.nTables)
    (hc : c < (Spec.KeccakVm.tables.getD t default).width) :
    (Column.table t c, S.heights.getD t 0, false) ∈ c1Columns S := by
  unfold c1Columns
  refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨_, mem_tables ht, List.mem_append_left _ (List.mem_map.mpr ⟨c, List.mem_range.mpr hc, ?_⟩)⟩)))
  rw [opcode_tables ht]

theorem memory_mem_c1 (S : Spec.Pi1.Shape) {k : ℕ} (hk : k < 4) :
    (Column.memory k, S.logMemory, false) ∈ c1Columns S := by
  unfold c1Columns
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩))

theorem bytecodeFinal_mem_c1 (S : Spec.Pi1.Shape) :
    (Column.bytecodeFinal, S.logBytecode, false) ∈ c1Columns S := by
  unfold c1Columns
  exact List.mem_append_right _ (List.mem_singleton_self _)

theorem array_ext_getD {α : Type} (d : α) {a b : Array α} (hs : a.size = b.size)
    (h : ∀ i < a.size, a.getD i d = b.getD i d) : a = b := by
  refine Array.ext hs fun i h1 h2 ↦ ?_
  have := h i h1
  simpa [Array.getD_eq_getD_getElem?, h1, h2] using this

/-- **`C1`'s words determine the trace's data**: two well-shaped traces of one shape (memory and bytecode of at most
`31` variables) with the same `C1` words have the same tables, memory and bytecode final counts. -/
theorem c1Words_determine {T T' : Trace} (hs : T.shape = T'.shape) (hT : Sized T) (hT' : Sized T')
    (h31 : T.shape.logMemory ≤ 31 ∧ T.shape.logBytecode ≤ 31)
    (hw : (c1Words T (qflockOf T)).toArray = (c1Words T' (qflockOf T')).toArray) :
    T.tables = T'.tables ∧ T.memory = T'.memory ∧ T.bytecodeFinal = T'.bytecodeFinal := by
  obtain ⟨hv, hts, htw, htc, ⟨hms, hmc⟩, hbs⟩ := hT
  obtain ⟨-, hts', htw', htc', ⟨hms', hmc'⟩, hbs'⟩ := hT'
  refine ⟨array_ext_getD #[] (by rw [hts, hts']) fun t ht ↦ ?_, array_ext_getD #[] (by rw [hms, hms'])
    fun k hk ↦ ?_, ?_⟩
  · rw [hts] at ht
    refine array_ext_getD #[] (by rw [htw t ht, htw' t ht]) fun c hc ↦ ?_
    rw [htw t ht] at hc
    exact column_eq_of_words hs _ _ hw (table_mem_c1 T.shape ht hc) (heights_le hv t) (htc t ht c hc)
      (by rw [htc' t ht c hc, hs]) rfl rfl
  · rw [hms] at hk
    exact column_eq_of_words hs _ _ hw (memory_mem_c1 T.shape hk) h31.1 (hmc k hk) (by rw [hmc' k hk, hs]) rfl rfl
  · exact column_eq_of_words hs _ _ hw (bytecodeFinal_mem_c1 T.shape) h31.2 hbs (by rw [hbs', hs]) rfl rfl

/-- **The degenerate `β`s depend on the trace's data only.** -/
theorem betaPairs_congr {T T' : Trace} (program : Spec.KeccakVm.Program) (hs : T.shape = T'.shape)
    (ht : T.tables = T'.tables) (hm : T.memory = T'.memory) (hb : T.bytecodeFinal = T'.bytecodeFinal) :
    betaPairs T program = betaPairs T' program := by
  obtain ⟨s, t, m, b, p⟩ := T
  obtain ⟨s', t', m', b', p'⟩ := T'
  simp only at hs ht hm hb
  subst hs ht hm hb
  rfl

/-! ## One trace a bus message -/

/-- **Two traces bound to one bus message, of one memory and bytecode size, have the same degenerate `β`s**, unless
some edge is a binding collision; `C1`'s shape valid, the sizes of at most `31` variables. -/
theorem treeUnique_keyed (E : PermutationEdges KeccakState) (msg : Spec.Bytes) (T T' : Trace)
    (program : Spec.KeccakVm.Program) (hB : Bound E msg T) (hB' : Bound E msg T')
    (hlm : T.shape.logMemory = T'.shape.logMemory) (hlb : T.shape.logBytecode = T'.shape.logBytecode)
    (hc1 : (c1Shape T.shape).Valid) (h31 : T.shape.logMemory ≤ 31 ∧ T.shape.logBytecode ≤ 31) :
    SomeBad BindColl E ∨ betaPairs T program = betaPairs T' program := by
  obtain ⟨Ts, Tt, Tm, Tb, Tp⟩ := T
  obtain ⟨Ts', Tt', Tm', Tb', Tp'⟩ := T'
  obtain ⟨hT, hcnt, hrec, c, hc, hroot⟩ := hB
  obtain ⟨hT', hcnt', hrec', c', hc', hroot'⟩ := hB'
  simp only at hlm hlb hc1 h31 hcnt hcnt'
  have hrows : Ts.tableRows = Ts'.tableRows :=
    countsBytes_inj (by rw [length_rows hT.1, length_rows hT'.1]) (rows_lt hT.1) (rows_lt hT'.1)
      (hcnt.trans hcnt'.symm)
  have hs : Ts = Ts' := by
    obtain ⟨lm, lb, r⟩ := Ts
    obtain ⟨lm', lb', r'⟩ := Ts'
    simp only at hlm hlb hrows
    subst hlm hlb hrows
    rfl
  have hr : c.commitment.root = c'.commitment.root :=
    digestBytes_inj (hroot.trans hroot'.symm)
  subst hs
  rcases commit_unique hc1 _ _ (fun z hz ↦ by
      rcases List.mem_append.mp hz with hz | hz
      · exact hrec z hz
      · exact hrec' z hz) hc hc' hr with hb | hw
  · exact Or.inl hb
  · right
    obtain ⟨h1, h2, h3⟩ := c1Words_determine (T := ⟨Ts, Tt, Tm, Tb, Tp⟩)
      (T' := ⟨Ts, Tt', Tm', Tb', Tp'⟩) rfl hT hT'
      h31 (congrArg Vector.toArray hw)
    exact betaPairs_congr program rfl h1 h2 h3

/-- **One trace a bus message, at given sizes**: two traces bound to one message, their memory and bytecode sizes
equal, `C1`'s shape valid and the sizes of at most `31` variables. -/
def TreeUniqueKeyed : Prop :=
  ∀ (E : PermutationEdges KeccakState) (msg : Spec.Bytes) (T T' : Trace) (program : Spec.KeccakVm.Program),
    Bound E msg T → Bound E msg T' → T.shape.logMemory = T'.shape.logMemory →
      T.shape.logBytecode = T'.shape.logBytecode → (c1Shape T.shape).Valid →
        T.shape.logMemory ≤ 31 ∧ T.shape.logBytecode ≤ 31 →
          SomeBad BindColl E ∨ betaPairs T program = betaPairs T' program

/-- `TreeUniqueKeyed` holds: two traces bound to one message at equal sizes (at most `31` variables, valid shape) have
  the same `betaPairs`, unless `BindColl` is bad on the edges. -/
theorem treeUniqueKeyed : TreeUniqueKeyed := treeUnique_keyed

end Pi1.Complete.Bad

end

/-- info: 'Pi1.Complete.Bad.treeUnique_keyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeUnique_keyed

/-- info: 'Pi1.Complete.Bad.treeUniqueKeyed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi1.Complete.Bad.treeUniqueKeyed
