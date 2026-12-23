module

public import Pi2.Circuit.XSem
public import Pi2.Circuit.Nodes
public import Common.FieldLaws

/-!
# π2's compiler: the expansion keeps the graph's values

`Spec.Pi2.Compile.expand` (`compile::expand`) replays π1's recorded graph on the recorder (`record::Sym`: hash-consing,
constant folding, `x + 0`, `x · 1`, `x · 0`, `x + x`), each ring weight expanded into sums and products
(`ring_tower::weight_at` on symbols, `symWeightAt`). On every public input and stream, each original node's value is
its image's in the expanded graph (`expand_sound`), the recorder's nodes read only earlier ones.

The recorder's state is read through its nodes' values (`Val`): every operation returns a node whose value is the
operation's on its operands' (`symAdd_spec`, `symMul_spec`, …, `symWeightAt_spec`, against `Spec.Pi1.Tower.ringWeightE`),
and only appends nodes (`Ext`), so values already made stay.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Pi2.Compile

variable (iv P S : Spec.Bytes)

/-- A recorder node's value (the expanded graph's semantics). -/
def Val (r : Rec) (k : Nat) : Value := (valuesOf default r.nodes iv P S)[k]!

/-- **A consistent recorder**: its index names its nodes, and each node reads only earlier ones. -/
structure Good (r : Rec) : Prop where
  idx : ∀ n i, r.index.get? n = some i → i < r.nodes.size ∧ r.nodes[i]! = n
  wf : ∀ k < r.nodes.size, ∀ a ∈ operandsOf r.nodes[k]!, a < k

/-- `r'` appends nodes to `r`. -/
def Ext (r r' : Rec) : Prop := ∃ C : Array Spec.Pi1.Node, r'.nodes = r.nodes ++ C

theorem Ext.refl (r : Rec) : Ext r r := ⟨#[], by simp⟩

theorem Ext.trans {r r' r'' : Rec} (h1 : Ext r r') (h2 : Ext r' r'') : Ext r r'' := by
  obtain ⟨C1, h1⟩ := h1
  obtain ⟨C2, h2⟩ := h2
  exact ⟨C1 ++ C2, by rw [h2, h1, Array.append_assoc]⟩

theorem Ext.size_le {r r' : Rec} (h : Ext r r') : r.nodes.size ≤ r'.nodes.size := by
  obtain ⟨C, h⟩ := h
  rw [h, Array.size_append]; omega

theorem valuesOf_append (A C : Array Spec.Pi1.Node) {k : Nat} (hk : k < A.size) :
    (valuesOf default (A ++ C) iv P S)[k]! = (valuesOf default A iv P S)[k]! := by
  unfold valuesOf
  rw [← Array.foldl_toList, ← Array.foldl_toList, Array.toList_append, List.foldl_append,
    foldl_evalStep_keep _ _ _ _ _ _ (by rw [foldl_evalStep_size]; simpa using hk)]

/-- **Values stay** as nodes are appended. -/
theorem Val_ext {r r' : Rec} (h : Ext r r') {k : Nat} (hk : k < r.nodes.size) : Val iv P S r' k = Val iv P S r k := by
  obtain ⟨C, h⟩ := h
  unfold Val
  rw [h, valuesOf_append _ _ _ _ _ hk]

/-- A node's value: its evaluation on the values. -/
theorem Val_eval {r : Rec} (hg : Good r) {k : Nat} (hk : k < r.nodes.size) :
    Val iv P S r k = Id.run (r.nodes[k]!.evalWith Spec.keccakPerm default iv P S (valuesOf default r.nodes iv P S)) := by
  unfold Val
  rw [valuesOf_get _ _ _ _ _ hk (fun a ha ↦ by
    rw [nodeReads_default] at ha
    exact hg.wf k hk a (by rwa [getElem!_pos r.nodes k hk]))]
  rw [getElem!_pos r.nodes k hk]

/-- A node's evaluation reads only its operands' values. -/
theorem eval_ext {r r' : Rec} (h : Ext r r') (n : Spec.Pi1.Node) (hn : ∀ a ∈ operandsOf n, a < r.nodes.size) :
    (n.evalWith Spec.keccakPerm default iv P S (valuesOf default r'.nodes iv P S) : Id Value) =
      n.evalWith Spec.keccakPerm default iv P S (valuesOf default r.nodes iv P S) := by
  apply evalWith_congr
  intro a ha
  rw [nodeReads_default] at ha
  exact Val_ext iv P S h (hn a ha)

/-! ## `Sym::new` -/

theorem symNew_run (n : Spec.Pi1.Node) (r : Rec) : (symNew n).run r =
    match r.index.get? n with
    | some i => (i, r)
    | none => (r.nodes.size, ⟨r.nodes.push n, r.index.insert n r.nodes.size⟩) := by
  unfold symNew
  simp only [modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, StateT.run]
  split
  next _ _ h => rw [h]; rfl
  next _ h => rw [h]; rfl

/-- **`Sym::new`**: a node equal to `n`, appended if new. -/
theorem symNew_spec {r : Rec} (hg : Good r) (n : Spec.Pi1.Node) (hn : ∀ a ∈ operandsOf n, a < r.nodes.size) :
    Good ((symNew n).run r).2 ∧ Ext r ((symNew n).run r).2 ∧ ((symNew n).run r).1 < ((symNew n).run r).2.nodes.size ∧
      ((symNew n).run r).2.nodes[((symNew n).run r).1]! = n := by
  rw [symNew_run]
  split
  · rename_i i hi
    exact ⟨hg, Ext.refl r, (hg.idx n i hi).1, (hg.idx n i hi).2⟩
  · rename_i hnone
    refine ⟨⟨fun n' i h ↦ ?_, fun k hk a ha ↦ ?_⟩, ⟨#[n], by simp⟩, by simp, by simp⟩
    · simp only [Std.HashMap.get?_eq_getElem?, Std.HashMap.getElem?_insert, beq_iff_eq] at h
      split at h
      · rename_i he
        subst he
        simp only [Option.some.injEq] at h
        subst h
        simp
      · obtain ⟨h1, h2⟩ := hg.idx n' i (by simpa using h)
        refine ⟨by simp; omega, ?_⟩
        rw [getElem!_pos _ i (by simp; omega), Array.getElem_push_lt h1, ← getElem!_pos r.nodes i h1, h2]
    · simp only [Array.size_push] at hk
      by_cases hk' : k < r.nodes.size
      · rw [getElem!_pos _ k (by simp; omega), Array.getElem_push_lt hk', ← getElem!_pos r.nodes k hk'] at ha
        exact hg.wf k hk' a ha
      · have : k = r.nodes.size := by omega
        subst this
        rw [getElem!_pos _ _ (by simp), Array.getElem_push_eq] at ha
        exact hn a ha

/-! ## Values of operations -/

/-- Node `i` of `r` holds the element `x`. -/
def ValE (r : Rec) (i : Nat) (x : E) : Prop := i < r.nodes.size ∧ Val iv P S r i = .elem x

theorem ValE.ext {r r' : Rec} (h : Ext r r') {i : Nat} {x : E} (hv : ValE iv P S r i x) : ValE iv P S r' i x :=
  ⟨lt_of_lt_of_le hv.1 h.size_le, by rw [Val_ext iv P S h hv.1]; exact hv.2⟩

/-- **An operation's result**: from a consistent recorder, a consistent recorder appending to it, whose node of the
result holds `x`. -/
def Res (m : RM Nat) (r : Rec) (x : E) : Prop :=
  Good (m.run r).2 ∧ Ext r (m.run r).2 ∧ ValE iv P S (m.run r).2 (m.run r).1 x

theorem Res.congr {m m' : RM Nat} {r : Rec} {x : E} (h : m.run r = m'.run r) (h' : Res iv P S m' r x) :
    Res iv P S m r x := by
  unfold Res; rw [h]; exact h'

theorem Res.pure {r : Rec} (hg : Good r) {i : Nat} {x : E} (h : ValE iv P S r i x) :
    Res iv P S (Pure.pure i) r x := ⟨hg, Ext.refl r, h⟩

/-- A new element node holds its evaluation. -/
theorem symNew_res {r : Rec} (hg : Good r) (n : Spec.Pi1.Node) (hn : ∀ a ∈ operandsOf n, a < r.nodes.size) {x : E}
    (hx : Id.run (n.evalWith Spec.keccakPerm default iv P S (valuesOf default r.nodes iv P S)) = .elem x) :
    Res iv P S (symNew n) r x := by
  obtain ⟨hg', hext, hlt, hnode⟩ := symNew_spec hg n hn
  refine ⟨hg', hext, hlt, ?_⟩
  rw [Val_eval iv P S hg' hlt, hnode, eval_ext iv P S hext n hn, hx]

theorem symConst_res {r : Rec} (hg : Good r) (x : E) : Res iv P S (symConst x) r x :=
  symNew_res iv P S hg _ (by simp [operandsOf]) rfl

theorem symValue_run (i : Nat) (r : Rec) : (symValue i).run r = (constOf (r.nodes.getD i default), r) := rfl

theorem constOf_val {r : Rec} (hg : Good r) {i : Nat} (hi : i < r.nodes.size) {y : E}
    (h : constOf (r.nodes.getD i default) = some y) : Val iv P S r i = .elem y := by
  rw [Val_eval iv P S hg hi]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [getElem!_pos r.nodes i hi]
  revert h
  cases r.nodes[i] <;> simp [constOf, Node.evalWith, eNew]

theorem elem_inj {x y : E} (h : (Value.elem x) = .elem y) : x = y := by cases h; rfl

theorem two_eq_zero_E (x : E) : x + x = 0 := CharTwo.add_self_eq_zero x

/-- **`Sym + Sym`.** -/
theorem symAdd_res {r : Rec} (hg : Good r) {a b : Nat} {x y : E} (ha : ValE iv P S r a x) (hb : ValE iv P S r b y) :
    Res iv P S (symAdd a b) r (x + y) := by
  have hnew : Res iv P S (symNew (.add (min a b) (max a b))) r (x + y) := by
    have := ha.1; have := hb.1
    refine symNew_res iv P S hg _ (by simp [operandsOf]; omega) ?_
    show Value.elem (_ + _) = _
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; rw [show (valuesOf default r.nodes iv P S)[a]! = Val iv P S r a from rfl,
        show (valuesOf default r.nodes iv P S)[b]! = Val iv P S r b from rfl, ha.2, hb.2]; rfl
    · rw [min_eq_right h, max_eq_left h]; rw [show (valuesOf default r.nodes iv P S)[a]! = Val iv P S r a from rfl,
        show (valuesOf default r.nodes iv P S)[b]! = Val iv P S r b from rfl, ha.2, hb.2]
      show Value.elem (y + x) = _; rw [add_comm]
  have hsame : a = b → x = y := fun h ↦ by subst h; exact elem_inj (ha.2.symm.trans hb.2)
  have hca : ∀ cx, constOf (r.nodes.getD a default) = some cx → cx = x := fun cx h ↦
    elem_inj ((constOf_val iv P S hg ha.1 h).symm.trans ha.2)
  have hcb : ∀ cy, constOf (r.nodes.getD b default) = some cy → cy = y := fun cy h ↦
    elem_inj ((constOf_val iv P S hg hb.1 h).symm.trans hb.2)
  have hrun : (symAdd a b).run r = (match constOf (r.nodes.getD a default), constOf (r.nodes.getD b default) with
      | some x, some y => symConst (x + y)
      | some x, _ => if x = 0 then pure b else if a = b then symConst 0 else symNew (.add (min a b) (max a b))
      | _, some y => if y = 0 then pure a else if a = b then symConst 0 else symNew (.add (min a b) (max a b))
      | none, none => if a = b then symConst 0 else symNew (.add (min a b) (max a b))).run r := rfl
  apply Res.congr iv P S hrun
  have hz : a = b → Res iv P S (symConst 0) r (x + y) := fun h ↦ by
    rw [hsame h, two_eq_zero_E]; exact symConst_res iv P S hg 0
  cases hA : constOf (r.nodes.getD a default) <;> cases hB : constOf (r.nodes.getD b default) <;> simp only
  · split
    · exact hz (by assumption)
    · exact hnew
  · rename_i cy
    split
    · rename_i h0; rw [← hcb cy hB, h0, add_zero]; exact Res.pure iv P S hg ha
    · split
      · exact hz (by assumption)
      · exact hnew
  · rename_i cx
    split
    · rename_i h0; rw [← hca cx hA, h0, zero_add]; exact Res.pure iv P S hg hb
    · split
      · exact hz (by assumption)
      · exact hnew
  · rename_i cx cy
    rw [← hca cx hA, ← hcb cy hB]
    exact symConst_res iv P S hg _

theorem Res.bind {m : RM Nat} {f : Nat → RM Nat} {r : Rec} {x y : E} (hm : Res iv P S m r x)
    (hf : ∀ r' i, Good r' → Ext r r' → ValE iv P S r' i x → Res iv P S (f i) r' y) : Res iv P S (m >>= f) r y := by
  have e : (m >>= f).run r = (f (m.run r).1).run (m.run r).2 := rfl
  obtain ⟨hg, hext, hv⟩ := hm
  obtain ⟨hg', hext', hv'⟩ := hf _ _ hg hext hv
  unfold Res
  rw [e]
  exact ⟨hg', hext.trans hext', hv'⟩

/-- **`Sym · Sym`.** -/
theorem symMul_res {r : Rec} (hg : Good r) {a b : Nat} {x y : E} (ha : ValE iv P S r a x) (hb : ValE iv P S r b y) :
    Res iv P S (symMul a b) r (x * y) := by
  have hnew : Res iv P S (symNew (.mul (min a b) (max a b))) r (x * y) := by
    have := ha.1; have := hb.1
    refine symNew_res iv P S hg _ (by simp [operandsOf]; omega) ?_
    show Value.elem (_ * _) = _
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_right h]; rw [show (valuesOf default r.nodes iv P S)[a]! = Val iv P S r a from rfl,
        show (valuesOf default r.nodes iv P S)[b]! = Val iv P S r b from rfl, ha.2, hb.2]; rfl
    · rw [min_eq_right h, max_eq_left h]; rw [show (valuesOf default r.nodes iv P S)[a]! = Val iv P S r a from rfl,
        show (valuesOf default r.nodes iv P S)[b]! = Val iv P S r b from rfl, ha.2, hb.2]
      show Value.elem (y * x) = _; rw [mul_comm]
  have hca : ∀ cx, constOf (r.nodes.getD a default) = some cx → cx = x := fun cx h ↦
    elem_inj ((constOf_val iv P S hg ha.1 h).symm.trans ha.2)
  have hcb : ∀ cy, constOf (r.nodes.getD b default) = some cy → cy = y := fun cy h ↦
    elem_inj ((constOf_val iv P S hg hb.1 h).symm.trans hb.2)
  have hrun : (symMul a b).run r = (match constOf (r.nodes.getD a default), constOf (r.nodes.getD b default) with
      | some x, some y => symConst (x * y)
      | _, _ =>
        if constOf (r.nodes.getD a default) = some 0 ∨ constOf (r.nodes.getD b default) = some 0 then symConst 0
        else if constOf (r.nodes.getD a default) = some 1 then pure b
        else if constOf (r.nodes.getD b default) = some 1 then pure a
        else symNew (.mul (min a b) (max a b))).run r := rfl
  apply Res.congr iv P S hrun
  have hrest : ∀ ox oy : Option E, (∀ cx, ox = some cx → cx = x) → (∀ cy, oy = some cy → cy = y) →
      Res iv P S (if ox = some 0 ∨ oy = some 0 then symConst 0 else if ox = some 1 then pure b
        else if oy = some 1 then pure a else symNew (.mul (min a b) (max a b))) r (x * y) := by
    intro ox oy hox hoy
    split
    · rename_i h0
      have : x * y = 0 := by
        rcases h0 with h0 | h0
        · rw [← hox 0 h0, zero_mul]
        · rw [← hoy 0 h0, mul_zero]
      rw [this]; exact symConst_res iv P S hg 0
    · split
      · rename_i h1; rw [← hox 1 h1, one_mul]; exact Res.pure iv P S hg hb
      · split
        · rename_i h1; rw [← hoy 1 h1, mul_one]; exact Res.pure iv P S hg ha
        · exact hnew
  generalize hA : constOf (r.nodes.getD a default) = ox at hrun hca
  generalize hB : constOf (r.nodes.getD b default) = oy at hrun hcb
  cases ox <;> cases oy
  · exact hrest _ _ hca hcb
  · exact hrest _ _ hca hcb
  · exact hrest _ _ hca hcb
  · rename_i cx cy
    simp only
    rw [← hca cx rfl, ← hcb cy rfl]
    exact symConst_res iv P S hg _

theorem eBits_min (x : E) (shift width : Nat) : eBits x shift (min width 255) = eBits x shift width := by
  unfold eBits
  by_cases h : width ≤ 255
  · rw [min_eq_left h]
  · rw [min_eq_right (by omega), ite_eq_left (by omega : (255 : Nat) ≥ 64), ite_eq_left (by omega : width ≥ 64)]

/-- **`Sym::bits`.** -/
theorem symBits_res {r : Rec} (hg : Good r) {v : Nat} {x : E} (hv : ValE iv P S r v x) (shift width : Nat) :
    Res iv P S (symBits v shift width) r (eBits x shift width) := by
  have hrun : (symBits v shift width).run r = (match constOf (r.nodes.getD v default) with
      | some x => symConst (eBits x shift width)
      | none => symNew (.bits v shift (min width 255))).run r := rfl
  apply Res.congr iv P S hrun
  cases hA : constOf (r.nodes.getD v default) with
  | some cx =>
    simp only
    rw [← elem_inj ((constOf_val iv P S hg hv.1 hA).symm.trans hv.2)]
    exact symConst_res iv P S hg _
  | none =>
    simp only
    have := hv.1
    refine symNew_res iv P S hg _ (by simp [operandsOf]; omega) ?_
    show Value.elem (eBits ((valuesOf default r.nodes iv P S)[v]!).toE shift (min width 255)) = _
    rw [show (valuesOf default r.nodes iv P S)[v]! = Val iv P S r v from rfl, hv.2, eBits_min]
    rfl

/-- **Repeated squaring** (`Spec.Pi1.Tower.frob`). -/
theorem symFrobenius_res : ∀ (t : Nat) {r : Rec}, Good r → ∀ {i : Nat} {x : E}, ValE iv P S r i x →
    Res iv P S (symFrobenius i t) r (Tower.frob x t) := by
  intro t
  induction t with
  | zero => intro r hg i x hv; exact Res.pure iv P S hg hv
  | succ t ih =>
    intro r hg i x hv
    exact Res.bind iv P S (symMul_res iv P S hg hv hv) fun r' j hg' _ hj ↦ ih hg' hj

end Pi2.Circuit

end
