module

public import Pi2.Circuit.XSem
public import Pi1.Graph.Basic
public import Pi2.Circuit.Nodes
public import Common.FieldLaws

/-!
# π2's compiler: the expansion keeps the graph's values

`Spec.Pi2.Compile.expand` (`compile::expand`) replays π1's recorded graph on the recorder (`record::Sym`: hash-consing,
constant folding, `x + 0`, `x · 1`, `x · 0`, `x + x`), each ring weight expanded into sums and products
(`ring_tower::weight_at` on symbols, `symWeightAt`). On every public input and stream, each original node's value is
its image's in the expanded graph (`expand_sound`), the recorder's nodes read only earlier ones.

The recorder's state is read through its nodes' values (`Val`): every operation returns a node whose value is the
operation's on its operands' (`symAdd_res`, `symMul_res`, …, `symWeightAt_res`, against `Spec.Pi1.Tower.ringWeightE`),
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
    rw [show (valuesOf default r.nodes iv P S)[v]! = Val iv P S r v from rfl, hv.2, Pi1.Graph.eBits_min]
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

/-! ## Programs on the recorder -/

/-- `m` run on `r` satisfies `Q`. -/
def Spec' {α : Type} (m : RM α) (r : Rec) (Q : α → Rec → Prop) : Prop := Q (m.run r).1 (m.run r).2

theorem Spec'.bind {α β : Type} {m : RM α} {f : α → RM β} {r : Rec} {Q : β → Rec → Prop}
    (h : Spec' m r fun a r' ↦ Spec' (f a) r' Q) : Spec' (m >>= f) r Q := h

theorem Spec'.pure {α : Type} {a : α} {r : Rec} {Q : α → Rec → Prop} (h : Q a r) : Spec' (Pure.pure a) r Q := h

theorem Spec'.mono {α : Type} {m : RM α} {r : Rec} {Q Q' : α → Rec → Prop} (h : Spec' m r Q)
    (hQ : ∀ a r', Q a r' → Q' a r') : Spec' m r Q' := hQ _ _ h

theorem Spec'.of_res {m : RM Nat} {r : Rec} {x : E} (h : Res iv P S m r x) :
    Spec' m r fun i r' ↦ Good r' ∧ Ext r r' ∧ ValE iv P S r' i x := h

/-- **A loop over a list**, by an invariant indexed by the elements done. -/
theorem Spec'.forList {α β : Type} (l : List α) (f : α → β → RM (ForInStep β)) (I : Nat → β → Rec → Prop)
    (hstep : ∀ i (hi : i < l.length) b r, I i b r → Spec' (f l[i] b) r fun s r' ↦ ∃ b', s = .yield b' ∧ I (i + 1) b' r')
    (b : β) (r : Rec) (h0 : I 0 b r) : Spec' (ForIn.forIn l b f) r fun b' r' ↦ I l.length b' r' := by
  have key : ∀ (rest : List α) (off : Nat) (hoff : off + rest.length = l.length), (∀ i (hi : i < rest.length),
      rest[i] = l[off + i]'(by omega)) → ∀ b r, I off b r →
        Spec' (ForIn.forIn rest b f) r fun b' r' ↦ I l.length b' r' := by
    intro rest
    induction rest with
    | nil => intro off hoff _ b r h; simp only [List.length_nil, Nat.add_zero] at hoff; subst hoff; exact h
    | cons a as ih =>
      intro off hoff hget b r h
      rw [List.forIn_cons]
      apply Spec'.bind
      have ha : a = l[off]'(by simp at hoff; omega) := by have := hget 0 (by simp); simpa using this
      have hs := hstep off (by simp at hoff; omega) b r h
      rw [← ha] at hs
      refine Spec'.mono hs fun s r' ⟨b', hs', hI⟩ ↦ ?_
      subst hs'
      exact ih (off + 1) (by simp at hoff; omega) (fun i hi ↦ by
        have := hget (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this; rw [this]; congr 1; omega) b' r' hI
  exact key l 0 (by simp) (fun i hi ↦ by simp) b r h0

/-! ## Lists of nodes holding lists of elements -/

/-- Nodes `ix` hold the elements `xs`. -/
def ListE (r : Rec) (ix : List Nat) (xs : List E) : Prop :=
  ix.length = xs.length ∧ ∀ k < ix.length, ValE iv P S r (ix.getD k 0) (xs.getD k 0)

theorem ListE.ext {r r' : Rec} (h : Ext r r') {ix : List Nat} {xs : List E} (hl : ListE iv P S r ix xs) :
    ListE iv P S r' ix xs := ⟨hl.1, fun k hk ↦ (hl.2 k hk).ext iv P S h⟩

theorem ListE.get {r : Rec} {ix : List Nat} {xs : List E} (hl : ListE iv P S r ix xs) {k : Nat} (hk : k < ix.length) :
    ValE iv P S r ix[k] (xs[k]'(by rw [← hl.1]; exact hk)) := by
  have := hl.2 k hk
  rwa [List.getD_eq_getElem _ _ hk, List.getD_eq_getElem _ _ (by rw [← hl.1]; exact hk)] at this

theorem ListE.nil (r : Rec) : ListE iv P S r [] [] := ⟨rfl, fun k hk ↦ by simp at hk⟩

theorem ListE.cons {r : Rec} {i : Nat} {x : E} {ix : List Nat} {xs : List E} (h1 : ValE iv P S r i x)
    (h2 : ListE iv P S r ix xs) : ListE iv P S r (i :: ix) (x :: xs) := by
  refine ⟨by simp [h2.1], fun k hk ↦ ?_⟩
  cases k with
  | zero => simpa using h1
  | succ k => simpa using h2.2 k (by simpa using hk)

theorem ListE.zip {r : Rec} {ia ib : List Nat} {xa xb : List E} (ha : ListE iv P S r ia xa)
    (hb : ListE iv P S r ib xb) {k : Nat} (hk : k < (ia.zip ib).length) :
    ValE iv P S r (ia.zip ib)[k].1 ((xa.zip xb)[k]'(by simp only [List.length_zip, lt_min_iff] at hk ⊢; rw [← ha.1, ← hb.1]; omega)).1 ∧
      ValE iv P S r (ia.zip ib)[k].2 ((xa.zip xb)[k]'(by simp only [List.length_zip, lt_min_iff] at hk ⊢; rw [← ha.1, ← hb.1]; omega)).2 := by
  simp only [List.getElem_zip]
  simp only [List.length_zip] at hk
  exact ⟨ha.get iv P S (by omega), hb.get iv P S (by omega)⟩

/-- `List.mapM` of squarings. -/
theorem mapM_sq_spec : ∀ (ix : List Nat) (xs : List E) (r : Rec), Good r → ListE iv P S r ix xs →
    Spec' (ix.mapM fun c ↦ symMul c c) r fun ix' r' ↦ Good r' ∧ Ext r r' ∧ ListE iv P S r' ix' (xs.map fun c ↦ c * c)
  | [], [], r, hg, _ => Spec'.pure ⟨hg, Ext.refl r, ListE.nil iv P S r⟩
  | [], _ :: _, _, _, hl => absurd hl.1 (by simp)
  | _ :: _, [], _, _, hl => absurd hl.1 (by simp)
  | i :: ix, x :: xs, r, hg, hl => by
    rw [List.mapM_cons]
    have hi : ValE iv P S r i x := by simpa using hl.2 0 (by simp)
    have hrest : ListE iv P S r ix xs := ⟨by simpa using hl.1, fun k hk ↦ by simpa using hl.2 (k + 1) (by simp; omega)⟩
    apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symMul_res iv P S hg hi hi)) fun j r1 ⟨hg1, he1, hj⟩ ↦ ?_
    apply Spec'.bind
    refine Spec'.mono (mapM_sq_spec ix xs r1 hg1 (hrest.ext iv P S he1)) fun l r2 ⟨hg2, he2, hl2⟩ ↦ ?_
    exact Spec'.pure ⟨hg2, he1.trans he2, ListE.cons iv P S (hj.ext iv P S he2) hl2⟩

/-! ## The ring weight on symbols -/

/-- `ringWeightE`'s first phase, a step: the chain squared after the first, the twisted product appended. -/
def phase1 (xo : List E) : List E × Array E → Nat → List E × Array E := fun x k ↦
  match x with
  | (chain, g) =>
    let chain := if k > 0 then chain.map fun c ↦ c * c else chain
    (chain, g.push ((chain.zip xo).foldl (fun acc x ↦ match x with | (c, a) => acc * (a + c)) 1))

/-- `ringWeightE`'s second phase, an inner step. -/
def inner2 (step : Nat) : E × Array E → Nat → E × Array E := fun x kk ↦
  match x with
  | (power, g) =>
    let k := kk * (2 * step)
    let power := if k > 0 then Tower.frob power (2 * step) else power
    (power, g.set! k (g.getD k 0 + power * g.getD (k + step) 0))

/-- `ringWeightE`'s second phase, a stage. -/
def phase2 (xm : List E) : Array E → Nat → Array E := fun g j ↦
  (List.foldl (inner2 (2 ^ j)) (xm.getD j 0, g) (List.range (Tower.kBits / (2 * 2 ^ j)))).2

theorem ringWeightE_eq (xp xo xm : List E) : Tower.ringWeightE xp xo xm =
    ((List.range Tower.stages).foldl (phase2 xm) ((List.range Tower.kBits).foldl (phase1 xo) (xp, #[])).2).getD 0 0 :=
  rfl

theorem forIn_range_eq {β : Type} (n : Nat) (b : β) (f : Nat → β → RM (ForInStep β)) :
    ForIn.forIn [:n] b f = ForIn.forIn (List.range n) b f := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', List.range_eq_range']
  simp [Std.Legacy.Range.size]

theorem ListE.append1 {r : Rec} {ix : List Nat} {xs : List E} {i : Nat} {x : E} (h : ListE iv P S r ix xs)
    (hi : ValE iv P S r i x) : ListE iv P S r (ix ++ [i]) (xs ++ [x]) := by
  refine ⟨by simp [h.1], fun k hk ↦ ?_⟩
  simp only [List.length_append, List.length_singleton] at hk
  by_cases hk' : k < ix.length
  · rw [List.getD_append _ _ _ _ hk', List.getD_append _ _ _ _ (by rw [← h.1]; exact hk')]
    exact h.2 k hk'
  · have : k = ix.length := by omega
    subst this
    rw [List.getD_append_right _ _ _ _ le_rfl, List.getD_append_right _ _ _ _ (by rw [h.1]), h.1]
    simpa using hi

theorem ListE.set {r : Rec} {ix : List Nat} {xs : List E} {k i : Nat} {x : E} (h : ListE iv P S r ix xs)
    (hi : ValE iv P S r i x) : ListE iv P S r (ix.set k i) (xs.set k x) := by
  refine ⟨by simp [h.1], fun j hj ↦ ?_⟩
  simp only [List.length_set] at hj
  rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ (by simp only [List.length_set]; rw [← h.1]; exact hj),
    List.getElem_set, List.getElem_set]
  split
  · exact hi
  · have := h.2 j hj
    rwa [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (by rw [← h.1]; exact hj)] at this

theorem inner2_size (step : Nat) (x : E × Array E) (kk : Nat) : (inner2 step x kk).2.size = x.2.size := by
  obtain ⟨p, g⟩ := x
  simp [inner2]

theorem foldl_inner2_size (step : Nat) (l : List Nat) (x : E × Array E) :
    (l.foldl (inner2 step) x).2.size = x.2.size := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, inner2_size]

theorem phase2_size (xm : List E) (l : List Nat) (g : Array E) : (l.foldl (phase2 xm) g).size = g.size := by
  induction l generalizing g with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih]; unfold phase2; rw [foldl_inner2_size]

/-- An array's `getD` is its list's. -/
theorem arr_getD_toList {α : Type} (g : Array α) (i : Nat) (d : α) : g.getD i d = g.toList.getD i d := by
  simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]

theorem phase1_size (xo : List E) (xp : List E) (i : Nat) :
    ((List.range i).foldl (phase1 xo) (xp, #[])).2.size = i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; simp [phase1, ih]

/-- The twisted product's loop. -/
theorem zipLoop_spec {r : Rec} (hg : Good r) {ch io : List Nat} {cE xo : List E} {one : Nat}
    (hc : ListE iv P S r ch cE) (ho : ListE iv P S r io xo) (hone : ValE iv P S r one 1) :
    Spec' (ForIn.forIn (ch.zip io) one fun x s ↦ do
            let d ← symAdd x.2 x.1
            let y ← symMul s d
            pure (ForInStep.yield y)) r
      fun acc r' ↦ Good r' ∧ Ext r r' ∧ ValE iv P S r' acc ((cE.zip xo).foldl (fun acc x ↦ acc * (x.2 + x.1)) 1) := by
  have hlen : (ch.zip io).length = (cE.zip xo).length := by simp [hc.1, ho.1]
  refine Spec'.mono (Spec'.forList (ch.zip io) _ (fun j acc r' ↦ Good r' ∧ Ext r r' ∧
      ValE iv P S r' acc (((cE.zip xo).take j).foldl (fun acc x ↦ acc * (x.2 + x.1)) 1)) ?_ one r
    ⟨hg, Ext.refl r, by simpa using hone⟩) fun acc r' ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, by
      rwa [hlen, List.take_length] at h3⟩
  intro j hj acc r' ⟨hg', he', hacc⟩
  obtain ⟨h1, h2⟩ := ListE.zip iv P S (hc.ext iv P S he') (ho.ext iv P S he') hj
  apply Spec'.bind
  refine Spec'.mono (Spec'.of_res iv P S (symAdd_res iv P S hg' h2 h1)) fun d r2 ⟨hg2, he2, hd⟩ ↦ ?_
  apply Spec'.bind
  refine Spec'.mono (Spec'.of_res iv P S (symMul_res iv P S hg2 (hacc.ext iv P S he2) hd))
    fun y r3 ⟨hg3, he3, hy⟩ ↦ ?_
  refine Spec'.pure ⟨y, rfl, hg3, (he'.trans he2).trans he3, ?_⟩
  rw [List.take_add_one, List.foldl_append, List.getElem?_eq_getElem (by rw [← hlen]; exact hj)]
  exact hy

/-- **`ring_tower::weight_at`'s first phase on symbols**: its loop over `k < 64` (the chain squared from `k = 1` on,
then the product of `1 + r` plus the chain) holds `phase1`'s 64 products, from symbols of the point `xp`, of `1 + r`
`xo` and of `1`. -/
theorem phase1_spec {r : Rec} (hg : Good r) {ip io : List Nat} {xp xo : List E} {one : Nat}
    (hp : ListE iv P S r ip xp) (ho : ListE iv P S r io xo) (hone : ValE iv P S r one 1) :
    Spec' (forIn (List.range 64) (ip, (#[] : Array Nat)) fun k s ↦
        if k > 0 then do
          let x ← List.mapM (fun c ↦ symMul c c) s.1
          let acc ← forIn (x.zip io) one fun x s ↦ do
            let d ← symAdd x.2 x.1
            let y ← symMul s d
            pure (ForInStep.yield y)
          pure (ForInStep.yield (x, s.2.push acc))
        else do
          let acc ← forIn (s.1.zip io) one fun x s ↦ do
            let d ← symAdd x.2 x.1
            let y ← symMul s d
            pure (ForInStep.yield y)
          pure (ForInStep.yield (s.1, s.2.push acc))) r
      fun st r' ↦ Good r' ∧ Ext r r' ∧
        ListE iv P S r' st.2.toList ((List.range 64).foldl (phase1 xo) (xp, #[])).2.toList := by
  refine Spec'.mono (Spec'.forList (List.range 64) _
    (fun i st r' ↦ Good r' ∧ Ext r r' ∧
      ListE iv P S r' st.1 ((List.range i).foldl (phase1 xo) (xp, #[])).1 ∧
      ListE iv P S r' st.2.toList ((List.range i).foldl (phase1 xo) (xp, #[])).2.toList) ?_ (ip, #[]) r
    ⟨hg, Ext.refl r, hp, by simpa using ListE.nil iv P S r⟩) fun st r' ⟨hg', he', _, hgl⟩ ↦ ⟨hg', he', by
      rwa [List.length_range] at hgl⟩
  intro i hi st r' ⟨hg', he', hc, hgl⟩
  rw [List.getElem_range]
  have ho' := ho.ext iv P S he'
  have hone' := hone.ext iv P S he'
  generalize hF : List.foldl (phase1 xo) (xp, #[]) (List.range i) = F at hc hgl
  obtain ⟨cE, gE⟩ := F
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hF]
  simp only [phase1]
  split
  · apply Spec'.bind
    refine Spec'.mono (mapM_sq_spec iv P S st.1 _ r' hg' hc) fun ch r2 ⟨hg2, he2, hch⟩ ↦ ?_
    apply Spec'.bind
    refine Spec'.mono (zipLoop_spec iv P S hg2 hch (ho'.ext iv P S he2) (hone'.ext iv P S he2))
      fun acc r3 ⟨hg3, he3, hacc⟩ ↦ ?_
    refine Spec'.pure ⟨_, rfl, hg3, (he'.trans he2).trans he3, hch.ext iv P S he3, ?_⟩
    simp only [Array.toList_push]
    exact ListE.append1 iv P S ((hgl.ext iv P S he2).ext iv P S he3) hacc
  · apply Spec'.bind
    refine Spec'.mono (zipLoop_spec iv P S hg' hc ho' hone') fun acc r3 ⟨hg3, he3, hacc⟩ ↦ ?_
    refine Spec'.pure ⟨_, rfl, hg3, he'.trans he3, ?_, ?_⟩
    · simp only; exact hc.ext iv P S he3
    · simp only [Array.toList_push]
      exact ListE.append1 iv P S (hgl.ext iv P S he3) hacc

/-- **A stage of `ring_tower::weight_at`'s second phase on symbols**: its loop over `i < 64 / 2^(j+1)` (the power
raised by Frobenius from `i = 1` on, then `g[k] + power · g[k + 2^j]` written at `k = 2^(j+1) i`) holds the stage
`inner2 (2^j)` of the 64 elements `G` from the power `p`, from symbols `g` of `G` and `f` of `p`. -/
theorem stage_spec {r : Rec} (hg : Good r) (j : Nat) {g : Array Nat} {G : Array E} {f : Nat} {p : E}
    (hG : G.size = 64) (hgl : ListE iv P S r g.toList G.toList) (hp : ValE iv P S r f p) :
    Spec' (forIn (List.range (64 / (2 * 2 ^ j))) (g, f) fun i s ↦
        if 2 * 2 ^ j * i > 0 then do
          let x ← symFrobenius s.2 (2 * 2 ^ j)
          let m ← symMul x (s.1.getD (2 * 2 ^ j * i + 2 ^ j) 0)
          let d ← symAdd (s.1.getD (2 * 2 ^ j * i) 0) m
          pure (ForInStep.yield (s.1.set! (2 * 2 ^ j * i) d, x))
        else do
          let m ← symMul s.2 (s.1.getD (2 * 2 ^ j * i + 2 ^ j) 0)
          let d ← symAdd (s.1.getD (2 * 2 ^ j * i) 0) m
          pure (ForInStep.yield (s.1.set! (2 * 2 ^ j * i) d, s.2))) r
      fun st r' ↦ Good r' ∧ Ext r r' ∧
        ListE iv P S r' st.1.toList ((List.range (64 / (2 * 2 ^ j))).foldl (inner2 (2 ^ j)) (p, G)).2.toList := by
  have hstep : 0 < 2 * 2 ^ j := by positivity
  refine Spec'.mono (Spec'.forList (List.range (64 / (2 * 2 ^ j))) _ (fun q st3 r3 ↦ Good r3 ∧ Ext r r3 ∧
      ListE iv P S r3 st3.1.toList ((List.range q).foldl (inner2 (2 ^ j)) (p, G)).2.toList ∧
      ValE iv P S r3 st3.2 ((List.range q).foldl (inner2 (2 ^ j)) (p, G)).1) ?_ (g, f) r
    ⟨hg, Ext.refl r, hgl, hp⟩) fun st3 r3 ⟨hg3, he3, hl3, _⟩ ↦ ⟨hg3, he3, by rwa [List.length_range] at hl3⟩
  intro q hq st3 r3 ⟨hg3, he3, hl3, hp3⟩
  rw [List.length_range] at hq
  rw [List.getElem_range]
  have hqk : (q + 1) * (2 * 2 ^ j) ≤ 64 := (Nat.le_div_iff_mul_le hstep).mp hq
  have hsz3 : ((List.range q).foldl (inner2 (2 ^ j)) (p, G)).2.size = 64 := by
    rw [foldl_inner2_size]; exact hG
  generalize hI : (List.range q).foldl (inner2 (2 ^ j)) (p, G) = I3 at hl3 hp3 hsz3
  obtain ⟨pE, gE⟩ := I3
  simp only at hsz3
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, hI]
  simp only [inner2]
  have hk : 2 * 2 ^ j * q + 2 ^ j < 64 := by
    have : 2 * 2 ^ j * q + 2 * 2 ^ j ≤ 64 := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hqk; omega
    have : 0 < 2 ^ j := by positivity
    omega
  have hlen3 : st3.1.toList.length = gE.toList.length := hl3.1
  have hget : ∀ idx < 64, ValE iv P S r3 (st3.1.getD idx 0) (gE.getD idx 0) := fun idx hidx ↦ by
    rw [arr_getD_toList, arr_getD_toList]
    exact hl3.2 idx (by rw [hlen3]; simpa using (show idx < gE.size by omega))
  rw [show q * (2 * 2 ^ j) = 2 * 2 ^ j * q from Nat.mul_comm _ _]
  split
  · apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symFrobenius_res iv P S _ hg3 hp3)) fun p' r4 ⟨hg4, he4, hp'⟩ ↦ ?_
    apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symMul_res iv P S hg4 hp' ((hget _ (by omega)).ext iv P S he4)))
      fun mm r5 ⟨hg5, he5, hmm⟩ ↦ ?_
    apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symAdd_res iv P S hg5
      (((hget _ (by omega)).ext iv P S he4).ext iv P S he5) hmm)) fun d r6 ⟨hg6, he6, hd⟩ ↦ ?_
    refine Spec'.pure ⟨_, rfl, hg6, ((he3.trans he4).trans he5).trans he6, ?_, hp'.ext iv P S (he5.trans he6)⟩
    simp only [Array.set!, Array.toList_setIfInBounds]
    exact ListE.set iv P S (((hl3.ext iv P S he4).ext iv P S he5).ext iv P S he6) hd
  · apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symMul_res iv P S hg3 hp3 (hget _ (by omega))))
      fun mm r5 ⟨hg5, he5, hmm⟩ ↦ ?_
    apply Spec'.bind
    refine Spec'.mono (Spec'.of_res iv P S (symAdd_res iv P S hg5 ((hget _ (by omega)).ext iv P S he5) hmm))
      fun d r6 ⟨hg6, he6, hd⟩ ↦ ?_
    refine Spec'.pure ⟨_, rfl, hg6, (he3.trans he5).trans he6, ?_, hp3.ext iv P S (he5.trans he6)⟩
    simp only [Array.set!, Array.toList_setIfInBounds]
    exact ListE.set iv P S ((hl3.ext iv P S he5).ext iv P S he6) hd

/-- **`ring_tower::weight_at` on symbols** holds the ring weight of its operands' elements: the first phase
(`phase1_spec`), then the stages of the second (`stage_spec`), one a symbol of the map `xm`. -/
theorem symWeightAt_res {r : Rec} (hg : Good r) {ip io im : List Nat} {xp xo xm : List E}
    (hp : ListE iv P S r ip xp) (ho : ListE iv P S r io xo) (hm : ListE iv P S r im xm) (h6 : im.length = 6) :
    Res iv P S (symWeightAt ip io im) r (Tower.ringWeightE xp xo xm) := by
  rw [ringWeightE_eq]
  show Spec' _ r fun i r' ↦ Good r' ∧ Ext r r' ∧ ValE iv P S r' i _
  unfold symWeightAt
  apply Spec'.bind
  refine Spec'.mono (Spec'.of_res iv P S (symConst_res iv P S hg 1)) fun one r1 ⟨hg1, he1, hone⟩ ↦ ?_
  dsimp only
  rw [forIn_range_eq]
  apply Spec'.bind
  refine Spec'.mono (phase1_spec iv P S hg1 (hp.ext iv P S he1) (ho.ext iv P S he1) hone)
    fun st r' ⟨hg', he', hgl⟩ ↦ ?_
  have hsz : ((List.range Tower.kBits).foldl (phase1 xo) (xp, #[])).2.size = 64 := phase1_size xo xp 64
  generalize hG1 : ((List.range Tower.kBits).foldl (phase1 xo) (xp, #[])).2 = G1 at hsz
  have hgl' : ListE iv P S r' st.2.toList G1.toList := by rw [← hG1]; exact hgl
  have hm' := hm.ext iv P S (he1.trans he')
  apply Spec'.bind
  -- The second phase: a stage a symbol of the map.
  refine Spec'.mono (Spec'.forList im.zipIdx _ (fun j g r'' ↦ Good r'' ∧ Ext r' r'' ∧
      ListE iv P S r'' g.toList ((List.range j).foldl (phase2 xm) G1).toList) ?_ st.2 r'
    ⟨hg', Ext.refl r', hgl'⟩) ?_
  · intro j hj g r'' ⟨hg2, he2, hg2l⟩
    simp only [List.length_zipIdx] at hj
    rw [List.getElem_zipIdx]
    simp only [Nat.zero_add]
    rw [forIn_range_eq]
    have hmj : ValE iv P S r'' im[j] (xm.getD j 0) := by
      have := (hm'.ext iv P S he2).get iv P S hj
      rwa [List.getD_eq_getElem _ _ (by rw [← hm.1]; exact hj)]
    apply Spec'.bind
    refine Spec'.mono (stage_spec iv P S hg2 j (by rw [phase2_size, hsz]) hg2l hmj) fun st3 r3 ⟨hg3, he3, hl3⟩ ↦ ?_
    refine Spec'.pure ⟨_, rfl, hg3, he2.trans he3, ?_⟩
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hl3
  · intro g r'' ⟨hg2, he2, hg2l⟩
    refine Spec'.pure ⟨hg2, (he1.trans he').trans he2, ?_⟩
    rw [List.length_zipIdx, h6] at hg2l
    have hs : ((List.range 6).foldl (phase2 xm) G1).size = 64 := by rw [phase2_size, hsz]
    rw [arr_getD_toList, arr_getD_toList]
    exact hg2l.2 0 (by rw [hg2l.1, Array.length_toList, hs]; decide)

/-! ## The expansion -/

/-- A fold over a list, by an invariant indexed by the elements done. -/
theorem Spec'.foldList {α β : Type} (l : List α) (f : β → α → RM β) (I : Nat → β → Rec → Prop)
    (hstep : ∀ i (hi : i < l.length) b r, I i b r → Spec' (f b l[i]) r fun b' r' ↦ I (i + 1) b' r')
    (b : β) (r : Rec) (h0 : I 0 b r) : Spec' (l.foldlM f b) r fun b' r' ↦ I l.length b' r' := by
  have key : ∀ (rest : List α) (off : Nat) (hoff : off + rest.length = l.length), (∀ i (hi : i < rest.length),
      rest[i] = l[off + i]'(by omega)) → ∀ b r, I off b r →
        Spec' (rest.foldlM f b) r fun b' r' ↦ I l.length b' r' := by
    intro rest
    induction rest with
    | nil => intro off hoff _ b r h; simp only [List.length_nil, Nat.add_zero] at hoff; subst hoff; exact h
    | cons a as ih =>
      intro off hoff hget b r h
      rw [List.foldlM_cons]
      apply Spec'.bind
      have ha : a = l[off]'(by simp at hoff; omega) := by have := hget 0 (by simp); simpa using this
      have hs := hstep off (by simp at hoff; omega) b r h
      rw [← ha] at hs
      refine Spec'.mono hs fun b' r' hI ↦ ?_
      exact ih (off + 1) (by simp at hoff; omega) (fun i hi ↦ by
        have := hget (i + 1) (by simp; omega); simp only [List.getElem_cons_succ] at this; rw [this]; congr 1; omega) b' r' hI
  exact key l 0 (by simp) (fun i hi ↦ by simp) b r h0

/-- An element node: not a seed or a hash. -/
def isElemOf (g : Graph) (j : Nat) : Bool := !isHashNode (g.nodes.getD j default)

/-- **π1's graph is typed** (`compile.rs`'s `assert_typed`): every node reads earlier nodes; sums, products, bit fields
and ring weights read elements; a ring weight's kernel has `2n + 6` operands (six stages). -/
def typedOk (g : Graph) : Bool :=
  (List.range g.nodes.size).all fun i ↦
    let n := g.nodes.getD i default
    (nodeReads g n).all (· < i) &&
      match n with
      | .add a b | .mul a b => isElemOf g a && isElemOf g b
      | .bits v _ _ => isElemOf g v
      | .ringWeight k m => (g.kernels[k]!).length == 2 * m + 6 && (g.kernels[k]!).all (isElemOf g)
      | _ => true

theorem eval_elem (g : Graph) (n : Spec.Pi1.Node) (hn : isHashNode n = false) (V : Array Value) :
    ∃ x, (Id.run (n.evalWith Spec.keccakPerm g iv P S V)) = .elem x := by
  cases n <;> simp [isHashNode, Node.evalWith] at hn ⊢

/-- A new node holds its evaluation. -/
theorem symNew_val {r : Rec} (hg : Good r) (n : Spec.Pi1.Node) (hn : ∀ a ∈ operandsOf n, a < r.nodes.size) :
    Good ((symNew n).run r).2 ∧ Ext r ((symNew n).run r).2 ∧ ((symNew n).run r).1 < ((symNew n).run r).2.nodes.size ∧
      Val iv P S ((symNew n).run r).2 ((symNew n).run r).1 =
        Id.run (n.evalWith Spec.keccakPerm default iv P S (valuesOf default r.nodes iv P S)) := by
  obtain ⟨hg', hext, hlt, hnode⟩ := symNew_spec hg n hn
  exact ⟨hg', hext, hlt, by rw [Val_eval iv P S hg' hlt, hnode, eval_ext iv P S hext n hn]⟩

theorem ListE.map {r : Rec} {l : List Nat} {m : Nat → Nat} {v : Nat → E}
    (h : ∀ j ∈ l, ValE iv P S r (m j) (v j)) : ListE iv P S r (l.map m) (l.map v) := by
  induction l with
  | nil => exact ListE.nil iv P S r
  | cons a l ih =>
    exact ListE.cons iv P S (h a (by simp)) (ih fun j hj ↦ h j (by simp [hj]))

theorem ListE.take {r : Rec} {ix : List Nat} {xs : List E} (h : ListE iv P S r ix xs) (n : Nat) :
    ListE iv P S r (ix.take n) (xs.take n) := by
  refine ⟨by simp [h.1], fun k hk ↦ ?_⟩
  simp only [List.length_take] at hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_take,
    ite_eq_left (by omega), ite_eq_left (by omega), ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  exact h.2 k (by omega)

theorem ListE.drop {r : Rec} {ix : List Nat} {xs : List E} (h : ListE iv P S r ix xs) (n : Nat) :
    ListE iv P S r (ix.drop n) (xs.drop n) := by
  refine ⟨by simp [h.1], fun k hk ↦ ?_⟩
  simp only [List.length_drop] at hk
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, List.getElem?_drop,
    ← List.getD_eq_getElem?_getD, ← List.getD_eq_getElem?_getD]
  exact h.2 (n + k) (by omega)

/-- One node of the expansion (`compile::expand`'s loop body, as `expand` writes it). -/
def expandBody (g : Pi1Record) (map : Array Nat) (node : Spec.Pi1.Node) : RM (Array Nat) := do
    let m := fun (id : Nat) ↦ map.getD id 0
    let s ← match node with
      | .const a b c => symConst ⟨⟨a⟩, ⟨b⟩, ⟨c⟩⟩
      | .statement _ | .input _ _ | .seed => symNew node
      | .add a b => symAdd (m a) (m b)
      | .mul a b => symMul (m a) (m b)
      | .hash s f t => symNew (.hash (m s) f t)
      | .low h => symNew (.low (m h))
      | .narrow h => symNew (.narrow (m h))
      | .wide h k => symNew (.wide (m h) k)
      | .bits v shift width => symBits (m v) shift width
      | .ringWeight k n =>
        let ops := (g.kernels.getD k []).map m
        symWeightAt (ops.take n) ((ops.drop n).take n) (ops.drop (2 * n))
    return map.push s

/-- The expansion's run. -/
def expandRun (g : Pi1Record) : RM (Array Nat) := g.nodes.foldlM (init := #[]) (expandBody g)

theorem expand_eq (g : Pi1Record) :
    expand g = match (expandRun g).run Rec.empty with | (map, r) => (r.nodes, map) := rfl

theorem typedOk_spec {g : Graph} (h : typedOk g = true) {i : Nat} (hi : i < g.nodes.size) :
    (∀ a ∈ nodeReads g g.nodes[i], a < i) ∧
      match g.nodes[i] with
      | .add a b | .mul a b => isElemOf g a = true ∧ isElemOf g b = true
      | .bits v _ _ => isElemOf g v = true
      | .ringWeight k m => (g.kernels[k]!).length = 2 * m + 6 ∧ ∀ j ∈ g.kernels[k]!, isElemOf g j = true
      | _ => True := by
  unfold typedOk at h
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.mpr hi)
  rw [getD_eq_getElem' _ hi] at this
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
  obtain ⟨h1, h2⟩ := this
  refine ⟨h1, ?_⟩
  revert h2
  cases g.nodes[i] <;> simp

/-- In a typed graph, a node's value is its evaluation on the values (its reads are before it). -/
theorem valuesOf_typed {graph : Graph} (ht : typedOk graph = true) {i : Nat} (hi : i < graph.nodes.size) :
    (valuesOf graph graph.nodes iv P S)[i]! =
      Id.run (graph.nodes[i].evalWith Spec.keccakPerm graph iv P S (valuesOf graph graph.nodes iv P S)) :=
  valuesOf_get _ _ _ _ _ hi (typedOk_spec ht hi).1

/-- In a typed graph, an element node's value is an element. -/
theorem valuesOf_isElem {graph : Graph} (ht : typedOk graph = true) {j : Nat} (hj : j < graph.nodes.size)
    (he : isElemOf graph j = true) : ∃ x, (valuesOf graph graph.nodes iv P S)[j]! = .elem x := by
  rw [valuesOf_typed iv P S ht hj]
  unfold isElemOf at he
  rw [getD_eq_getElem' _ hj] at he
  exact eval_elem iv P S graph _ (by simpa using he) _

/-- **The expansion's invariant after `i` nodes**: `i` images, each a node of the record `r` holding its original
node's value `V[j]`. -/
def ExpandInv (V : Array Value) (i : Nat) (map : Array Nat) (r : Rec) : Prop :=
  map.size = i ∧ Good r ∧ ∀ j < i, map.getD j 0 < r.nodes.size ∧ Val iv P S r (map.getD j 0) = V[j]!

variable {iv P S} in
/-- Pushing an image `s` of node `i` holding `V[i]`, in a good extension, keeps the invariant. -/
theorem ExpandInv.push {V : Array Value} {i : Nat} {map : Array Nat} {r r' : Rec} (h : ExpandInv iv P S V i map r)
    {s : Nat} (hg' : Good r') (he' : Ext r r') (hs : s < r'.nodes.size) (hv : Val iv P S r' s = V[i]!) :
    ExpandInv iv P S V (i + 1) (map.push s) r' := by
  obtain ⟨hsz, -, hmap⟩ := h
  refine ⟨by simp [hsz], hg', fun j hj ↦ ?_⟩
  by_cases hj' : j < i
  · rw [arr_getD_toList, Array.toList_push, List.getD_append _ _ _ _ (by simp; omega), ← arr_getD_toList]
    exact ⟨lt_of_lt_of_le (hmap j hj').1 he'.size_le, by rw [Val_ext iv P S he' (hmap j hj').1]; exact (hmap j hj').2⟩
  · have : j = i := by omega
    subst this
    rw [arr_getD_toList, Array.toList_push, List.getD_append_right _ _ _ _ (by simp; omega)]
    simpa [hsz] using ⟨hs, hv⟩

variable {iv P S} in
/-- Under the invariant, an earlier node's image holds its element. -/
theorem ExpandInv.elem {V : Array Value} {i : Nat} {map : Array Nat} {r : Rec} (h : ExpandInv iv P S V i map r)
    {j : Nat} (hj : j < i) {x : E} (hx : V[j]! = .elem x) : ValE iv P S r (map.getD j 0) (V[j]!).toE :=
  ⟨(h.2.2 j hj).1, by rw [(h.2.2 j hj).2, hx]; rfl⟩

variable {iv P S} in
/-- A step computing a symbol of node `i`'s element `x` keeps the invariant. -/
theorem ExpandInv.res {V : Array Value} {i : Nat} {map : Array Nat} {r : Rec} (h : ExpandInv iv P S V i map r)
    {m : RM Nat} {x : E} (hres : Res iv P S m r x) (hx : V[i]! = .elem x) :
    Spec' (m >>= fun s ↦ pure (map.push s)) r (ExpandInv iv P S V (i + 1)) := by
  apply Spec'.bind
  exact Spec'.mono (Spec'.of_res iv P S hres) fun s r' ⟨hg', he', hv⟩ ↦
    Spec'.pure (h.push hg' he' hv.1 (by rw [hv.2, hx]))

variable {iv P S} in
/-- A step adding a new node `n` whose value is node `i`'s keeps the invariant. -/
theorem ExpandInv.new {V : Array Value} {i : Nat} {map : Array Nat} {r : Rec} (h : ExpandInv iv P S V i map r)
    (n : Spec.Pi1.Node) (hn : ∀ a ∈ operandsOf n, a < r.nodes.size)
    (hx : Id.run (n.evalWith Spec.keccakPerm default iv P S (valuesOf default r.nodes iv P S)) = V[i]!) :
    Spec' (symNew n >>= fun s ↦ pure (map.push s)) r (ExpandInv iv P S V (i + 1)) := by
  apply Spec'.bind
  obtain ⟨hg', he', hlt, hv⟩ := symNew_val iv P S h.2.1 n hn
  exact Spec'.pure (h.push hg' he' hlt (by rw [hv, hx]))

/-- **One node's expansion keeps the invariant**: node `i` of π1's typed graph expanded (`expandBody`) after the
first `i` images, its image holds its value. -/
theorem expand_step (graph : Graph) (pi1 : Pi1Record) (hker : pi1.kernels = graph.kernels)
    (ht : typedOk graph = true) {i : Nat} (hi : i < graph.nodes.size) {map : Array Nat} {r : Rec}
    (h : ExpandInv iv P S (valuesOf graph graph.nodes iv P S) i map r) :
    Spec' (expandBody pi1 map graph.nodes[i]) r (ExpandInv iv P S (valuesOf graph graph.nodes iv P S) (i + 1)) := by
  obtain ⟨hreads, htyp⟩ := typedOk_spec ht hi
  have hVi := valuesOf_typed iv P S ht hi
  have hop : ∀ j, j < i → isElemOf graph j = true →
      ValE iv P S r (map.getD j 0) ((valuesOf graph graph.nodes iv P S)[j]!).toE := fun j hj he ↦
    (valuesOf_isElem iv P S ht (by omega) he).elim fun _ hx ↦ h.elem hj hx
  have hval : ∀ j, j < i → (valuesOf default r.nodes iv P S)[map.getD j 0]! =
      (valuesOf graph graph.nodes iv P S)[j]! := fun j hj ↦ (h.2.2 j hj).2
  unfold expandBody
  generalize hN : graph.nodes[i] = n at hreads htyp hVi
  cases n with
  | const a b c => exact h.res (symConst_res iv P S h.2.1 _) (by rw [hVi]; rfl)
  | statement k => exact h.new _ (by simp [operandsOf]) (by rw [hVi]; rfl)
  | input o l => exact h.new _ (by simp [operandsOf]) (by rw [hVi]; rfl)
  | seed => exact h.new _ (by simp [operandsOf]) (by rw [hVi]; rfl)
  | add a b =>
    have ha := hreads a (by simp [nodeReads]); have hb := hreads b (by simp [nodeReads])
    refine h.res (symAdd_res iv P S h.2.1 (hop a ha htyp.1) (hop b hb htyp.2)) ?_
    rw [hVi]; rfl
  | mul a b =>
    have ha := hreads a (by simp [nodeReads]); have hb := hreads b (by simp [nodeReads])
    refine h.res (symMul_res iv P S h.2.1 (hop a ha htyp.1) (hop b hb htyp.2)) ?_
    rw [hVi]; rfl
  | bits v sh wd =>
    have hv := hreads v (by simp [nodeReads])
    refine h.res (symBits_res iv P S h.2.1 (hop v hv htyp) sh wd) ?_
    rw [hVi]; rfl
  | hash s0 f t =>
    have hs := hreads s0 (by simp [nodeReads])
    refine h.new _ (by simp only [operandsOf, List.mem_singleton, forall_eq]; exact (h.2.2 s0 hs).1) ?_
    rw [hVi]; simp only [Node.evalWith]; rw [hval s0 hs]
  | low h' =>
    have hh := hreads h' (by simp [nodeReads])
    refine h.new _ (by simp only [operandsOf, List.mem_singleton, forall_eq]; exact (h.2.2 h' hh).1) ?_
    rw [hVi]; simp only [Node.evalWith]; rw [hval h' hh]
  | narrow h' =>
    have hh := hreads h' (by simp [nodeReads])
    refine h.new _ (by simp only [operandsOf, List.mem_singleton, forall_eq]; exact (h.2.2 h' hh).1) ?_
    rw [hVi]; simp only [Node.evalWith]; rw [hval h' hh]
  | wide h' k =>
    have hh := hreads h' (by simp [nodeReads])
    refine h.new _ (by simp only [operandsOf, List.mem_singleton, forall_eq]; exact (h.2.2 h' hh).1) ?_
    rw [hVi]; simp only [Node.evalWith]; rw [hval h' hh]
  | ringWeight k n =>
    obtain ⟨hklen, hkel⟩ := htyp
    have hkr : ∀ j ∈ graph.kernels[k]!, j < i := fun j hj ↦ hreads j (by simpa [nodeReads] using hj)
    have hker' : pi1.kernels.getD k [] = graph.kernels[k]! := by
      rw [hker, Array.getD_eq_getD_getElem?, getElem!_def]; cases graph.kernels[k]? <;> rfl
    have hops : ListE iv P S r ((graph.kernels[k]!).map fun j ↦ map.getD j 0)
        ((graph.kernels[k]!).map fun j ↦ ((valuesOf graph graph.nodes iv P S)[j]!).toE) :=
      ListE.map iv P S fun j hj ↦ hop j (hkr j hj) (hkel j hj)
    dsimp only
    rw [hker']
    refine h.res (symWeightAt_res iv P S h.2.1 (hops.take iv P S n) ((hops.drop iv P S n).take iv P S n)
      (hops.drop iv P S (2 * n)) (by simp [hklen])) ?_
    rw [hVi]
    rfl

/-- **The expansion keeps every node's value** (`compile::expand`): node `i` of π1's typed graph and its image hold the
same value, on every IV, public input and stream. -/
theorem expand_sound (graph : Graph) (pi1 : Pi1Record) (hnodes : pi1.nodes = graph.nodes)
    (hker : pi1.kernels = graph.kernels) (ht : typedOk graph = true) :
    ∀ i < graph.nodes.size, (expand pi1).2.getD i 0 < (expand pi1).1.size ∧
      (valuesOf default (expand pi1).1 iv P S)[(expand pi1).2.getD i 0]! = (valuesOf graph graph.nodes iv P S)[i]! := by
  have h := Spec'.foldList pi1.nodes.toList (expandBody pi1) (ExpandInv iv P S (valuesOf graph graph.nodes iv P S))
    (fun i hi map r hinv ↦ by
      have hi' : i < graph.nodes.size := by simpa [hnodes] using hi
      rw [show pi1.nodes.toList[i] = graph.nodes[i] by simp [hnodes]]
      exact expand_step iv P S graph pi1 hker ht hi' hinv)
    #[] Rec.empty ⟨rfl, ⟨fun n i h ↦ by simp [Rec.empty] at h, fun k hk ↦ by simp [Rec.empty] at hk⟩,
      fun j hj ↦ absurd hj (by omega)⟩
  rw [expand_eq]
  have e : (expandRun pi1).run Rec.empty = (pi1.nodes.toList.foldlM (expandBody pi1) #[]).run Rec.empty := by
    unfold expandRun; rw [Array.foldlM_toList]
  rw [e]
  unfold Spec' at h
  generalize (pi1.nodes.toList.foldlM (expandBody pi1) #[]).run Rec.empty = p at h
  obtain ⟨map, r⟩ := p
  obtain ⟨_, _, hall⟩ := h
  intro i hi
  exact hall i (by rw [Array.length_toList, hnodes]; exact hi)

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.symWeightAt_res' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.symWeightAt_res

/-- info: 'Pi2.Circuit.expand_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.expand_sound
