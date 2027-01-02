module

public import Pi1.Proof.BusEqValues
public import Pi1.Proof.Parts.Pi1

/-!
# The shape of the bus

`bus` gives `3 + |masks.zip operands| + B` pairs. Each term of a pair names a read of the bus, each read names a
point of the bus, and each read's column is a column of the layout or the default column of a short operand
(`bus_shape`). The builder keeps its indices below its reads and points (`BuilderShape`). Its reads only grow, so a
form keeps its terms below the number of reads (`Bounded`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

section Steps

variable {m : Type → Type} [Monad m] [LawfulMonad m] (layout : Layout)

/-! ## Columns, forms and the builder -/

/-- A column that `bus` reads, a column of the layout or the default column of a short operand. -/
def Allowed (c : Column) : Prop := c ∈ allColumns layout ∨ c = default

/-- Each term of the form names one of the first `n` reads. -/
def Bounded (n : ℕ) (form : Aff E) : Prop := ∀ jk ∈ form.terms, jk.1 < n

/-- Both forms of each pair name the first `n` reads. -/
def PairsBounded (n : ℕ) (pairs : Array (Aff E × Aff E)) : Prop := ∀ p ∈ pairs.toList, Bounded n p.1 ∧ Bounded n p.2

/-- The builder's indices lie below its reads and points, and each read is at one of its points in an allowed
column. -/
structure BuilderShape (b : Builder E) : Prop where
  index : ∀ e ∈ b.index, e.2 < b.reads.size
  points : ∀ e ∈ b.points, e.2 < b.list.size
  reads : ∀ r ∈ b.reads.toList, r.point < b.list.size ∧ Allowed layout r.column

/-- A read or limbs from `b` keeps the builder's shape and gives a form of its reads. -/
def ReadStep (b : Builder E) (r : Aff E × Builder E) : Prop :=
  BuilderShape layout r.2 ∧ b.reads.size ≤ r.2.reads.size ∧ Bounded r.2.reads.size r.1

/-- `Builder.point` from `b` gives one of its points, and keeps its old points, its index and its reads. -/
def PointShape (b : Builder E) (r : ℕ × Builder E) : Prop :=
  r.1 < r.2.list.size ∧ b.list.size ≤ r.2.list.size ∧ (∀ e ∈ r.2.points, e.2 < r.2.list.size) ∧
    r.2.index = b.index ∧ r.2.reads = b.reads

variable {layout}

theorem allowed_T {c : Column} (h : c ∈ columnsAtT layout) : Allowed layout c :=
  .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))

theorem allowed_raw {c : Column} (h : c ∈ layout.raw) : Allowed layout c :=
  .inl (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))

theorem allowed_records {c : Column} (h : c ∈ layout.records.lev :: layout.records.fields.flatten) :
    Allowed layout c :=
  .inl (List.mem_append_left _ (List.mem_append_right _ h))

theorem allowed_getElem! {l : List Column} (h : ∀ c ∈ l, Allowed layout c) (i : ℕ) : Allowed layout l[i]! := by
  rw [List.getElem!_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact .inr rfl
  | some c => exact h c (List.mem_of_getElem? hi)

theorem Bounded.mono {n n' : ℕ} {form : Aff E} (h : Bounded n form) (hn : n ≤ n') : Bounded n' form :=
  fun jk hjk ↦ (h jk hjk).trans_le hn

theorem bounded_const {n : ℕ} (c : E) : Bounded n (Aff.ofConstant c) := nofun

theorem bounded_affAdd {n : ℕ} {form other : Aff E} (h : Bounded n form) (ho : Bounded n other) (k : E) :
    Bounded n (affAdd form other k) :=
  key_foldl_insert n Prod.fst _ other.terms form.terms h ho

theorem bounded_foldl {α : Type} {n : ℕ} (step : Aff E → α → Aff E) :
    ∀ (l : List α) (form : Aff E), Bounded n form → (∀ f a, a ∈ l → Bounded n f → Bounded n (step f a)) →
      Bounded n (l.foldl step form)
  | [], _, h, _ => h
  | a :: l, form, h, hs =>
    bounded_foldl step l _ (hs form a List.mem_cons_self h) fun f b hb ↦ hs f b (List.mem_cons_of_mem _ hb)

theorem bounded_getElem! {n : ℕ} {forms : Array (Aff E)} (h : ∀ f ∈ forms.toList, Bounded n f) (i : ℕ) :
    Bounded n forms[i]! := by
  rw [← Array.getElem!_toList, List.getElem!_eq_getElem?_getD]
  cases hi : forms.toList[i]? with
  | none => exact nofun
  | some f => exact h f (List.mem_of_getElem? hi)

theorem forall_push {α : Type} {P : α → Prop} {l : Array α} {a : α} (h : ∀ x ∈ l.toList, P x) (ha : P a) :
    ∀ x ∈ (l.push a).toList, P x := by
  rw [Array.toList_push]
  exact List.forall_mem_append.mpr ⟨h, List.forall_mem_singleton.mpr ha⟩

theorem PairsBounded.mono {n n' : ℕ} {pairs : Array (Aff E × Aff E)} (h : PairsBounded n pairs) (hn : n ≤ n') :
    PairsBounded n' pairs :=
  fun p hp ↦ ⟨(h p hp).1.mono hn, (h p hp).2.mono hn⟩

theorem PairsBounded.push {n : ℕ} {pairs : Array (Aff E × Aff E)} {x y : Aff E} (h : PairsBounded n pairs)
    (hx : Bounded n x) (hy : Bounded n y) : PairsBounded n (pairs.push (x, y)) :=
  forall_push h ⟨hx, hy⟩

/-! ## The builder's steps -/

/-- `Builder.pulls` changes only the pulls. -/
theorem pulls_shape (b : Builder E) (o v : ℕ) :
    Gives (b.pulls o v : ChannelM m _) fun r ↦ r.2 = { b with pulled := r.2.pulled } := by
  unfold Builder.pulls
  cases b.pulled.lookup o with
  | some pulled => exact gives_pure rfl
  | none =>
    simp only [const_eq, add_eq, digits_eq, pure_bind]
    exact gives_pure rfl

theorem shape_of_pulled {b b' : Builder E} (hb : BuilderShape layout b) (h : b' = { b with pulled := b'.pulled }) :
    BuilderShape layout b' ∧ b.reads.size ≤ b'.reads.size := by
  rw [h]
  exact ⟨⟨hb.index, hb.points, hb.reads⟩, le_rfl⟩

theorem pointShape_of_pulled {b b' : Builder E} (h : b' = { b with pulled := b'.pulled }) {r : ℕ × Builder E}
    (hr : PointShape b' r) : PointShape b r := by
  rw [h] at hr
  exact hr

omit [LawfulMonad m] in
theorem gives_push_shape {b : Builder E} (hb : ∀ e ∈ b.points, e.2 < b.list.size) (key : At × ℕ) (p : Point E) :
    Gives (pure ((b.list.push p).size - 1,
      { layout := b.layout, draws := b.draws, w := b.w, index := b.index,
        points := b.points ++ [(key, (b.list.push p).size - 1)],
        list := b.list.push p, pulled := b.pulled, reads := b.reads }) : ChannelM m (ℕ × Builder E))
      (PointShape b) := by
  refine gives_pure ⟨?_, ?_, fun e he ↦ ?_, rfl, rfl⟩ <;> rw [Array.size_push]
  · exact Nat.lt_succ_self _
  · exact Nat.le_succ _
  · rcases List.mem_append.mp he with he | he
    · exact Nat.lt_succ_of_lt (hb e he)
    · rw [List.mem_singleton.mp he, Array.size_push]
      exact Nat.lt_succ_self _

/-- `Builder.point` gives one of the builder's points. -/
theorem point_shape {b : Builder E} (hb : ∀ e ∈ b.points, e.2 < b.list.size) (at_ : At) (v : ℕ) :
    Gives (b.point at_ v : ChannelM m _) (PointShape b) := by
  unfold Builder.point
  cases h : b.points.lookup (at_, v) with
  | some point => exact gives_pure ⟨hb _ (mem_of_lookup_some h), le_rfl, hb, rfl, rfl⟩
  | none =>
    simp only [const_eq, add_eq, zero_eq, one_eq, pure_bind]
    cases at_ with
    | t => exact gives_push_shape hb _ _
    | y => simp only [coordinates_eq, pure_bind]; exact gives_push_shape hb _ _
    | pulls o =>
      exact (pulls_shape b o v).bind fun r h ↦
        (gives_push_shape (by rw [h]; exact hb) _ _).mono fun _ ↦ pointShape_of_pulled h
    | upper => simp only [digits_eq, pure_bind]; exact gives_push_shape hb _ _
    | lower =>
      exact (pulls_shape b _ _).bind fun r h ↦
        (gives_push_shape (by rw [h]; exact hb) _ _).mono fun _ ↦ pointShape_of_pulled h
    | sum => exact gives_push_shape hb _ _

/-- **`Builder.read`** of an allowed column keeps the builder's shape. -/
theorem read_shape {b : Builder E} (hb : BuilderShape layout b) {c : Column} (hc : Allowed layout c) (at_ : At) :
    Gives (b.read c at_ : ChannelM m _) (ReadStep layout b) := by
  unfold Builder.read
  cases h : b.index.lookup (c, at_) with
  | some j =>
    have hj := hb.index _ (mem_of_lookup_some h)
    simp only [zero_eq, one_eq, pure_bind, Option.getD_some, beq_false_of_ne hj.ne, Bool.false_eq_true, ↓reduceIte]
    exact gives_pure ⟨hb, le_rfl, fun jk hjk ↦ by rw [List.mem_singleton.mp hjk]; exact hj⟩
  | none =>
    simp only [zero_eq, one_eq, pure_bind, Option.getD_none, beq_self_eq_true, ↓reduceIte]
    refine (point_shape (b := { b with index := b.index ++ [((c, at_), b.reads.size)] }) hb.points at_ c.vars).bind
      fun r ⟨hlt, hle, hpts, hidx, hreads⟩ ↦ gives_pure ⟨⟨fun e he ↦ ?_, hpts, fun q hq ↦ ?_⟩, ?_, ?_⟩ <;>
      dsimp only at *
    · rw [hidx] at he
      rw [Array.size_push, hreads]
      rcases List.mem_append.mp he with he | he
      · exact Nat.lt_succ_of_lt (hb.index e he)
      · rw [List.mem_singleton.mp he]
        exact Nat.lt_succ_self _
    · rw [Array.toList_push, hreads] at hq
      rcases List.mem_append.mp hq with hq | hq
      · exact ⟨((hb.reads q hq).1).trans_le hle, (hb.reads q hq).2⟩
      · rw [List.mem_singleton.mp hq]
        exact ⟨hlt, hc⟩
    · rw [Array.size_push, hreads]
      exact Nat.le_succ _
    · intro jk hjk
      rw [List.mem_singleton.mp hjk, Array.size_push, hreads]
      exact Nat.lt_succ_self _

/-- **`Builder.limbs`** of allowed columns keeps the builder's shape. -/
theorem limbs_shape {b : Builder E} (hb : BuilderShape layout b) {limbs : List Column}
    (hc : ∀ c ∈ limbs, Allowed layout c) (at_ : At) : Gives (b.limbs limbs at_ : ChannelM m _) (ReadStep layout b) := by
  unfold Builder.limbs
  simp only [zero_eq, affAdd_eq, const_eq, pure_bind]
  refine gives_foldlM (fun _ ↦ ReadStep layout b) ?_ ⟨hb, le_rfl, nofun⟩ fun _ ↦ id
  rintro pre ⟨c, j⟩ post ⟨aff, b'⟩ hl ⟨hb', hle, hf⟩
  exact (read_shape hb' (hc c (List.fst_mem_of_mem_zipIdx (mem_of_split hl))) at_).bind fun r ⟨hr, hle', hfr⟩ ↦
    gives_pure ⟨hr, hle.trans hle', bounded_affAdd (hf.mono hle') hfr _⟩

/-- The form `1 + k₁ lev + k₂ f_0 + k₃ f_1` of the record table's fields keeps the builder's shape. -/
theorem fields_shape {b : Builder E} (hb : BuilderShape layout b) (at_ : At) (k₁ k₂ k₃ : E) :
    Gives ((b.read layout.records.lev at_ : ChannelM m (Aff E × Builder E)) >>= fun r ↦
      r.2.limbs layout.records.fields[0]! at_ >>= fun r' ↦ r'.2.limbs layout.records.fields[1]! at_ >>= fun r'' ↦
        pure (affAdd (affAdd (affAdd (Aff.ofConstant 1) r.1 k₁) r'.1 k₂) r''.1 k₃, r''.2)) (ReadStep layout b) := by
  have hf (k : ℕ) (c : Column) (hc : c ∈ layout.records.fields[k]!) : Allowed layout c :=
    allowed_records (List.mem_cons_of_mem _ (mem_flatten_of_mem_getElem! hc))
  exact (read_shape hb (allowed_records List.mem_cons_self) at_).bind fun r ⟨h1, s1, f1⟩ ↦
    (limbs_shape h1 (hf 0) at_).bind fun r' ⟨h2, s2, f2⟩ ↦
      (limbs_shape h2 (hf 1) at_).bind fun r'' ⟨h3, s3, f3⟩ ↦
        gives_pure ⟨h3, s1.trans (s2.trans s3), bounded_affAdd (bounded_affAdd (bounded_affAdd (bounded_const 1)
          (f1.mono (s2.trans s3)) _) (f2.mono s3) _) f3 _⟩

end Steps

/-! ## The bus -/

/-- **The shape of the bus.** `bus` gives `3 + |masks.zip operands| + B` pairs whose terms name its reads, and each
read is at one of its points in a column of the layout or the default column. -/
theorem bus_shape {m : Type → Type} [Monad m] [LawfulMonad m] (layout : Layout) (ports : List E) (draws : Draws E) :
    Gives (bus layout ports draws : ChannelM m (Bus E)) fun b ↦
      b.pairs.size = 3 + (layout.masks.zip layout.operands).length + layout.blocks.length ∧
      (∀ p ∈ b.pairs.toList, ∀ jk ∈ p.1.terms ++ p.2.terms, jk.1 < b.reads.size) ∧
      ∀ r ∈ b.reads.toList, r.point < b.points.size ∧ (r.column ∈ allColumns layout ∨ r.column = default) := by
  unfold bus
  simp only [const_eq, add_eq, mul_eq, zero_eq, one_eq, square_eq, pure_bind, digits_eq, powers_eq, ratio_eq,
    others_eq, affAdd_eq, Aff.scaled, List.mapM_pure, sumMap_pure, foldlM_pure']
  have hT {c : Column} (h : c ∈ layout.operands.flatten ∨ c ∈ layout.masks ∨ c ∈ layout.lanes ∨
      c ∈ layout.quotient ∨ (∃ X ∈ layout.blocks, c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) ∨
      c ∈ layout.records.b ∨ c = layout.records.ord ∨ c ∈ layout.records.q) : Allowed layout c :=
    allowed_T (mem_columnsAtT.mpr h)
  -- The operands of the gate.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E) × Builder E) ↦ BuilderShape layout s.2 ∧
    ∀ f ∈ s.1.toList, Bounded s.2.reads.size f) ?_ ⟨⟨nofun, nofun, nofun⟩, nofun⟩) fun r1 ⟨hb1, hf1⟩ ↦ ?_
  · rintro pre x post ⟨ops, b⟩ hl ⟨hb, hf⟩
    have hx := mem_of_split hl
    dsimp only
    exact (limbs_shape hb (fun c hc ↦ hT (.inl (List.mem_flatten.mpr ⟨x, hx, hc⟩))) .t).bind fun r ⟨hr, hle, hfr⟩ ↦
      gives_pure ⟨hr, forall_push (fun f hf' ↦ (hf f hf').mono hle) hfr⟩
  -- The masks.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E × Aff E) × Builder E) ↦ BuilderShape layout s.2 ∧
    r1.2.reads.size ≤ s.2.reads.size ∧ s.1.size = 1 + pre.length ∧ PairsBounded s.2.reads.size s.1) ?_
    ⟨hb1, le_rfl, rfl, PairsBounded.push nofun (bounded_getElem! hf1 0) (bounded_getElem! hf1 1)⟩)
    fun r2 ⟨hb2, hle2, hsize2, hp2⟩ ↦ ?_
  · rintro pre ⟨⟨mask, operand⟩, x⟩ post ⟨pairs, b⟩ hl ⟨hb, hle, hsize, hp⟩
    obtain ⟨hmask, hoperand⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx (mem_of_split hl))
    have hop := allowed_getElem! fun c hc ↦ hT (.inl (List.mem_flatten.mpr ⟨operand, hoperand, hc⟩))
    dsimp only
    exact (read_shape hb (hop 1) .t).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_shape h1 (hop 2) .t).bind fun q2 ⟨h2, s2, f2⟩ ↦
      (read_shape h2 (hT (.inr (.inl hmask))) .t).bind fun q3 ⟨h3, s3, f3⟩ ↦
        gives_pure ⟨h3, hle.trans (s1.trans (s2.trans s3)),
          by rw [Array.size_push, hsize, List.length_append, List.length_singleton, Nat.add_assoc],
          (hp.mono (s1.trans (s2.trans s3))).push f3
            (bounded_affAdd (bounded_affAdd (bounded_const 0) (f1.mono (s2.trans s3)) _) (f2.mono s3) _)⟩
  -- The lanes against the raw lanes.
  refine Gives.bind (gives_foldlM' (fun _ (s : Aff E × Builder E) ↦ BuilderShape layout s.2 ∧
    r2.2.reads.size ≤ s.2.reads.size ∧ Bounded s.2.reads.size s.1) ?_
    ⟨hb2, le_rfl, bounded_affAdd (bounded_affAdd (bounded_const 0) ((bounded_getElem! hf1 2).mono hle2) _)
      ((bounded_getElem! hf1 3).mono hle2) _⟩) fun r3 ⟨hb3, hle3, hf3⟩ ↦ ?_
  · rintro pre ⟨⟨lane, raw⟩, l⟩ post ⟨lin, b⟩ hl ⟨hb, hle, hf⟩
    obtain ⟨hlane, hraw⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx (mem_of_split hl))
    dsimp only
    exact (read_shape hb (hT (.inr (.inr (.inl hlane)))) .t).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_shape h1 (allowed_raw hraw) .y).bind fun q2 ⟨h2, s2, f2⟩ ↦
        gives_pure ⟨h2, hle.trans (s1.trans s2), bounded_affAdd (bounded_affAdd (hf.mono (s1.trans s2))
          (f1.mono s2) _) f2 _⟩
  -- The quotient `Q_W`.
  refine (limbs_shape hb3 (fun c hc ↦ hT (.inr (.inr (.inr (.inl hc))))) .t).bind fun r4 ⟨hb4, hle4, hf4⟩ ↦ ?_
  -- The copy blocks.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E × Aff E) × Aff E × Builder E) ↦
    BuilderShape layout s.2.2 ∧ s.1.size = 1 + (layout.masks.zip layout.operands).zipIdx.length + pre.length ∧
    PairsBounded s.2.2.reads.size s.1 ∧ Bounded s.2.2.reads.size s.2.1) ?_
    ⟨hb4, by rw [hsize2, List.length_nil, Nat.add_zero], hp2.mono (hle3.trans hle4),
      bounded_affAdd (hf3.mono hle4) hf4 _⟩)
    fun r5 ⟨hb5, hsize5, hp5, hf5⟩ ↦ ?_
  · rintro pre ⟨X, x⟩ post ⟨pairs, lin, b⟩ hl ⟨hb, hsize, hp, hf⟩
    have hX : X ∈ layout.blocks := List.fst_mem_of_mem_zipIdx (mem_of_split hl)
    have hXT (c : Column) (hc : c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) : Allowed layout c :=
      hT (.inr (.inr (.inr (.inr (.inl ⟨X, hX, hc⟩)))))
    dsimp only
    refine (limbs_shape hb (fun c hc ↦ hXT c (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hc)))) .t).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_shape h1 (hXT _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _))))) .t).bind fun q2 ⟨h2, s2, f2⟩ ↦
      (limbs_shape h2 (fun c hc ↦ hXT c (List.mem_append_left _ (List.mem_append_right _ hc))) .t).bind
        fun q3 ⟨h3, s3, f3⟩ ↦
      (limbs_shape h3 (fun c hc ↦ hXT c (List.mem_append_right _ hc)) .t).bind fun q4 ⟨h4, s4, f4⟩ ↦
        gives_pure ⟨h4, by rw [Array.size_push, hsize, List.length_append, List.length_singleton, Nat.add_assoc],
          ?_, ?_⟩
    all_goals have t1 := s2.trans (s3.trans s4)
    · exact (hp.mono (s1.trans t1)).push (f2.mono (s3.trans s4)) (bounded_affAdd (bounded_const 0) (f1.mono t1) _)
    · exact bounded_affAdd (bounded_affAdd (bounded_affAdd (hf.mono (s1.trans t1)) (f1.mono t1) _)
        (f3.mono s4) _) f4 _
  -- The shuffle.
  refine (limbs_shape hb5 (fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inr (.inl hc))))))) .t).bind
    fun q6 ⟨h6, s6, f6⟩ ↦ (read_shape h6 (hT (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl)))))))) .t).bind
    fun q7 ⟨h7, s7, f7⟩ ↦ (fields_shape h7 .upper _ _ _).bind
    fun q8 ⟨h8, s8, f8⟩ ↦ (limbs_shape h8 (fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inr (.inr (.inr hc)))))))) .t).bind
    fun q9 ⟨h9, s9, f9⟩ ↦ ?_
  -- The pulls of the blocks.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E × E) × Builder E) ↦ BuilderShape layout s.2 ∧
    q9.2.reads.size ≤ s.2.reads.size ∧ ∀ p ∈ s.1.toList, Bounded s.2.reads.size p.1) ?_ ⟨h9, le_rfl, nofun⟩)
    fun r10 ⟨hb10, hle10, hf10⟩ ↦ ?_
  · rintro pre X post ⟨pulls, b⟩ hl ⟨hb, hle, hf⟩
    have hX := mem_of_split hl
    dsimp only
    refine (pulls_shape b X.offset X.vars).bind fun q hq ↦ ?_
    obtain ⟨hbq, sq⟩ := shape_of_pulled hb hq
    exact (limbs_shape hbq (fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inl ⟨X, hX, List.mem_append_left _
      (List.mem_append_right _ hc)⟩)))))) _).bind fun q' ⟨h', s', f'⟩ ↦
        gives_pure ⟨h', hle.trans (sq.trans s'), forall_push (fun p hp ↦ (hf p hp).mono (sq.trans s')) f'⟩
  -- The pull of the shuffle and the fields of the first half.
  refine (pulls_shape _ _ _).bind fun q11 h11 ↦ ?_
  obtain ⟨hb11, s11⟩ := shape_of_pulled hb10 h11
  refine (fields_shape hb11 .lower _ _ _).bind fun q12 ⟨h12, s12, f12⟩ ↦ ?_
  have t9 := hle10.trans (s11.trans s12)
  have t8 := s9.trans t9
  have t7 := s8.trans t8
  have t6 := s7.trans t7
  -- The pulls' forms, then the sums of the `b` of each block.
  refine Gives.bind (gives_foldlM' (fun _ (s : Aff E × Builder E) ↦ BuilderShape layout s.2 ∧
    q12.2.reads.size ≤ s.2.reads.size ∧ Bounded s.2.reads.size s.1) ?_
    ⟨h12, le_rfl, bounded_foldl _ _ _ (bounded_affAdd (bounded_affAdd (bounded_affAdd (hf5.mono (s6.trans t6))
      (f6.mono t6) _) (f8.mono t8) _) (f9.mono t9) _) fun f a ha hf ↦ bounded_affAdd hf
        (forall_push (fun p hp ↦ (hf10 p hp).mono (s11.trans s12)) f12 _ (List.of_mem_zip ha).1) _⟩)
    fun r13 ⟨hb13, hle13, hf13⟩ ↦ ?_
  · rintro pre X post ⟨lin, b⟩ hl ⟨hb, hle, hf⟩
    have hX := mem_of_split hl
    dsimp only
    exact (limbs_shape hb (fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inl ⟨X, hX, List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ hc))⟩)))))) .sum).bind fun q ⟨hq, sq, fq⟩ ↦
        gives_pure ⟨hq, hle.trans sq, bounded_affAdd (hf.mono sq) fq _⟩
  -- The sum of the `b` of the shuffle and the last pair.
  refine (limbs_shape hb13 (fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inr (.inl hc))))))) .sum).bind
    fun q14 ⟨h14, s14, f14⟩ ↦ gives_pure ⟨?_, fun p hp jk hjk ↦ ?_, h14.reads⟩
  · rw [Array.size_push, Array.size_push, hsize5, List.length_zipIdx, List.length_zipIdx]
    omega
  · have t := hle13.trans s14
    rw [Array.toList_push, Array.toList_push, List.mem_append, List.mem_append, List.mem_singleton,
      List.mem_singleton] at hp
    refine (List.mem_append.mp hjk).elim (fun hjk ↦ ?_) fun hjk ↦ ?_ <;> rcases hp with (hp | rfl) | rfl
    · exact (hp5 p hp).1.mono (s6.trans (t6.trans t)) jk hjk
    · exact f7.mono (t7.trans t) jk hjk
    · exact bounded_affAdd (hf13.mono s14) f14 _ jk hjk
    · exact (hp5 p hp).2.mono (s6.trans (t6.trans t)) jk hjk
    · exact bounded_affAdd (bounded_const 0) (f6.mono (t6.trans t)) _ jk hjk
    · exact absurd hjk List.not_mem_nil

end Pi1.Proof

end
