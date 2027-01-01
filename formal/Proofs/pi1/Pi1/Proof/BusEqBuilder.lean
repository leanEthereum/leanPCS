module

public import Pi1.Proof.BusEqSteps
public import Pi1.Proof.Combine

/-!
# The builder of the bus on `E`

The builder caches its pulls, its points and its reads. Each cache holds what the builder would make again (`Inv`).
A pull holds the digits at its offset, a point is `pointOf` of its place, and a read is its column at the point of its
place. So a cached read has the value `readAt` of its column at that point. A form of cached reads has its value at
any values of the reads that agree with the cache (`FormOk`), and so do the bus's pairs and linear form (`Partial`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-! ## The caches -/

section Caches

variable (layout : Layout) (draws : Draws E)

/-- The digits `w_0(t), …, w_most(t)` that `bus` takes, with `most = max G (m + 1)`. -/
def digitsAtT : List E := (List.range (max layout.gateVars (layout.records.vars + 1) + 1)).map (digitAt draws.t)

/-- A pull at offset `o` of `v` variables is the shuffle's or a block's. -/
def PullKey (o v : ℕ) : Prop :=
  (o = layout.records.offset ∧ v = layout.records.vars) ∨ ∃ X ∈ layout.blocks, o = X.offset ∧ v = X.vars

/-- The point that the builder makes at `at_` for a column of `v` variables. -/
def pointOf : At → ℕ → Point E
  | .t, v => .eq ((digitsAtT layout draws).take v)
  | .y, v => .eq (coordinatesAt draws.t v)
  | .pulls o, v => .eq ((List.range v).map (digitAt (draws.alpha + ofK (tag o))))
  | .upper, _ =>
    .eq ((List.range layout.records.vars).map (digitAt (draws.t + ofK (tag (2 ^ layout.records.vars)))) ++ [1])
  | .lower, _ =>
    .eq ((List.range layout.records.vars).map (digitAt (draws.alpha + ofK (tag layout.records.offset))) ++ [0])
  | .sum, _ => .sum

/-- A place where the builder can make a point. A pull's point needs a pull of the layout. -/
def PointKey : At → ℕ → Prop
  | .pulls o, v => PullKey layout o v
  | _, _ => True

/-- The builder's state apart from its reads. Its caches of pulls and points hold what it would make again. -/
structure PointsOk (b : Builder E) : Prop where
  layout_eq : b.layout = layout
  draws_eq : b.draws = draws
  w_eq : b.w = digitsAtT layout draws
  pulled : ∀ e ∈ b.pulled, ∃ v, PullKey layout e.1 v ∧
    e.2 = (List.range (v + 1)).map (digitAt (draws.alpha + ofK (tag e.1)))
  points : ∀ e ∈ b.points, b.list[e.2]? = some (pointOf layout draws e.1.1 e.1.2)

/-- **The builder's state.** Each cached read is its column at the point of its place. -/
structure Inv (b : Builder E) : Prop where
  points : PointsOk layout draws b
  index : ∀ e ∈ b.index, ∃ i, b.reads[e.2]? = some ⟨e.1.1, i⟩ ∧
    b.list[i]? = some (pointOf layout draws e.1.2 e.1.1.vars)

/-- `Builder.point` from `b` gives the index of the point `pointOf at_ v` and keeps the reads and the old points. -/
def PointPost (b : Builder E) (at_ : At) (v : ℕ) (r : ℕ × Builder E) : Prop :=
  PointsOk layout draws r.2 ∧ r.2.list[r.1]? = some (pointOf layout draws at_ v) ∧ r.2.index = b.index ∧
    r.2.reads = b.reads ∧ ∀ (i : ℕ) (q : Point E), b.list[i]? = some q → r.2.list[i]? = some q

variable {layout draws}

theorem mem_of_lookup_some {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {b : β}
    (h : l.lookup k = some b) : (k, b) ∈ l := by
  obtain ⟨_, _, rfl, _⟩ := List.lookup_eq_some_iff.mp h
  simp only [List.mem_append, List.mem_cons, true_or, or_true]

theorem pullKey_unique (hoff : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup) {o v v' : ℕ}
    (h : PullKey layout o v) (h' : PullKey layout o v') : v = v' := by
  obtain ⟨hrec, hblocks⟩ := List.nodup_cons.mp hoff
  rcases h with ⟨rfl, rfl⟩ | ⟨X, hX, rfl, rfl⟩ <;> rcases h' with ⟨ho, rfl⟩ | ⟨Y, hY, ho, rfl⟩
  · rfl
  · exact absurd (ho ▸ List.mem_map_of_mem hY) hrec
  · exact absurd (ho ▸ List.mem_map_of_mem hX) hrec
  · rw [List.inj_on_of_nodup_map hblocks hX hY ho]

theorem take_range_map (f : ℕ → E) (k n : ℕ) : ((List.range n).map f).take k = (List.range (min k n)).map f := by
  rw [← List.map_take, List.take_range]

variable (hoff : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup)
include hoff

/-- `Builder.pulls` at a pull of the layout gives its digits and keeps the caches. -/
theorem pulls_gives {b : Builder E} (hb : PointsOk layout draws b) {o v : ℕ} (hk : PullKey layout o v) :
    Gives (b.pulls o v : ChannelM m _) fun r ↦
      r.1 = (List.range (v + 1)).map (digitAt (draws.alpha + ofK (tag o))) ∧ PointsOk layout draws r.2 ∧
        r.2 = { b with pulled := r.2.pulled } := by
  unfold Builder.pulls
  cases h : b.pulled.lookup o with
  | some pulled =>
    obtain ⟨v', hk', hp⟩ := hb.pulled _ (mem_of_lookup_some h)
    exact gives_pure ⟨hp.trans (by rw [pullKey_unique hoff hk' hk]), hb, rfl⟩
  | none =>
    simp only [const_eq, add_eq, digits_eq, pure_bind]
    refine gives_pure ⟨by rw [hb.draws_eq], ⟨hb.layout_eq, hb.draws_eq, hb.w_eq, fun e he ↦ ?_, hb.points⟩, rfl⟩
    rcases List.mem_append.mp he with he | he
    · exact hb.pulled e he
    · rw [List.mem_singleton.mp he]; exact ⟨v, hk, by rw [hb.draws_eq]⟩

omit hoff in
theorem push_ok {b : Builder E} (hb : PointsOk layout draws b) (at_ : At) (v : ℕ) :
    PointPost layout draws b at_ v ((b.list.push (pointOf layout draws at_ v)).size - 1,
      { layout := b.layout, draws := b.draws, w := b.w, index := b.index,
        points := b.points ++ [((at_, v), (b.list.push (pointOf layout draws at_ v)).size - 1)],
        list := b.list.push (pointOf layout draws at_ v), pulled := b.pulled, reads := b.reads }) := by
  simp only [Array.size_push, Nat.add_sub_cancel]
  have hpush : ∀ i q, b.list[i]? = some q → (b.list.push (pointOf layout draws at_ v))[i]? = some q :=
    fun i q h ↦ by rw [Array.getElem?_push, ite_eq_right (lt_size_of_getElem? h).ne, h]
  have hnew : (b.list.push (pointOf layout draws at_ v))[b.list.size]? = some (pointOf layout draws at_ v) := by
    rw [Array.getElem?_push, ite_eq_left rfl]
  refine ⟨⟨hb.layout_eq, hb.draws_eq, hb.w_eq, hb.pulled, fun e he ↦ ?_⟩, hnew, rfl, rfl, hpush⟩
  rcases List.mem_append.mp he with he | he
  · exact hpush _ _ (hb.points e he)
  · rw [List.mem_singleton.mp he]; exact hnew

omit [LawfulMonad m] hoff in
theorem gives_push {b : Builder E} (hb : PointsOk layout draws b) {at_ : At} {v : ℕ} {p : Point E}
    (hp : p = pointOf layout draws at_ v) :
    Gives (pure ((b.list.push p).size - 1,
      { layout := b.layout, draws := b.draws, w := b.w, index := b.index,
        points := b.points ++ [((at_, v), (b.list.push p).size - 1)],
        list := b.list.push p, pulled := b.pulled, reads := b.reads }) : ChannelM m (ℕ × Builder E))
      (PointPost layout draws b at_ v) := by
  subst hp
  exact gives_pure (push_ok hb at_ v)

omit hoff in
theorem pointPost_of_pulled {b b' : Builder E} (h : b' = { b with pulled := b'.pulled }) {at_ : At} {v : ℕ}
    {r : ℕ × Builder E} (hr : PointPost layout draws b' at_ v r) : PointPost layout draws b at_ v r := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hr
  rw [h] at h3 h4 h5
  exact ⟨h1, h2, h3, h4, h5⟩

/-- `Builder.point` gives the index of `pointOf at_ v`. -/
theorem point_gives {b : Builder E} (hb : PointsOk layout draws b) {at_ : At} {v : ℕ}
    (hk : PointKey layout at_ v) : Gives (b.point at_ v : ChannelM m _) (PointPost layout draws b at_ v) := by
  unfold Builder.point
  cases h : b.points.lookup (at_, v) with
  | some point => exact gives_pure ⟨hb, hb.points _ (mem_of_lookup_some h), rfl, rfl, fun _ _ h ↦ h⟩
  | none =>
    have hl := hb.layout_eq
    have hd := hb.draws_eq
    subst hl hd
    simp only [const_eq, add_eq, zero_eq, one_eq, pure_bind]
    cases at_ with
    | t => exact gives_push hb (by rw [hb.w_eq]; rfl)
    | y => simp only [coordinates_eq, pure_bind]; exact gives_push hb rfl
    | pulls o =>
      exact (pulls_gives hoff hb hk).bind fun r ⟨h1, h2, h3⟩ ↦ (gives_push h2 (by
        rw [h1, take_range_map, min_eq_left (Nat.le_succ v)]; rfl)).mono fun _ ↦ pointPost_of_pulled h3
    | upper => simp only [digits_eq, pure_bind]; exact gives_push hb rfl
    | lower =>
      exact (pulls_gives hoff hb (.inl ⟨rfl, rfl⟩)).bind fun r ⟨h1, h2, h3⟩ ↦ (gives_push h2 (by
        rw [h1, take_range_map, min_eq_left (Nat.le_succ _)]; rfl)).mono fun _ ↦ pointPost_of_pulled h3
    | sum => exact gives_push hb rfl

end Caches

/-! ## Values of forms -/

/-- The value of a form at the values `R` of the reads. -/
def affValue (R : ℕ → E) (form : Aff E) : E := form.constant + (form.terms.map fun e ↦ e.2 * R e.1).sum

theorem affValue_affAdd (R : ℕ → E) (form other : Aff E) (k : E) (h : Ascending form.terms) :
    Ascending (affAdd form other k).terms ∧
      affValue R (affAdd form other k) = affValue R form + k * affValue R other := by
  obtain ⟨hasc, hsum⟩ := sum_foldl_insert R Prod.fst (fun e ↦ k * e.2) other.terms form.terms h
  refine ⟨hasc, ?_⟩
  rw [affValue, affValue, affValue, affAdd, hsum]
  simp only [mul_assoc, List.sum_map_mul_left]
  ring

section Values

variable (layout : Layout) (draws : Draws E) (S : ℕ → ℕ → E)

/-- The value of a read of `c` at the point of `at_`. -/
def readAt (c : Column) (at_ : At) : E :=
  ∑ i ∈ range (2 ^ c.vars), pointWeight (pointOf layout draws at_ c.vars) i * S c.stack (c.offset + i)

/-- The values `R` of the reads agree with the cache `idx`. -/
def ReadsOk (idx : List ((Column × At) × ℕ)) (R : ℕ → E) : Prop :=
  ∀ e ∈ idx, R e.2 = readAt layout draws S e.1.1 e.1.2

/-- A form in the order of its reads, with the value `v` at any values of the reads that agree with `idx`. -/
def FormOk (idx : List ((Column × At) × ℕ)) (form : Aff E) (v : E) : Prop :=
  Ascending form.terms ∧ ∀ R, ReadsOk layout draws S idx R → affValue R form = v

/-- The pairs' products and the linear form sum to `v` at any values of the reads that agree with `idx`. -/
def Partial (idx : List ((Column × At) × ℕ)) (pairs : Array (Aff E × Aff E)) (linear : Aff E) (v : E) : Prop :=
  Ascending linear.terms ∧ ∀ R, ReadsOk layout draws S idx R →
    (pairs.toList.map fun p ↦ affValue R p.1 * affValue R p.2).sum + affValue R linear = v

variable {layout draws S} {idx idx' : List ((Column × At) × ℕ)}

theorem formOk_mono (h : idx ⊆ idx') {form : Aff E} {v : E} (hf : FormOk layout draws S idx form v) :
    FormOk layout draws S idx' form v :=
  ⟨hf.1, fun R hR ↦ hf.2 R fun e he ↦ hR e (h he)⟩

theorem formOk_const (k : E) : FormOk layout draws S idx ⟨k, []⟩ k :=
  ⟨List.Pairwise.nil, fun _ _ ↦ by simp only [affValue, List.map_nil, List.sum_nil, add_zero]⟩

theorem formOk_read {c : Column} {at_ : At} {j : ℕ} (h : ((c, at_), j) ∈ idx) :
    FormOk layout draws S idx ⟨0, [(j, 1)]⟩ (readAt layout draws S c at_) :=
  ⟨List.pairwise_singleton _ _, fun R hR ↦ by
    simp only [affValue, List.map_cons, hR _ h, one_mul, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      zero_add]⟩

theorem formOk_affAdd {f g : Aff E} {v u : E} (k : E) (hf : FormOk layout draws S idx f v)
    (hg : FormOk layout draws S idx g u) : FormOk layout draws S idx (affAdd f g k) (v + k * u) := by
  refine ⟨(affValue_affAdd 0 f g k hf.1).1, fun R hR ↦ ?_⟩
  rw [(affValue_affAdd R f g k hf.1).2, hf.2 R hR, hg.2 R hR]

theorem partial_mono (h : idx ⊆ idx') {pairs : Array (Aff E × Aff E)} {linear : Aff E} {v : E}
    (hp : Partial layout draws S idx pairs linear v) : Partial layout draws S idx' pairs linear v :=
  ⟨hp.1, fun R hR ↦ hp.2 R fun e he ↦ hR e (h he)⟩

theorem partial_push {pairs : Array (Aff E × Aff E)} {linear x y : Aff E} {v vx vy : E}
    (hp : Partial layout draws S idx pairs linear v) (hx : FormOk layout draws S idx x vx)
    (hy : FormOk layout draws S idx y vy) : Partial layout draws S idx (pairs.push (x, y)) linear (v + vx * vy) := by
  refine ⟨hp.1, fun R hR ↦ ?_⟩
  rw [Array.toList_push, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton, hx.2 R hR,
    hy.2 R hR, ← hp.2 R hR]
  ring

theorem partial_add {pairs : Array (Aff E × Aff E)} {linear f : Aff E} {v u : E} (k : E)
    (hp : Partial layout draws S idx pairs linear v) (hf : FormOk layout draws S idx f u) :
    Partial layout draws S idx pairs (affAdd linear f k) (v + k * u) := by
  refine ⟨(affValue_affAdd 0 linear f k hp.1).1, fun R hR ↦ ?_⟩
  rw [(affValue_affAdd R linear f k hp.1).2, hf.2 R hR, ← hp.2 R hR]
  ring

/-! ## Reads and limbs -/

variable (hoff : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup)
include hoff

/-- **`Builder.read`** gives a form of one cached read of `c` at `at_`, and keeps the cache. -/
theorem read_gives (S : ℕ → ℕ → E) {b : Builder E} (hb : Inv layout draws b) (c : Column) {at_ : At}
    (hk : PointKey layout at_ c.vars) :
    Gives (b.read c at_ : ChannelM m _) fun r ↦ Inv layout draws r.2 ∧ b.index ⊆ r.2.index ∧
      FormOk layout draws S r.2.index r.1 (readAt layout draws S c at_) := by
  unfold Builder.read
  cases h : b.index.lookup (c, at_) with
  | some j =>
    obtain ⟨i, hj, -⟩ := hb.index _ (mem_of_lookup_some h)
    have hne : (j == b.reads.size) = false := beq_false_of_ne (lt_size_of_getElem? hj).ne
    simp only [zero_eq, one_eq, pure_bind, Option.getD_some, hne, Bool.false_eq_true, ↓reduceIte]
    exact gives_pure ⟨hb, List.Subset.refl _, formOk_read (mem_of_lookup_some h)⟩
  | none =>
    simp only [zero_eq, one_eq, pure_bind, Option.getD_none, beq_self_eq_true, ↓reduceIte]
    have hp := hb.points
    refine (point_gives hoff (b := { b with index := b.index ++ [((c, at_), b.reads.size)] })
      ⟨hp.layout_eq, hp.draws_eq, hp.w_eq, hp.pulled, hp.points⟩ hk).bind fun r ⟨hr, hpt, hidx, hreads, hext⟩ ↦
        gives_pure ⟨⟨⟨hr.layout_eq, hr.draws_eq, hr.w_eq, hr.pulled, hr.points⟩, fun e he ↦ ?_⟩, fun e he ↦ ?_,
          formOk_read ?_⟩
    · rw [hidx] at he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨i, hi, hl⟩ := hb.index e he
        refine ⟨i, ?_, hext i _ hl⟩
        rw [Array.getElem?_push, hreads, ite_eq_right (lt_size_of_getElem? hi).ne]
        exact hi
      · rw [List.mem_singleton.mp he]
        exact ⟨r.1, by rw [Array.getElem?_push, hreads, ite_eq_left rfl], hpt⟩
    · rw [hidx]; exact List.mem_append_left _ he
    · rw [hidx]; exact List.mem_append_right _ (List.mem_singleton_self _)

/-- **`Builder.limbs`** gives a form of value `Σ_j y^j c_j` read at `at_`. -/
theorem limbs_gives (S : ℕ → ℕ → E) {b : Builder E} (hb : Inv layout draws b) (limbs : List Column) {at_ : At}
    (hk : ∀ c ∈ limbs, PointKey layout at_ c.vars) :
    Gives (b.limbs limbs at_ : ChannelM m _) fun r ↦ Inv layout draws r.2 ∧ b.index ⊆ r.2.index ∧
      FormOk layout draws S r.2.index r.1
        (limbs.zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * readAt layout draws S cj.1 at_).sum := by
  unfold Builder.limbs
  simp only [zero_eq, affAdd_eq, const_eq, pure_bind]
  refine gives_foldlM (fun pre s ↦ Inv layout draws s.2 ∧ b.index ⊆ s.2.index ∧ FormOk layout draws S s.2.index s.1
    (pre.map fun cj ↦ yPowers.getD cj.2 0 * readAt layout draws S cj.1 at_).sum) ?_
    ⟨hb, List.Subset.refl _, formOk_const 0⟩ ?_
  swap
  · exact fun _ ↦ id
  rintro pre ⟨c, j⟩ post ⟨aff, b'⟩ hl ⟨hb', hsub, hf⟩
  have hc : c ∈ limbs := List.fst_mem_of_mem_zipIdx (mem_of_split hl)
  refine (read_gives hoff S hb' c (hk c hc)).bind fun r ⟨hr, hsub', hfr⟩ ↦ gives_pure
    ⟨hr, List.Subset.trans hsub hsub', ?_⟩
  rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  have hy : yPowers[j]! = yPowers.getD j 0 := by
    rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    rfl
  rw [← hy]
  exact formOk_affAdd _ (formOk_mono hsub' hf) hfr

end Values

end Pi1.Proof

end
