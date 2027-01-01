module

public import Pi1.Proof.BusEqValues
public import Pi1.Proof.Parts.Pi1

/-!
# The points of the bus

Each read of the bus is at a point with one coordinate for each variable of its column (`bus_points`). A read at `t`
takes the first digits of `t`, and these cover each column that the bus reads at `t`. A read of the record table at
the upper or lower point takes `m + 1` coordinates, which are the variables of its column (`ReadFits`). The builder
keeps its points and the length of the point of each read (`PointsFit`).
-/

@[expose] public section

namespace Pi1.Proof.Knowledge

open LeanVM.Parameters Spec.Pi1 Pi1.Statement Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

section Steps

variable {m : Type → Type} [Monad m] [LawfulMonad m] (layout : Layout) (draws : Draws E)

/-- The builder can make the point of a read of `c` at `at_`, with one coordinate for each variable of `c`. -/
def ReadFits : At → Column → Prop
  | .t, c => c.vars ≤ max layout.gateVars (layout.records.vars + 1) + 1
  | .pulls o, c => PullKey layout o c.vars
  | .upper, c | .lower, c => c.vars = layout.records.vars + 1
  | .y, _ | .sum, _ => True

/-- The builder's caches hold what it would make again, and each read is at a point with one coordinate for each
variable of its column. -/
structure PointsFit (b : Builder E) : Prop where
  points : PointsOk layout draws b
  reads : ∀ r ∈ b.reads.toList, ∃ q, b.list[r.point]? = some q ∧ ∀ p, q = .eq p → p.length = r.column.vars

variable {layout draws}

theorem ReadFits.key {at_ : At} {c : Column} (h : ReadFits layout at_ c) : PointKey layout at_ c.vars := by
  cases at_ <;> first | exact h | trivial

theorem ReadFits.length {at_ : At} {c : Column} (h : ReadFits layout at_ c) (p : List E)
    (hp : pointOf layout draws at_ c.vars = .eq p) : p.length = c.vars := by
  cases at_ <;> cases hp
  · rw [List.length_take, digitsAtT, List.length_map, List.length_range]
    exact min_eq_left h
  · simp only [coordinatesAt, functionals, List.length_map, List.length_range]
  · rw [List.length_map, List.length_range]
  all_goals rw [List.length_append, List.length_map, List.length_range, h]; rfl

variable (hoff : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup)
include hoff

/-- `Builder.pulls` keeps the builder's points and reads. -/
theorem pulls_fits {b : Builder E} (hb : PointsFit layout draws b) {o v : ℕ} (hk : PullKey layout o v) :
    Gives (b.pulls o v : ChannelM m _) fun r ↦ PointsFit layout draws r.2 :=
  (pulls_gives hoff hb.points hk).mono fun r ⟨_, h2, h3⟩ ↦ ⟨h2, by rw [h3]; exact hb.reads⟩

/-- **`Builder.read`** of a column that fits its point keeps the lengths of the points of the reads. -/
theorem read_fits {b : Builder E} (hb : PointsFit layout draws b) {c : Column} {at_ : At}
    (hc : ReadFits layout at_ c) : Gives (b.read c at_ : ChannelM m _) fun r ↦ PointsFit layout draws r.2 := by
  unfold Builder.read
  simp only [zero_eq, one_eq, pure_bind]
  split
  · have hp := hb.points
    refine (point_gives hoff (b := { b with index := b.index ++ [((c, at_), b.reads.size)] })
      ⟨hp.layout_eq, hp.draws_eq, hp.w_eq, hp.pulled, hp.points⟩ hc.key).bind fun r ⟨hr, hpt, _, hreads, hext⟩ ↦
        gives_pure ⟨⟨hr.layout_eq, hr.draws_eq, hr.w_eq, hr.pulled, hr.points⟩, fun q hq ↦ ?_⟩
    rw [Array.toList_push, hreads] at hq
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨x, hx, hl⟩ := hb.reads q hq
      exact ⟨x, hext _ _ hx, hl⟩
    · rw [List.mem_singleton.mp hq]
      exact ⟨_, hpt, hc.length⟩
  · exact gives_pure hb

/-- **`Builder.limbs`** of columns that fit their point keeps the lengths of the points of the reads. -/
theorem limbs_fits {b : Builder E} (hb : PointsFit layout draws b) {limbs : List Column} {at_ : At}
    (hc : ∀ c ∈ limbs, ReadFits layout at_ c) :
    Gives (b.limbs limbs at_ : ChannelM m _) fun r ↦ PointsFit layout draws r.2 := by
  unfold Builder.limbs
  simp only [zero_eq, affAdd_eq, const_eq, pure_bind]
  refine gives_foldlM (fun _ s ↦ PointsFit layout draws s.2) ?_ hb fun _ ↦ id
  rintro _ ⟨c, _⟩ _ _ hl hs
  exact (read_fits hoff hs (hc c (List.fst_mem_of_mem_zipIdx (mem_of_split hl)))).bind fun _ h ↦ gives_pure h

/-- The form of the record table's fields at `at_` keeps the lengths of the points of the reads. -/
theorem fields_fits {b : Builder E} (hb : PointsFit layout draws b) {at_ : At} (k₁ k₂ k₃ : E)
    (hc : ∀ c ∈ layout.records.lev :: layout.records.fields.flatten, ReadFits layout at_ c) :
    Gives ((b.read layout.records.lev at_ : ChannelM m (Aff E × Builder E)) >>= fun r ↦
      r.2.limbs layout.records.fields[0]! at_ >>= fun r' ↦ r'.2.limbs layout.records.fields[1]! at_ >>= fun r'' ↦
        pure (affAdd (affAdd (affAdd (Aff.ofConstant 1) r.1 k₁) r'.1 k₂) r''.1 k₃, r''.2))
      fun s ↦ PointsFit layout draws s.2 := by
  have hf (k : ℕ) (c : Column) (h : c ∈ layout.records.fields[k]!) :=
    hc c (List.mem_cons_of_mem _ (mem_flatten_of_mem_getElem! h))
  exact (read_fits hoff hb (hc _ List.mem_cons_self)).bind fun _ h1 ↦ (limbs_fits hoff h1 (hf 0)).bind
    fun _ h2 ↦ (limbs_fits hoff h2 (hf 1)).bind fun _ h3 ↦ gives_pure h3

end Steps

/-- **Each point of the bus has one coordinate for each variable of its reads' columns.** -/
theorem bus_points (layout : Layout) (ports : List E) (draws : Draws E) (hfits : LayoutFits layout) {b : Bus E}
    (hb : (bus layout ports draws : Spec.Transcript.ChannelM Id (Bus E)) = pure b) :
    ∀ r ∈ b.reads.toList, ∀ p, b.points.getD r.point .sum = .eq p → p.length = r.column.vars := by
  suffices h : Gives (bus layout ports draws : ChannelM Id (Bus E)) fun b ↦
      ∀ r ∈ b.reads.toList, ∃ q, b.points[r.point]? = some q ∧ ∀ p, q = .eq p → p.length = r.column.vars by
    obtain ⟨b', hb', h⟩ := h
    obtain rfl : b' = b := Option.some.inj (congrArg runPure (hb'.symm.trans hb))
    intro r hr p hp
    obtain ⟨q, hq, hl⟩ := h r hr
    rw [Array.getD_eq_getD_getElem?, hq, Option.getD_some] at hp
    exact hl p hp
  have hoff := hfits.offsets
  have hT {c : Column} (h : c ∈ layout.operands.flatten ∨ c ∈ layout.masks ∨ c ∈ layout.lanes ∨
      c ∈ layout.quotient ∨ (∃ X ∈ layout.blocks, c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) ∨
      c ∈ layout.records.b ∨ c = layout.records.ord ∨ c ∈ layout.records.q) : ReadFits layout .t c :=
    hfits.digits c (mem_columnsAtT.mpr h)
  unfold bus
  simp only [const_eq, add_eq, mul_eq, zero_eq, one_eq, square_eq, pure_bind, digits_eq, powers_eq, ratio_eq,
    others_eq, affAdd_eq, Aff.scaled, List.mapM_pure, sumMap_pure, foldlM_pure']
  -- The operands of the gate.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E) × Builder E) ↦ PointsFit layout draws s.2) ?_
    ⟨(inv_init layout draws).points, nofun⟩) fun _ hb1 ↦ ?_
  · rintro _ x _ _ hl hs
    exact (limbs_fits hoff hs fun c hc ↦ hT (.inl (List.mem_flatten.mpr ⟨x, mem_of_split hl, hc⟩))).bind
      fun _ h ↦ gives_pure h
  -- The masks.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E × Aff E) × Builder E) ↦ PointsFit layout draws s.2) ?_
    hb1) fun _ hb2 ↦ ?_
  · rintro _ ⟨⟨mask, operand⟩, _⟩ _ _ hl hs
    obtain ⟨hmask, hoperand⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx (mem_of_split hl))
    have hop (i : ℕ) : ReadFits layout .t operand[i]! :=
      getElem!_vars (fun c hc ↦ hT (.inl (List.mem_flatten.mpr ⟨operand, hoperand, hc⟩))) i
    dsimp only
    exact (read_fits hoff hs (hop 1)).bind fun _ h1 ↦ (read_fits hoff h1 (hop 2)).bind fun _ h2 ↦
      (read_fits hoff h2 (hT (.inr (.inl hmask)))).bind fun _ h3 ↦ gives_pure h3
  -- The lanes against the raw lanes.
  refine Gives.bind (gives_foldlM' (fun _ (s : Aff E × Builder E) ↦ PointsFit layout draws s.2) ?_ hb2)
    fun _ hb3 ↦ ?_
  · rintro _ ⟨⟨lane, _⟩, _⟩ _ _ hl hs
    obtain ⟨hlane, -⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx (mem_of_split hl))
    dsimp only
    exact (read_fits hoff hs (hT (.inr (.inr (.inl hlane))))).bind fun _ h1 ↦
      (read_fits hoff h1 (at_ := .y) trivial).bind fun _ h2 ↦ gives_pure h2
  -- The quotient `Q_W`.
  refine (limbs_fits hoff hb3 fun c hc ↦ hT (.inr (.inr (.inr (.inl hc))))).bind fun _ hb4 ↦ ?_
  -- The copy blocks.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E × Aff E) × Aff E × Builder E) ↦
    PointsFit layout draws s.2.2) ?_ hb4) fun _ hb5 ↦ ?_
  · rintro _ ⟨X, _⟩ _ _ hl hs
    have hX : X ∈ layout.blocks := List.fst_mem_of_mem_zipIdx (mem_of_split hl)
    have hXT {c : Column} (hc : c ∈ X.b ∨ c = X.sigma ∨ c ∈ X.value ∨ c ∈ X.q) : ReadFits layout .t c :=
      hT (.inr (.inr (.inr (.inr (.inl ⟨X, hX, by simpa only [List.mem_append, List.mem_singleton, or_assoc]⟩)))))
    dsimp only
    exact (limbs_fits hoff hs fun c hc ↦ hXT (.inl hc)).bind fun _ h1 ↦
      (read_fits hoff h1 (hXT (.inr (.inl rfl)))).bind fun _ h2 ↦
      (limbs_fits hoff h2 fun c hc ↦ hXT (.inr (.inr (.inl hc)))).bind fun _ h3 ↦
      (limbs_fits hoff h3 fun c hc ↦ hXT (.inr (.inr (.inr hc)))).bind fun _ h4 ↦ gives_pure h4
  -- The shuffle.
  refine (limbs_fits hoff hb5 fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inr (.inl hc))))))).bind fun _ h6 ↦
    (read_fits hoff h6 (hT (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))).bind fun _ h7 ↦
    (fields_fits hoff h7 (at_ := .upper) _ _ _ hfits.records).bind fun _ h8 ↦
    (limbs_fits hoff h8 fun c hc ↦ hT (.inr (.inr (.inr (.inr (.inr (.inr (.inr hc)))))))).bind fun _ h9 ↦ ?_
  -- The pulls of the blocks.
  refine Gives.bind (gives_foldlM' (fun _ (s : Array (Aff E × E) × Builder E) ↦ PointsFit layout draws s.2) ?_ h9)
    fun _ hb10 ↦ ?_
  · rintro _ X _ _ hl hs
    have hX := mem_of_split hl
    exact (pulls_fits hoff hs (.inr ⟨X, hX, rfl, rfl⟩)).bind fun _ h ↦ (limbs_fits hoff h (at_ := .pulls X.offset)
      fun c hc ↦ .inr ⟨X, hX, rfl, (hfits.blocks X hX).2 c hc⟩).bind fun _ h' ↦ gives_pure h'
  -- The pull of the shuffle and the fields of the first half.
  refine (pulls_fits hoff hb10 (.inl ⟨rfl, rfl⟩)).bind fun _ h11 ↦
    (fields_fits hoff h11 (at_ := .lower) _ _ _ hfits.records).bind fun _ h12 ↦ ?_
  -- The sums of the `b` of each block and of the shuffle.
  refine Gives.bind (gives_foldlM' (fun _ (s : Aff E × Builder E) ↦ PointsFit layout draws s.2) ?_ h12)
    fun _ hb13 ↦ ?_
  · rintro _ _ _ _ _ hs
    exact (limbs_fits hoff hs (at_ := .sum) fun _ _ ↦ trivial).bind fun _ h ↦ gives_pure h
  exact (limbs_fits hoff hb13 (at_ := .sum) fun _ _ ↦ trivial).bind fun _ h14 ↦ gives_pure h14.reads

end Pi1.Proof.Knowledge

end
