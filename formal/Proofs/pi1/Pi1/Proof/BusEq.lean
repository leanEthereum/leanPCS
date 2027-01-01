module

public import Pi1.Proof.BusEqValues

/-!
# The bus is the identities at `t`

On `E` each step of `bus` is `pure`, and the builder keeps its caches (`Inv`). The gate's pairs and forms have the
value of `I_0`, each block's that of `η^(1+X) I_X`, the shuffle's that of `η^(1+B) I_T`, and the pulls, the sums and
the ports that of `η^(2+B) I_glob` (`Partial`). The last pair `(linear, 1)` adds the linear form, so the pairs'
products sum to the identities (`busEq`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

/-! ## The terms of the identities -/

section Terms

variable (S : ℕ → ℕ → E) (layout : Layout) (draws : Draws E)

/-- The gate `a b + c + d` of `I_0`. -/
def gateStart : E :=
  limbsAt S (layout.operands.getD 0 []) draws.t * limbsAt S (layout.operands.getD 1 []) draws.t +
    limbsAt S (layout.operands.getD 2 []) draws.t + limbsAt S (layout.operands.getD 3 []) draws.t

/-- The term of mask `x` in `I_0`. -/
def maskTerm (e : (Column × Limbs) × ℕ) : E :=
  polyAt S e.1.1 draws.t * (draws.gamma ^ (1 + 2 * e.2) * polyAt S (e.1.2.getD 1 default) draws.t +
    draws.gamma ^ (2 + 2 * e.2) * polyAt S (e.1.2.getD 2 default) draws.t)

/-- The term of lane `l` in `I_0`. -/
def laneTerm (e : (Column × Column) × ℕ) : E :=
  draws.gamma ^ (9 + e.2) * (∏ j ∈ Ico (layout.packs.log + 4) layout.gateVars, (1 + digitAt draws.t j)) *
    (polyAt S e.1.1 draws.t + valuesAt S e.1.2 draws.t)

/-- The term `η^(1+x) I_X` of block `x`. -/
def blockTerm (e : Block × ℕ) : E := draws.eta ^ (1 + e.2) * blockIdentity S draws e.1

/-- The term of the pull of block `x` in `I_glob`. -/
def pullTerm (e : Block × ℕ) : E :=
  limbsAt S e.1.value (draws.alpha + ofK (tag e.1.offset)) * others layout draws e.2

/-- The term of port `j` in `I_glob`. -/
def portTerm (e : ℕ × E) : E :=
  e.2 * (others layout draws (layout.blocks.length + 1 + 2 * e.1) +
    others layout draws (layout.blocks.length + 2 + 2 * e.1))

/-- The point of the record table's first half at the shuffle's pulls. -/
def lowerPoint : List E :=
  (List.range layout.records.vars).map (digitAt (draws.alpha + ofK (tag layout.records.offset))) ++ [0]

theorem gateIdentity_eq : gateIdentity S layout draws = gateStart S layout draws +
    ((layout.masks.zip layout.operands).zipIdx.map (maskTerm S draws)).sum +
    ((layout.lanes.zip layout.raw).zipIdx.map (laneTerm S layout draws)).sum +
    digitAt draws.t layout.gateVars * limbsAt S layout.quotient draws.t := by
  cases draws; rfl

theorem globalIdentity_eq (ports : List E) : globalIdentity S layout draws ports =
    (layout.blocks.zipIdx.map (pullTerm S layout draws)).sum +
      fieldsAt S layout draws (lowerPoint layout draws) * others layout draws layout.blocks.length +
      (denominators layout draws).prod *
        ((layout.blocks.map fun X ↦ limbsSum S X.b).sum + limbsSum S layout.records.b) +
      (((List.range layout.ports.length).zip ports).map (portTerm layout draws)).sum := rfl

end Terms

/-! ## The denominators and the ports -/

section Global

variable {S : ℕ → ℕ → E} {layout : Layout} {draws : Draws E}

theorem others_list : (List.range (denominators layout draws).length).map (fun i ↦
    ((denominators layout draws).take i).prod * ((denominators layout draws).drop (i + 1)).prod) =
      (List.range (denominators layout draws).length).map (others layout draws) :=
  List.map_congr_left fun i _ ↦ (prod_zipIdx_ite_eq _ 0 i (Nat.zero_le i)).symm

theorem others_all : ((List.range (denominators layout draws).length).map (others layout draws))[0]! *
    (denominators layout draws)[0]! = (denominators layout draws).prod := by
  have h0 : 0 < (denominators layout draws).length := by
    rw [length_denominators]
    exact Nat.add_pos_left (Nat.succ_pos _) _
  rw [getElem!_range_map _ h0, getElem!_eq_getD]
  exact others_mul draws h0

/-- The pulls' forms times the products of the others sum to the pulls' part of `I_glob`. -/
theorem zip_others_sum (k fl : E) :
    ((((layout.blocks.map fun X ↦ limbsAt S X.value (draws.alpha + ofK (tag X.offset))) ++ [fl]).zip
      ((List.range (denominators layout draws).length).map (others layout draws))).map fun x ↦ k * x.2 * x.1).sum =
    k * ((layout.blocks.zipIdx.map (pullTerm S layout draws)).sum + fl * others layout draws layout.blocks.length) := by
  rw [List.range_eq_range', zip_range_map (others layout draws) _ 0 _ (by
      rw [List.length_append, List.length_map, List.length_singleton, length_denominators]; omega),
    List.zipIdx_append, List.zipIdx_map, List.zipIdx_singleton]
  simp only [List.map_append, List.map_map, List.sum_append, List.map_singleton, List.sum_singleton,
    List.length_map, zero_add, mul_add]
  rw [← List.sum_map_mul_left]
  refine congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun e _ ↦ ?_)) (by ring)
  simp only [Function.comp, Prod.map, id, pullTerm]
  ring

theorem getElem!_drop_range_map (f : ℕ → E) {i k n : ℕ} (h : k + i < n) :
    (((List.range n).map f).drop k)[i]! = f (k + i) := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_drop, List.getElem?_map, List.getElem?_range h]
  rfl

/-- The ports' terms of `bus` are those of `I_glob`. -/
theorem ports_value (ports : List E) :
    KeccakVmProofs.UniStatement.esum (((List.range ((((List.range (denominators layout draws).length).map
        (others layout draws)).drop (layout.blocks.length + 1)).length / 2)).zip ports).map fun a ↦
      a.2 * ((((List.range (denominators layout draws).length).map (others layout draws)).drop
          (layout.blocks.length + 1))[2 * a.1]! +
        (((List.range (denominators layout draws).length).map (others layout draws)).drop
          (layout.blocks.length + 1))[2 * a.1 + 1]!)) =
    (((List.range layout.ports.length).zip ports).map (portTerm layout draws)).sum := by
  have hn := length_denominators (layout := layout) draws
  rw [esum_eq_sum, List.length_drop, List.length_map, List.length_range, hn,
    show layout.blocks.length + 1 + 2 * layout.ports.length - (layout.blocks.length + 1) = 2 * layout.ports.length
      by omega, Nat.mul_div_cancel_left _ two_pos]
  refine congrArg List.sum (List.map_congr_left fun a ha ↦ ?_)
  have hj := List.mem_range.mp (List.of_mem_zip ha).1
  rw [getElem!_drop_range_map _ (show layout.blocks.length + 1 + 2 * a.1 < _ by omega),
    getElem!_drop_range_map _ (show layout.blocks.length + 1 + (2 * a.1 + 1) < _ by omega),
    show layout.blocks.length + 1 + (2 * a.1 + 1) = layout.blocks.length + 2 + 2 * a.1 by omega]
  rfl

/-- The bus's pairs with the last pair `(linear, 1)` sum to the value of `Partial`. -/
theorem final_sum {b : Builder E} (hb : Inv layout draws b) {pairs : Array (Aff E × Aff E)} {linear : Aff E} {v : E}
    (hp : Partial layout draws S b.index pairs linear v) :
    ∑ s ∈ range (pairs.push (linear, Aff.ofConstant 1)).size,
      pairForm ⟨b.list, b.reads, pairs.push (linear, Aff.ofConstant 1)⟩ S 0 s *
        pairForm ⟨b.list, b.reads, pairs.push (linear, Aff.ofConstant 1)⟩ S 1 s = v := by
  refine (sum_pairForm (S := S) ⟨b.list, b.reads, pairs.push (linear, Aff.ofConstant 1)⟩).trans ?_
  have h := hp.2 _ (readsOk_bus hb (pairs.push (linear, Aff.ofConstant 1)))
  rw [Array.toList_push, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
  rw [← h]
  simp only [formValue, Aff.ofConstant, List.map_nil, List.sum_nil, add_zero, mul_one, affValue]

end Global

/-! ## The bus -/

/-- **The bus is the identities at `t`.** -/
theorem busEq : BusEq := by
  intro m _ _ layout ports draws S hfits hmasks
  have hoff := hfits.offsets
  have hT (c : Column) (hc : c ∈ columnsAtT layout) : readAt layout draws S c .t = polyAt S c draws.t :=
    readAt_t S (hfits.digits c hc)
  have hmost := Nat.le_max_left layout.gateVars (layout.records.vars + 1)
  have hmost' := Nat.le_max_right layout.gateVars (layout.records.vars + 1)
  show Gives _ _
  unfold bus
  simp only [const_eq, add_eq, mul_eq, zero_eq, one_eq, square_eq, pure_bind, digits_eq, powers_eq, ratio_eq,
    others_eq, affAdd_eq, Aff.scaled, List.mapM_pure, sumMap_pure, foldlM_pure']
  rw [getElem!_range_map (fun x ↦ draws.eta ^ x) (show 1 + layout.blocks.length < layout.blocks.length + 3 by omega),
    getElem!_range_map (fun x ↦ draws.eta ^ x) (show 2 + layout.blocks.length < layout.blocks.length + 3 by omega),
    getElem!_range_map (digitAt draws.t) (show layout.gateVars < max layout.gateVars (layout.records.vars + 1) + 1
      by omega),
    getElem!_range_map (digitAt draws.t) (show layout.records.vars < max layout.gateVars (layout.records.vars + 1) + 1
      by omega),
    ratio_value draws.t (show layout.gateVars ≤ max layout.gateVars (layout.records.vars + 1) + 1 by omega)]
  -- The operands of the gate.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E) × Builder E) ↦ Inv layout draws s.2 ∧
    List.Forall₂ (fun f L ↦ FormOk layout draws S s.2.index f (limbsAt S L draws.t)) s.1.toList pre) ?_
    ⟨inv_init layout draws, .nil⟩) fun r1 ⟨hb1, hf1⟩ ↦ ?_
  · rintro pre L post ⟨ops, b⟩ hl ⟨hb, hf⟩
    have hL := mem_of_split hl
    refine (limbs_gives hoff S hb L (at_ := .t) fun _ _ ↦ trivial).bind fun r ⟨hr, hs, hfr⟩ ↦ gives_pure ⟨hr, ?_⟩
    rw [Array.toList_push]
    exact List.rel_append (hf.imp fun _ _ h ↦ formOk_mono hs h) (.cons (hfr.congr (limbs_poly S fun c hc ↦
      hT c (mem_columnsAtT.mpr (.inl (List.mem_flatten.mpr ⟨L, hL, hc⟩))))) .nil)
  have hop (i : ℕ) : FormOk layout draws S r1.2.index r1.1[i]! (limbsAt S (layout.operands.getD i []) draws.t) := by
    rw [← Array.getElem!_toList]
    exact formOk_getElem! rfl hf1 i
  -- The masks.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E × Aff E) × Builder E) ↦ Inv layout draws s.2 ∧
    r1.2.index ⊆ s.2.index ∧ Partial layout draws S s.2.index s.1
      (affAdd (affAdd (Aff.ofConstant 0) r1.1[2]! 1) r1.1[3]! 1)
      (gateStart S layout draws + (pre.map (maskTerm S draws)).sum)) ?_
    ⟨hb1, List.Subset.refl _, (partial_add 1 (partial_add 1 (partial_push partial_empty (hop 0) (hop 1)) (hop 2))
      (hop 3)).congr (by simp only [gateStart, List.map_nil, List.sum_nil]; ring)⟩) fun r2 ⟨hb2, hs2, hp2⟩ ↦ ?_
  · rintro pre ⟨⟨mask, operand⟩, x⟩ post ⟨pairs, b⟩ hl ⟨hb, hs, hp⟩
    have he := mem_of_split hl
    have hx : x < 4 := by
      have := (List.mem_zipIdx' he).1
      rw [List.length_zip] at this
      omega
    obtain ⟨hmask, hoperand⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx he)
    have hvars := getElem!_vars fun c hc ↦
      hfits.digits c (mem_columnsAtT.mpr (.inl (List.mem_flatten.mpr ⟨operand, hoperand, hc⟩)))
    dsimp only
    refine (read_gives hoff S hb operand[1]! (at_ := .t) trivial).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_gives hoff S h1 operand[2]! (at_ := .t) trivial).bind fun q2 ⟨h2, s2, f2⟩ ↦
      (read_gives hoff S h2 mask (at_ := .t) trivial).bind fun q3 ⟨h3, s3, f3⟩ ↦
        gives_pure ⟨h3, List.Subset.trans hs (List.Subset.trans s1 (List.Subset.trans s2 s3)), ?_⟩
    refine (partial_push (partial_mono (List.Subset.trans s1 (List.Subset.trans s2 s3)) hp) f3
      (formOk_affAdd _ (formOk_affAdd _ (formOk_const 0) (formOk_mono (List.Subset.trans s2 s3) f1))
        (formOk_mono s3 f2))).congr ?_
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      getElem!_range_map _ (show 1 + 2 * x < 9 + layout.lanes.length by omega),
      getElem!_range_map _ (show 1 + 2 * x + 1 < 9 + layout.lanes.length by omega), readAt_t S (hvars 1),
      readAt_t S (hvars 2), hT mask (mem_columnsAtT.mpr (.inr (.inl hmask)))]
    simp only [maskTerm, getElem!_eq_getD]
    ring
  -- The lanes against the raw lanes.
  refine Gives.bind (gives_foldlM' (fun pre (s : Aff E × Builder E) ↦ Inv layout draws s.2 ∧
    r2.2.index ⊆ s.2.index ∧ Partial layout draws S s.2.index r2.1 s.1 (gateStart S layout draws +
      ((layout.masks.zip layout.operands).zipIdx.map (maskTerm S draws)).sum +
      (pre.map (laneTerm S layout draws)).sum)) ?_
    ⟨hb2, List.Subset.refl _, hp2.congr (by simp only [List.map_nil, List.sum_nil, add_zero])⟩)
    fun r3 ⟨hb3, hs3, hp3⟩ ↦ ?_
  · rintro pre ⟨⟨lane, raw⟩, l⟩ post ⟨lin, b⟩ hl ⟨hb, hs, hp⟩
    have he := mem_of_split hl
    have hl' : l < layout.lanes.length := by
      have := (List.mem_zipIdx' he).1
      rw [List.length_zip] at this
      omega
    obtain ⟨hlane, -⟩ := List.of_mem_zip (List.fst_mem_of_mem_zipIdx he)
    dsimp only
    refine (read_gives hoff S hb lane (at_ := .t) trivial).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_gives hoff S h1 raw (at_ := .y) trivial).bind fun q2 ⟨h2, s2, f2⟩ ↦
        gives_pure ⟨h2, List.Subset.trans hs (List.Subset.trans s1 s2), ?_⟩
    refine (partial_add _ (partial_add _ (partial_mono (List.Subset.trans s1 s2) hp) (formOk_mono s2 f1)) f2).congr ?_
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      getElem!_range_map _ (show 9 + l < 9 + layout.lanes.length by omega),
      hT lane (mem_columnsAtT.mpr (.inr (.inr (.inl hlane)))), readAt_y]
    simp only [laneTerm]
    ring
  -- The quotient `Q_W`.
  refine (limbs_gives hoff S hb3 layout.quotient (at_ := .t) fun _ _ ↦ trivial).bind fun r4 ⟨hb4, hs4, hf4⟩ ↦ ?_
  have hq (c : Column) (hc : c ∈ layout.quotient) := hT c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inl hc)))))
  -- The copy blocks.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E × Aff E) × Aff E × Builder E) ↦
    Inv layout draws s.2.2 ∧ r4.2.index ⊆ s.2.2.index ∧ Partial layout draws S s.2.2.index s.1 s.2.1
      (gateIdentity S layout draws + (pre.map (blockTerm S draws)).sum)) ?_
    ⟨hb4, List.Subset.refl _, (partial_add _ (partial_mono hs4 hp3) hf4).congr (by
      rw [limbs_poly S hq, gateIdentity_eq, List.map_nil, List.sum_nil, add_zero])⟩) fun r5 ⟨hb5, hs5, hp5⟩ ↦ ?_
  · rintro pre ⟨X, x⟩ post ⟨pairs, lin, b⟩ hl ⟨hb, hs, hp⟩
    have he := mem_of_split hl
    have hX : X ∈ layout.blocks := List.fst_mem_of_mem_zipIdx he
    have hx : x < layout.blocks.length := (List.mem_zipIdx' he).1
    have hXv := (hfits.blocks X hX).1
    have hXT (c : Column) (hc : c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) :=
      hT c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inl ⟨X, hX, hc⟩))))))
    dsimp only
    refine (limbs_gives hoff S hb X.b (at_ := .t) fun _ _ ↦ trivial).bind fun q1 ⟨h1, s1, f1⟩ ↦
      (read_gives hoff S h1 X.sigma (at_ := .t) trivial).bind fun q2 ⟨h2, s2, f2⟩ ↦
      (limbs_gives hoff S h2 X.value (at_ := .t) fun _ _ ↦ trivial).bind fun q3 ⟨h3, s3, f3⟩ ↦
      (limbs_gives hoff S h3 X.q (at_ := .t) fun _ _ ↦ trivial).bind fun q4 ⟨h4, s4, f4⟩ ↦
        gives_pure ⟨h4, List.Subset.trans hs (List.Subset.trans s1 (List.Subset.trans s2 (List.Subset.trans s3 s4))),
          ?_⟩
    have t1 := List.Subset.trans s2 (List.Subset.trans s3 s4)
    have f1' := formOk_mono t1 f1
    refine (partial_add _ (partial_add _ (partial_add _ (partial_push (partial_mono (List.Subset.trans s1 t1) hp)
      (formOk_mono (List.Subset.trans s3 s4) f2) (formOk_affAdd _ (formOk_const 0) f1')) f1')
      (formOk_mono s4 f3)) f4).congr ?_
    rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      getElem!_range_map _ (show 1 + x < layout.blocks.length + 3 by omega),
      getElem!_range_map _ (show X.vars < max layout.gateVars (layout.records.vars + 1) + 1 by omega),
      hXT X.sigma (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_singleton_self _)))),
      limbs_poly (limbs := X.b) S fun c hc ↦ hXT c (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ hc))),
      limbs_poly (limbs := X.value) S fun c hc ↦ hXT c (List.mem_append_left _ (List.mem_append_right _ hc)),
      limbs_poly (limbs := X.q) S fun c hc ↦ hXT c (List.mem_append_right _ hc)]
    simp only [blockTerm, blockIdentity]
    ring
  -- The shuffle.
  refine (limbs_gives hoff S hb5 layout.records.b (at_ := .t) fun _ _ ↦ trivial).bind fun q6 ⟨h6, s6, f6⟩ ↦
    (read_gives hoff S h6 layout.records.ord (at_ := .t) trivial).bind fun q7 ⟨h7, s7, f7⟩ ↦
    Gives.bind (fields_gives hoff S h7 (at_ := .upper) fun c hc ↦ ⟨trivial, readAt_upper S (hfits.records c hc)⟩)
      fun q8 ⟨h8, s8, f8⟩ ↦
    (limbs_gives hoff S h8 layout.records.q (at_ := .t) fun _ _ ↦ trivial).bind fun q9 ⟨h9, s9, f9⟩ ↦ ?_
  -- The pulls of the blocks.
  refine Gives.bind (gives_foldlM' (fun pre (s : Array (Aff E × E) × Builder E) ↦ Inv layout draws s.2 ∧
    q9.2.index ⊆ s.2.index ∧
    s.1.toList.map (fun x ↦ x.2) = pre.map (fun X ↦ digitAt (draws.alpha + ofK (tag X.offset)) X.vars) ∧
    List.Forall₂ (fun p u ↦ FormOk layout draws S s.2.index p.1 u) s.1.toList
      (pre.map fun X ↦ limbsAt S X.value (draws.alpha + ofK (tag X.offset)))) ?_
    ⟨h9, List.Subset.refl _, rfl, .nil⟩) fun r10 ⟨hb10, hs10, hd10, hf10⟩ ↦ ?_
  · rintro pre X post ⟨pulls, b⟩ hl ⟨hb, hs, hd, hf⟩
    have hX := mem_of_split hl
    dsimp only
    refine (pulls_gives hoff hb.points (.inr ⟨X, hX, rfl, rfl⟩)).bind fun q ⟨hq1, hq2, hq3⟩ ↦ ?_
    obtain ⟨hq, sq⟩ := inv_of_pulled hb hq2 hq3
    refine (limbs_gives hoff S hq X.value (at_ := .pulls X.offset) fun c hc ↦
      .inr ⟨X, hX, rfl, (hfits.blocks X hX).2 c hc⟩).bind fun q' ⟨h', s', f'⟩ ↦
        gives_pure ⟨h', List.Subset.trans hs (List.Subset.trans sq s'), ?_, ?_⟩
    · rw [Array.toList_push, List.map_append, List.map_append, hd, hq1, getElem!_range_map _ (Nat.lt_succ_self _)]
      rfl
    · rw [Array.toList_push, List.map_append]
      exact List.rel_append (hf.imp fun _ _ h ↦ formOk_mono (List.Subset.trans sq s') h)
        (.cons (f'.congr (limbs_poly S fun c _ ↦ readAt_pulls S c X.offset)) .nil)
  -- The pull of the shuffle and the fields of the first half.
  refine (pulls_gives hoff hb10.points (.inl ⟨rfl, rfl⟩)).bind fun q11 ⟨hq11, hp11, he11⟩ ↦ ?_
  obtain ⟨hb11, hs11⟩ := inv_of_pulled hb10 hp11 he11
  refine Gives.bind (fields_gives hoff S hb11 (at_ := .lower) fun c hc ↦
    ⟨trivial, readAt_lower S (hfits.records c hc)⟩) fun q12 ⟨hb12, s12, f12⟩ ↦ ?_
  -- The denominators and the products of the others.
  have hlen : (r10.1.push (q12.1, q11.1[layout.records.vars]!)).toList.length = layout.blocks.length + 1 := by
    rw [Array.toList_push, List.length_append, hf10.length_eq, List.length_map]
    rfl
  have hdens : (r10.1.push (q12.1, q11.1[layout.records.vars]!)).toList.map (fun x ↦ x.2) ++
      (layout.ports.zipIdx.map fun x ↦ (draws.alpha + ofK (tag (layout.«public» + x.2)), draws.alpha + ofK x.1)).flatMap
        (fun x ↦ [x.1, x.2]) = denominators layout draws := by
    rw [Array.toList_push, List.map_append, hd10, hq11, flatMap_ports, getElem!_range_map _ (Nat.lt_succ_self _)]
    simp only [denominators, List.map_cons, List.map_nil, zero_add]
  rw [hdens, others_list, others_all, hlen]
  -- The pulls' forms, then the sums of the `b` of each block.
  have t12 : q9.2.index ⊆ q12.2.index := List.Subset.trans hs10 (List.Subset.trans hs11 s12)
  have t8 : q8.2.index ⊆ q12.2.index := List.Subset.trans s9 t12
  have t7 : q7.2.index ⊆ q12.2.index := List.Subset.trans s8 t8
  have t6 : q6.2.index ⊆ q12.2.index := List.Subset.trans s7 t7
  have t5 : r5.2.2.index ⊆ q12.2.index := List.Subset.trans s6 t6
  have hvals : List.Forall₂ (fun p u ↦ FormOk layout draws S q12.2.index p.1 u)
      (r10.1.push (q12.1, q11.1[layout.records.vars]!)).toList
      ((layout.blocks.map fun X ↦ limbsAt S X.value (draws.alpha + ofK (tag X.offset))) ++
        [fieldsAt S layout draws (lowerPoint layout draws)]) := by
    rw [Array.toList_push]
    exact List.rel_append (hf10.imp fun _ _ h ↦ formOk_mono (List.Subset.trans hs11 s12) h) (.cons f12 .nil)
  have hrb (c : Column) (hc : c ∈ layout.records.b) :=
    hT c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inr (.inl hc)))))))
  have hrq (c : Column) (hc : c ∈ layout.records.q) :=
    hT c (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hc))))))))
  have hord := hT _ (mem_columnsAtT.mpr (.inr (.inr (.inr (.inr (.inr (.inr (.inl rfl))))))))
  refine Gives.bind (gives_foldlM' (fun pre (s : Aff E × Builder E) ↦ Inv layout draws s.2 ∧
    q12.2.index ⊆ s.2.index ∧ Partial layout draws S s.2.index
      (r5.1.push (q7.1, affAdd (Aff.ofConstant 0) q6.1 (draws.eta ^ (1 + layout.blocks.length)))) s.1
      (gateIdentity S layout draws + (layout.blocks.zipIdx.map (blockTerm S draws)).sum +
        draws.eta ^ (1 + layout.blocks.length) * shuffleIdentity S layout draws +
        draws.eta ^ (2 + layout.blocks.length) * ((layout.blocks.zipIdx.map (pullTerm S layout draws)).sum +
          fieldsAt S layout draws (lowerPoint layout draws) * others layout draws layout.blocks.length) +
        (pre.map fun X ↦ draws.eta ^ (2 + layout.blocks.length) * (denominators layout draws).prod *
          limbsSum S X.b).sum)) ?_
    ⟨hb12, List.Subset.refl _, (partial_foldl_zip _ hvals _ _ _ (partial_add _ (partial_add _ (partial_add _
      (partial_push (partial_mono t5 hp5) (formOk_mono t7 f7) (formOk_affAdd _ (formOk_const 0) (formOk_mono t6 f6)))
      (formOk_mono t6 f6)) (formOk_mono t8 f8)) (formOk_mono t12 f9))).congr ?_⟩) fun r13 ⟨hb13, hs13, hp13⟩ ↦ ?_
  · rintro pre X post ⟨lin, b⟩ hl ⟨hb, hs, hp⟩
    dsimp only
    refine (limbs_gives hoff S hb X.b (at_ := .sum) fun _ _ ↦ trivial).bind fun q ⟨hq, sq, fq⟩ ↦
      gives_pure ⟨hq, List.Subset.trans hs sq, ?_⟩
    refine (partial_add _ (partial_mono sq hp) fq).congr ?_
    rw [limbs_sum, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    ring
  · rw [zip_others_sum, hord, limbs_poly S hrb, limbs_poly S hrq, List.map_nil, List.sum_nil, add_zero]
    simp only [shuffleIdentity]
    ring
  -- The sum of the `b` of the shuffle, the ports, and the last pair.
  refine (limbs_gives hoff S hb13 layout.records.b (at_ := .sum) fun _ _ ↦ trivial).bind fun q14 ⟨hb14, s14, f14⟩ ↦
    gives_pure (final_sum hb14 ((partial_constant _ (partial_add _ (partial_mono s14 hp13) f14)).congr ?_))
  show _ = gateIdentity S layout draws + (layout.blocks.zipIdx.map (blockTerm S draws)).sum +
    draws.eta ^ (1 + layout.blocks.length) * shuffleIdentity S layout draws +
    draws.eta ^ (2 + layout.blocks.length) * globalIdentity S layout draws ports
  rw [limbs_sum, ports_value, globalIdentity_eq, List.sum_map_mul_left]
  ring

end Pi1.Proof

end
