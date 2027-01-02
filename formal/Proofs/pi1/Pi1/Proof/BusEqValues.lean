module

public import Pi1.Proof.BusEqBuilder

/-!
# The values of the bus's reads

A read at a point `.eq p` with one coordinate for each variable of its column is the column at `p` (`readAt_eq`). So
a read at `t` is its column's polynomial at `t` (`readAt_t`), a pull's read is the polynomial at `α + ω_o`, and the
record table's reads are its columns at the upper and lower points. A fold that adds forms adds their values
(`partial_foldl_zip`), and the form of the record table's fields has the value `fieldsAt` (`fields_gives`).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Spec.Pi1.Keccak Pi1.Statement Finset Pi1.Flock
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.Transcript (ChannelM)

/-! ## Reads -/

section Reads

variable {layout : Layout} {draws : Draws E} (S : ℕ → ℕ → E)

theorem readAt_eq {c : Column} {at_ : At} {p : List E} (h : pointOf layout draws at_ c.vars = .eq p)
    (hp : p.length = c.vars) : readAt layout draws S c at_ = columnAt S c p := by
  rw [readAt, h, columnAt, rowValue, hp]
  rfl

theorem readAt_t {c : Column} (hc : c.vars ≤ max layout.gateVars (layout.records.vars + 1) + 1) :
    readAt layout draws S c .t = polyAt S c draws.t := by
  refine readAt_eq S ?_ (by simp only [List.length_map, List.length_range])
  show Point.eq ((digitsAtT layout draws).take c.vars) = _
  rw [digitsAtT, take_range_map, min_eq_left hc]

theorem readAt_y (c : Column) : readAt layout draws S c .y = valuesAt S c draws.t :=
  readAt_eq S rfl (by simp only [coordinatesAt, functionals, List.length_map, List.length_range])

theorem readAt_pulls (c : Column) (o : ℕ) :
    readAt layout draws S c (.pulls o) = polyAt S c (draws.alpha + ofK (tag o)) :=
  readAt_eq S rfl (by simp only [List.length_map, List.length_range])

theorem readAt_upper {c : Column} (hc : c.vars = layout.records.vars + 1) :
    readAt layout draws S c .upper = columnAt S c ((List.range layout.records.vars).map
      (digitAt (draws.t + ofK (tag (2 ^ layout.records.vars)))) ++ [1]) :=
  readAt_eq S rfl (by rw [List.length_append, List.length_map, List.length_range, hc]; rfl)

theorem readAt_lower {c : Column} (hc : c.vars = layout.records.vars + 1) :
    readAt layout draws S c .lower = columnAt S c ((List.range layout.records.vars).map
      (digitAt (draws.alpha + ofK (tag layout.records.offset))) ++ [0]) :=
  readAt_eq S rfl (by rw [List.length_append, List.length_map, List.length_range, hc]; rfl)

theorem readAt_sum (c : Column) : readAt layout draws S c .sum = wordsSum S c := by
  simp only [readAt, pointOf, pointWeight, one_mul, wordsSum]

/-- Limb columns whose reads have the values `g` have the value `Σ_j y^j g(c_j)`. -/
theorem limbs_congr {at_ : At} {limbs : List Column} {g : Column → E}
    (h : ∀ c ∈ limbs, readAt layout draws S c at_ = g c) :
    (limbs.zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * readAt layout draws S cj.1 at_).sum =
      (limbs.zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * g cj.1).sum :=
  congrArg List.sum (List.map_congr_left fun cj hcj ↦ by rw [h _ (List.fst_mem_of_mem_zipIdx hcj)])

theorem limbs_poly {at_ : At} {limbs : List Column} {z : E}
    (h : ∀ c ∈ limbs, readAt layout draws S c at_ = polyAt S c z) :
    (limbs.zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * readAt layout draws S cj.1 at_).sum = limbsAt S limbs z :=
  limbs_congr (g := fun c ↦ polyAt S c z) S h

theorem limbs_sum (limbs : List Column) :
    (limbs.zipIdx.map fun cj ↦ yPowers.getD cj.2 0 * readAt layout draws S cj.1 .sum).sum = limbsSum S limbs :=
  limbs_congr (g := wordsSum S) S fun c _ ↦ readAt_sum S c

end Reads

/-! ## Lists -/

theorem getElem!_range_map (f : ℕ → E) {i n : ℕ} (h : i < n) : ((List.range n).map f)[i]! = f i := by
  simp only [List.length_map, List.length_range, h, getElem!_pos, List.getElem_map, List.getElem_range]

theorem getElem!_eq_getD {α : Type} [Inhabited α] (l : List α) (i : ℕ) : l[i]! = l.getD i default := by
  rw [List.getElem!_eq_getElem?_getD, List.getD_eq_getElem?_getD]

theorem getElem!_limbs (l : List Limbs) (i : ℕ) : l[i]! = l.getD i [] := getElem!_eq_getD l i

theorem mem_flatten_of_mem_getElem! {l : List Limbs} {k : ℕ} {c : Column} (h : c ∈ l[k]!) : c ∈ l.flatten := by
  rw [List.getElem!_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none => rw [hk] at h; exact absurd h List.not_mem_nil
  | some L => rw [hk, Option.getD_some] at h; exact List.mem_flatten.mpr ⟨L, List.mem_of_getElem? hk, h⟩

theorem getElem!_vars {l : List Column} {n : ℕ} (h : ∀ c ∈ l, c.vars ≤ n) (i : ℕ) : l[i]!.vars ≤ n := by
  rw [List.getElem!_eq_getElem?_getD]
  cases hi : l[i]? with
  | none => exact Nat.zero_le n
  | some c => exact h c (List.mem_of_getElem? hi)

theorem list_prod_range (f : ℕ → E) : ∀ n, ((List.range n).map f).prod = ∏ i ∈ range n, f i
  | 0 => rfl
  | n + 1 => by rw [List.prod_range_succ, prod_range_succ, list_prod_range f n]

/-- The ratio of `bus` is `Π_(h ≤ j < G) (1 + w_j(t))`. -/
theorem ratio_value (t : E) {n h G : ℕ} (hG : G ≤ n) :
    ((((List.range n).map (digitAt t)).drop h |>.take (G - h)).map (1 + ·)).prod =
      ∏ j ∈ Ico h G, (1 + digitAt t j) := by
  rw [prod_Ico_eq_prod_range, ← list_prod_range]
  congr 1
  refine List.ext_getElem (by simp only [List.length_map, List.length_take, List.length_drop, List.length_range]; omega)
    fun i h₁ h₂ ↦ ?_
  simp only [List.length_map, List.length_take, List.length_drop, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]

/-- The ports' pairs of denominators. -/
theorem flatMap_ports (α : E) (pub : ℕ) : ∀ (ks : List K) (s : ℕ),
    ((ks.zipIdx s).map fun x ↦ (α + ofK (tag (pub + x.2)), α + ofK x.1)).flatMap (fun x ↦ [x.1, x.2]) =
      (List.range ks.length).flatMap fun j ↦ [α + ofK (tag (pub + (s + j))), α + ofK (ks.getD j 0)]
  | [], _ => rfl
  | k :: ks, s => by
    rw [List.zipIdx_cons, List.map_cons, List.flatMap_cons, flatMap_ports α pub ks (s + 1), List.length_cons,
      List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [add_zero, List.getD_cons_zero, List.getD_cons_succ, Nat.succ_eq_add_one, Nat.add_assoc,
      Nat.add_comm 1]

/-- A zip with the values of `f` at `0, 1, …` reads `f` at each index. -/
theorem zip_range_map {α : Type} (f : ℕ → E) : ∀ (l : List α) (s n : ℕ), l.length ≤ n →
    l.zip ((List.range' s n).map f) = (l.zipIdx s).map fun p ↦ (p.1, f p.2)
  | [], _, _, _ => by simp only [List.zip_nil_left, List.zipIdx_nil, List.map_nil]
  | a :: l, s, n + 1, h => by
    rw [List.range'_succ, List.map_cons, List.zip_cons_cons,
      zip_range_map f l (s + 1) n (by rw [List.length_cons] at h; omega), List.zipIdx_cons, List.map_cons]
  | _ :: _, _, 0, h => absurd h (by rw [List.length_cons]; omega)

/-! ## Forms and the builder's state -/

section Forms

variable {layout : Layout} {draws : Draws E} {S : ℕ → ℕ → E} {idx : List ((Column × At) × ℕ)}

theorem FormOk.congr {form : Aff E} {v v' : E} (h : FormOk layout draws S idx form v) (hv : v = v') :
    FormOk layout draws S idx form v' :=
  hv ▸ h

theorem Partial.congr {pairs : Array (Aff E × Aff E)} {linear : Aff E} {v v' : E}
    (h : Partial layout draws S idx pairs linear v) (hv : v = v') : Partial layout draws S idx pairs linear v' :=
  hv ▸ h

theorem partial_empty : Partial layout draws S idx #[] (Aff.ofConstant 0) 0 :=
  ⟨List.Pairwise.nil, fun _ _ ↦ by simp only [affValue, List.map_nil, List.sum_nil, Aff.ofConstant, add_zero]⟩

theorem partial_constant {pairs : Array (Aff E × Aff E)} {linear : Aff E} {v : E} (c : E)
    (h : Partial layout draws S idx pairs linear v) :
    Partial layout draws S idx pairs ⟨linear.constant + c, linear.terms⟩ (v + c) := by
  refine ⟨h.1, fun R hR ↦ ?_⟩
  rw [← h.2 R hR]
  simp only [affValue]
  ring

/-- A fold that adds forms with the coefficients `k o` adds `k o` times their values. -/
theorem partial_foldl_zip {pairs : Array (Aff E × Aff E)} (k : E) : ∀ {forms : List (Aff E × E)} {vals : List E},
    List.Forall₂ (fun p u ↦ FormOk layout draws S idx p.1 u) forms vals → ∀ (os : List E) (linear : Aff E) (v : E),
      Partial layout draws S idx pairs linear v →
      Partial layout draws S idx pairs ((forms.zip os).foldl (fun linear x ↦ affAdd linear x.1.1 (k * x.2)) linear)
        (v + ((vals.zip os).map fun x ↦ k * x.2 * x.1).sum)
  | _, _, .nil, _, _, _, hp => by
    simpa only [List.zip_nil_left, List.foldl_nil, List.map_nil, List.sum_nil, add_zero] using hp
  | _, _, .cons _ _, [], _, _, hp => by
    simpa only [List.zip_nil_right, List.foldl_nil, List.map_nil, List.sum_nil, add_zero] using hp
  | _, _, .cons hf h, o :: os, linear, v, hp => by
    rw [List.zip_cons_cons, List.zip_cons_cons, List.foldl_cons, List.map_cons, List.sum_cons, ← add_assoc]
    exact partial_foldl_zip k h os _ _ (partial_add (k * o) hp hf)

/-- The form of index `i` of forms of limbs with values `V`, and `0` past the last. -/
theorem formOk_getElem! {V : Limbs → E} (hV : V [] = 0) : ∀ {forms : List (Aff E)} {Ls : List Limbs},
    List.Forall₂ (fun f L ↦ FormOk layout draws S idx f (V L)) forms Ls →
      ∀ i, FormOk layout draws S idx forms[i]! (V (Ls.getD i []))
  | _, _, .nil, _ => by rw [List.getD_nil, hV]; exact formOk_const 0
  | _, _, .cons hf _, 0 => hf
  | _, _, .cons _ h, i + 1 => formOk_getElem! hV h i

theorem inv_init (layout : Layout) (draws : Draws E) : Inv layout draws
    { layout := layout, draws := draws, w := (List.range (max layout.gateVars (layout.records.vars + 1) + 1)).map
        (digitAt draws.t), index := [], points := [], list := #[], pulled := [], reads := #[] } :=
  ⟨⟨rfl, rfl, rfl, fun _ h ↦ absurd h List.not_mem_nil, fun _ h ↦ absurd h List.not_mem_nil⟩,
    fun _ h ↦ absurd h List.not_mem_nil⟩

/-- A pull keeps the builder's state. -/
theorem inv_of_pulled {b b' : Builder E} (hb : Inv layout draws b) (hp : PointsOk layout draws b')
    (h : b' = { b with pulled := b'.pulled }) : Inv layout draws b' ∧ b.index ⊆ b'.index := by
  refine ⟨⟨hp, fun e he ↦ ?_⟩, fun e he ↦ ?_⟩
  · rw [h] at he ⊢
    exact hb.index e he
  · rw [h]
    exact he

/-- The reads of the bus have the values of the cached reads. -/
theorem readsOk_bus {b : Builder E} (hb : Inv layout draws b) (pairs : Array (Aff E × Aff E)) :
    ReadsOk layout draws S b.index (readValue ⟨b.list, b.reads, pairs⟩ S) := by
  intro e he
  obtain ⟨i, hr, hl⟩ := hb.index e he
  simp only [readValue, readAt, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, hr, hl, Option.getD_some]

/-- The sum of the pairs' products is the sum over their list. -/
theorem sum_pairForm (bus : Bus E) : ∑ s ∈ range bus.pairs.size, pairForm bus S 0 s * pairForm bus S 1 s =
    (bus.pairs.toList.map fun p ↦ formValue bus p.1 S * formValue bus p.2 S).sum := by
  rw [← sum_zipIdx_eq bus.pairs.toList (fun p ↦ formValue bus p.1.1 S * formValue bus p.1.2 S) _ fun _ _ ↦ rfl,
    sum_zipIdx, Array.length_toList]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [pairForm, pairForm, ← Array.getElem?_toList]
  cases bus.pairs.toList[s]? with
  | none => simp only [mul_zero, Option.map_none, Option.getD_none]
  | some p => rfl

end Forms

/-! ## The fields of the record table -/

theorem mem_columnsAtT {layout : Layout} {c : Column} : c ∈ columnsAtT layout ↔
    c ∈ layout.operands.flatten ∨ c ∈ layout.masks ∨ c ∈ layout.lanes ∨ c ∈ layout.quotient ∨
      (∃ X ∈ layout.blocks, c ∈ X.b ++ [X.sigma] ++ X.value ++ X.q) ∨ c ∈ layout.records.b ∨
      c = layout.records.ord ∨ c ∈ layout.records.q := by
  simp only [columnsAtT, List.mem_append, List.mem_flatMap, List.mem_singleton, or_assoc]

theorem fieldsAt_eq (S : ℕ → ℕ → E) (layout : Layout) (draws : Draws E) (p : List E) :
    fieldsAt S layout draws p = 1 + draws.zeta * columnAt S layout.records.lev p +
      draws.zeta ^ 2 * ((layout.records.fields.getD 0 []).zipIdx.map fun cj ↦
        yPowers.getD cj.2 0 * columnAt S cj.1 p).sum +
      draws.zeta ^ 3 * ((layout.records.fields.getD 1 []).zipIdx.map fun cj ↦
        yPowers.getD cj.2 0 * columnAt S cj.1 p).sum := rfl

variable {m : Type → Type} [Monad m] [LawfulMonad m] {layout : Layout} {draws : Draws E}

/-- The form `1 + ζ lev + ζ² f_0 + ζ³ f_1` of `bus` has the value `fieldsAt` at the point `p` of its reads. -/
theorem fields_gives (hoff : (layout.records.offset :: layout.blocks.map (·.offset)).Nodup) (S : ℕ → ℕ → E)
    {b : Builder E} (hb : Inv layout draws b) {at_ : At} {p : List E}
    (hk : ∀ c ∈ layout.records.lev :: layout.records.fields.flatten,
      PointKey layout at_ c.vars ∧ readAt layout draws S c at_ = columnAt S c p) :
    Gives ((b.read layout.records.lev at_ : ChannelM m (Aff E × Builder E)) >>= fun r ↦
      r.2.limbs layout.records.fields[0]! at_ >>= fun r' ↦ r'.2.limbs layout.records.fields[1]! at_ >>= fun r'' ↦
        pure (affAdd (affAdd (affAdd (Aff.ofConstant 1) r.1 draws.zeta) r'.1 (draws.zeta * draws.zeta)) r''.1
          (draws.zeta * draws.zeta * draws.zeta), r''.2))
      fun s ↦ Inv layout draws s.2 ∧ b.index ⊆ s.2.index ∧
        FormOk layout draws S s.2.index s.1 (fieldsAt S layout draws p) := by
  have hf (k : ℕ) (c : Column) (hc : c ∈ layout.records.fields[k]!) :=
    hk c (List.mem_cons_of_mem _ (mem_flatten_of_mem_getElem! hc))
  obtain ⟨hk0, hv0⟩ := hk _ List.mem_cons_self
  refine (read_gives hoff S hb _ hk0).bind fun r ⟨h1, s1, f1⟩ ↦
    (limbs_gives hoff S h1 _ fun c hc ↦ (hf 0 c hc).1).bind fun r' ⟨h2, s2, f2⟩ ↦
      (limbs_gives hoff S h2 _ fun c hc ↦ (hf 1 c hc).1).bind fun r'' ⟨h3, s3, f3⟩ ↦
        gives_pure ⟨h3, List.Subset.trans s1 (List.Subset.trans s2 s3), ?_⟩
  refine (formOk_affAdd _ (formOk_affAdd _ (formOk_affAdd _ (formOk_const 1)
    (formOk_mono (List.Subset.trans s2 s3) f1)) (formOk_mono s3 f2)) f3).congr ?_
  rw [hv0, limbs_congr S fun c hc ↦ (hf 0 c hc).2, limbs_congr S fun c hc ↦ (hf 1 c hc).2, fieldsAt_eq,
    getElem!_limbs, getElem!_limbs]
  ring

end Pi1.Proof

end
