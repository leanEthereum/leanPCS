module

public import VerifierCircuit.Count.Library
public import Spec.VerifierCircuit.Universal.Bus
public import Spec.VerifierCircuit.Walk

/-!
# The sizes of the bus phase

The graded lemmas of the batched GKR of the bus, the bus balance, the table sumcheck, the symbolic forms and the
claims of the Keccak reduction. The bus phase returns a point with one coordinate for each level of the bus depth.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout Table BusBlock)

/-! ## The grand product of the bus -/

/-- The sizes of the children of `count` trees at a step of `2 ^ step` children. -/
def childrenCost (count step : Nat) : Sizes :=
  count • (2 ^ step • ⟨4, 1, 0⟩) + count • (2 ^ step • ⟨3, 0, 0⟩) + count • ⟨4, 0, 0⟩ + ⟨1, 0, 0⟩ +
    step • ⟨5, 1, 0⟩ + count • (step • ((2 ^ step / 2) • ⟨5, 0, 0⟩))

theorem children_costs (values : List Val) (claim combiner : Val) (step : Nat) :
    costs (Universal.children values claim combiner step) (childrenCost values.length step)
      fun r ↦ r.1.length = values.length ∧ r.2.length = step + (2 - step) := by
  unfold Universal.children
  refine costs_le (Counted.bind (costs_mapM (Q := fun c : List Val ↦ c.length = 2 ^ step)
    (n := 2 ^ step • ⟨4, 1, 0⟩) values fun _ _ ↦ ?_) fun ch hch ↦
    Counted.bind (lift_costs (costs_mapM_length (n := 2 ^ step • ⟨3, 0, 0⟩) (Q := fun _ ↦ True) ch hch.1
      fun c hc ↦ product_costs c (Nat.le_of_eq (hch.2 c hc)))) fun ps hps ↦
    costs_bind (lift_costs (polyEval_costs ps combiner (Nat.le_of_eq hps.1))) fun _ ↦
    costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ Counted.bind (samples_costs step) fun y hy ↦
    Counted.bind (lift_costs (costs_mapM_length (n := step • ((2 ^ step / 2) • ⟨5, 0, 0⟩)) (Q := fun _ ↦ True)
      ch hch.1 fun c hc ↦ multilinearEval_costs c y (Nat.le_of_eq (hch.2 c hc)) (Nat.le_of_eq hy))) fun vs hvs ↦
    Counted.pure ?_) ?_
  · exact Counted.mono (costs_bind (lift_costs (val_value_costs _)) fun _ ↦
      costs_mapM (List.range (2 ^ step)) fun _ _ ↦ nextScalarOr_costs _) (by sizes_le) fun _ h ↦ by simpa using h.1
  · simp [hvs.1, hy]
  · simp only [childrenCost]; sizes_le

/-- The sizes of a layer after the root with `count` trees and a point of `length` coordinates. Only the last round is
switched. -/
def layerCost (count length : Nat) : Sizes :=
  ⟨5, 1, 0⟩ + count • ⟨4, 0, 0⟩ + length • roundCost 5 + ⟨89, 0, 0⟩ + childrenCost count 2

theorem layer_costs (even : Val) (values point : List Val) :
    costs (Universal.layer even values point) (layerCost values.length point.length)
      fun r ↦ r.1.length = values.length ∧ r.2.length = point.length + 2 := by
  unfold Universal.layer
  split
  · rename_i last hlast
    have hlen : (point.dropLast.map (fun p ↦ (Val.constant 1, some p)) ++ [(even, some last)]).length =
        point.length := by
      have : point ≠ [] := by rintro rfl; simp at hlast
      have := List.length_pos_iff.mpr this
      simp; omega
    have hswitches : ((point.dropLast.map (fun p ↦ (Val.constant 1, some p)) ++ [(even, some last)]).filter
        fun r ↦ r.1 ≠ .constant 1).length ≤ 1 := by
      have hones : (point.dropLast.map fun p ↦ (Val.constant 1, some p)).filter (fun r ↦ r.1 ≠ .constant 1) = [] := by
        simp only [List.filter_eq_nil_iff, List.mem_map]
        rintro _ ⟨_, _, rfl⟩
        simp
      rw [List.filter_append, List.length_append, hones, List.length_nil, Nat.zero_add]
      exact List.length_filter_le _ _
    refine costs_le (costs_bind sample_costs fun _ ↦ costs_bind (lift_costs (polyEval_costs values _ (Nat.le_refl _)))
      fun _ ↦ Counted.bind (switchedSumcheck_ones_costs _ 5 _ hswitches) fun xc hxc ↦
        Counted.bind (children_costs values xc.2 _ 2)
        fun vy hvy ↦ Counted.pure ⟨hvy.1, by simp only [List.length_append, hvy.2, hxc, hlen]; omega⟩) ?_
    rw [hlen]; simp only [layerCost]; sizes_le
  · exact costs_le (costs_bind sample_costs fun _ ↦ costs_bind (lift_costs (polyEval_costs values _ (Nat.le_refl _)))
      fun _ ↦ failure_walk (n := 0)) (by simp only [layerCost]; sizes_le)

theorem slots_costs (depth : OneHot) :
    costs (Universal.GkrSlots.new depth) (depth.entries.length • ⟨6, 0, 0⟩)
      fun s ↦ s.depth = depth.high ∧ s.active.length = (depth.high + 1) / 2 - 1 := by
  unfold Universal.GkrSlots.new
  exact costs_le (costs_bind (oneHot_mask_costs depth) fun _ ↦ costs_bind (oneHot_select_costs depth _) fun _ ↦
    Counted.pure ⟨rfl, by simp⟩) (by sizes_le)

/-- The selection of two lists of elements keeps their lengths. -/
theorem muxLists_costs (sel : Val) (keep on : List Val × List Val) :
    costs (Mux.mux on sel keep) ((keep.1.length + keep.2.length) • ⟨5, 0, 0⟩)
      fun r ↦ r.1.length = keep.1.length ∧ r.2.length = keep.2.length :=
  costs_le (muxPair_costs (fun x ↦ muxList_costs (fun a b ↦ muxVal_costs sel a b) x)
    (fun x ↦ muxList_costs (fun a b ↦ muxVal_costs sel a b) x) on) (by sizes_le)

/-- The sizes of the layer slot `i` after the root with its switch. Its layer has a point of `2 + 2 * i` coordinates. -/
def slotCost (i : Nat) : Sizes := layerCost 3 (2 + 2 * i) + ⟨79, 0, 0⟩ + (3 + (2 + 2 * i + 2)) • ⟨5, 0, 0⟩

/-- The sizes of the batched grand product of the bus with `active` layer slots after the root. -/
def gkrCost (active : Nat) : Sizes :=
  ⟨13, 3, 0⟩ + 3 • ⟨4, 0, 0⟩ + ⟨1, 0, 0⟩ +
    (childrenCost 3 1 + ⟨79, 0, 0⟩ + (3 + 2) • ⟨5, 0, 0⟩) + (childrenCost 3 2 + ⟨79, 0, 0⟩ + (3 + 2) • ⟨5, 0, 0⟩) +
    ((List.range active).map slotCost).sum

theorem verifyGkrGrandProducts_costs (slots : Universal.GkrSlots) :
    costs (Universal.verifyGkrGrandProducts slots) (gkrCost slots.active.length)
      fun r ↦ r.2.1.length = min slots.depth (2 + 2 * slots.active.length) := by
  unfold Universal.verifyGkrGrandProducts
  let Shape (length : Nat) (r : List Val × List Val) : Prop := r.1.length = 3 ∧ r.2.length = length
  have children (claim combiner : Val) (values : List Val) (h : values.length = 3) (step : Nat) (hs : step ≤ 2) :
      costs (Universal.children values claim combiner step) (childrenCost 3 step) (Shape 2) :=
    Counted.mono (children_costs values claim combiner step) (by rw [h]; exact Sizes.le_refl _)
      fun _ hr ↦ ⟨hr.1.trans h, by rw [hr.2]; omega⟩
  have lists (sel : Val) (len : Nat) (keep : List Val × List Val) (hk : Shape len keep) (x) :
      costs (Mux.mux x sel keep) ((3 + len) • ⟨5, 0, 0⟩) (Shape len) :=
    Counted.mono (muxLists_costs sel keep x) (by rw [hk.1, hk.2]; exact Sizes.le_refl _)
      fun _ hr ↦ ⟨hr.1.trans hk.1, hr.2.trans hk.2⟩
  refine costs_le (costs_bind nextScalar_costs fun shared ↦ costs_bind nextScalar_costs fun count ↦
    costs_bind sample_costs fun combiner ↦
    costs_bind (lift_costs (polyEval_costs [shared, shared, count] combiner (k := 3) (by simp))) fun claim ↦
    costs_bind (lift_costs (add_costs _ _)) fun odd ↦
    Counted.bind (switched_costs (children claim combiner _ rfl 1 (by omega)) ⟨rfl, rfl⟩
      (lists odd 2 _ ⟨rfl, rfl⟩)) fun root hroot ↦
    Counted.bind (switched_costs (children claim combiner _ rfl 2 (Nat.le_refl _)) hroot
      (lists slots.even 2 root hroot)) fun vp hvp ↦
    Counted.bind (costs_forIn_range slots.active (I := fun i ↦ Shape (2 + 2 * i)) (n := slotCost)
      (fun i x b _ hb ↦ ?_) (show Shape (2 + 2 * 0) (vp.1, vp.2) from hvp)) fun b hb ↦ Counted.pure ?_) ?_
  · have keep : Shape (2 + 2 * i + 2) (b.1, b.2 ++ [Val.constant 0, Val.constant 0]) := ⟨hb.1, by simp [hb.2]⟩
    have step := Counted.mono (k := layerCost 3 (2 + 2 * i)) (layer_costs slots.even b.1 b.2)
      (by rw [hb.1, hb.2]; exact Sizes.le_refl _)
      fun r hr ↦ (⟨hr.1.trans hb.1, by rw [hr.2, hb.2]⟩ : Shape (2 + 2 * i + 2) r)
    refine costs_le (Counted.bind (switched_costs step keep (lists x _ _ keep)) fun r hr ↦
      Counted.pure ⟨_, rfl, hr.1, by have := hr.2; simp only at this ⊢; omega⟩) ?_
    simp only [slotCost, layerCost, roundCost]; sizes_le
  · simp [hb.2]
  · simp only [gkrCost]; sizes_le

/-! ## Symbolic forms -/

/-- Each monomial of `f` has at most `degree` columns. -/
def FormWithin (degree : Nat) (f : SymForm) : Prop := ∀ p ∈ f.toList, p.1.length ≤ degree

theorem formWithin_insert {degree : Nat} {f : SymForm} {m : List Nat} {v : Val} (hf : FormWithin degree f)
    (hm : m.length ≤ degree) : FormWithin degree (f.insert m v) := by
  rintro ⟨k, u⟩ hk
  rw [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_insert] at hk
  split at hk
  · rename_i h; rw [← Std.LawfulEqCmp.eq_of_compare h]; exact hm
  · exact hf _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk)

theorem formWithin_empty (degree : Nat) : FormWithin degree ∅ := by simp [FormWithin]

theorem getElem!_of_forall {α : Type} [Inhabited α] {P : α → Prop} {xs : Array α} (h : ∀ x ∈ xs, P x)
    (hd : P default) (i : Nat) : P xs[i]! := by
  by_cases hi : i < xs.size
  · rw [getElem!_pos xs i hi]; exact h _ (Array.getElem_mem hi)
  · rw [getElem!_neg xs i hi]; exact hd

/-- The monomials of the bus forms `forms`. -/
def formsSize (forms : Array (Array SymForm)) : Nat := (forms.toList.map fun a ↦ (a.toList.map (·.size)).sum).sum

/-- The bus forms have at most `size` monomials, each of at most `degree` columns. -/
def FormsWithin (size degree : Nat) (forms : Array (Array SymForm)) : Prop :=
  formsSize forms ≤ size ∧ ∀ a ∈ forms, ∀ f ∈ a, FormWithin degree f

theorem formsWithin_replicate (n degree : Nat) :
    FormsWithin 0 degree (Array.replicate n (Array.replicate 3 ∅)) := by
  refine ⟨by simp [formsSize], fun a ha f hf ↦ ?_⟩
  rw [(Array.mem_replicate.mp ha).2] at hf
  rw [(Array.mem_replicate.mp hf).2]
  exact formWithin_empty degree

theorem formsWithin_mono {size size' degree : Nat} {forms : Array (Array SymForm)} (h : FormsWithin size degree forms)
    (hs : size ≤ size') : FormsWithin size' degree forms :=
  ⟨Nat.le_trans h.1 hs, h.2⟩

theorem formsWithin_row {size degree : Nat} {forms : Array (Array SymForm)} (h : FormsWithin size degree forms)
    (i : Nat) : ∀ f ∈ forms[i]!, FormWithin degree f :=
  getElem!_of_forall h.2 (fun f hf ↦ (Array.not_mem_empty f hf).elim) i

theorem formsWithin_get {size degree : Nat} {forms : Array (Array SymForm)} (h : FormsWithin size degree forms)
    (i j : Nat) : FormWithin degree forms[i]![j]! :=
  getElem!_of_forall (formsWithin_row h i) (formWithin_empty degree) j

theorem getElem!_of_toList {α : Type} [Inhabited α] {xs : Array α} {i : Nat} {x : α} (h : xs.toList[i]? = some x) :
    xs[i]! = x := by
  rw [getElem!_def, ← Array.getElem?_toList, h]

theorem formsWithin_modify {size degree d : Nat} {forms : Array (Array SymForm)} (h : FormsWithin size degree forms)
    {f : SymForm} (i j : Nat) (hf : f.size ≤ forms[i]![j]!.size + d ∧ FormWithin degree f) :
    FormsWithin (size + d) degree (forms.modify i (·.set! j f)) := by
  refine ⟨?_, fun a ha ↦ ?_⟩
  · have := h.1
    unfold formsSize at this ⊢
    rw [Array.toList_modify]
    refine Nat.le_trans (sum_modify_le _ _ d _ i fun a ha ↦ ?_) (by omega)
    have hset : a.toList.set j f = a.toList.modify j fun _ ↦ f := by rw [List.modify_eq_set]
    rw [Array.set!_eq_setIfInBounds, Array.toList_setIfInBounds, hset]
    refine sum_modify_le _ _ d _ j fun g hg ↦ ?_
    rw [← getElem!_of_toList hg, ← getElem!_of_toList ha]
    exact hf.1
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.mp ha
  have hk' : k < forms.size := by simpa using hk
  have hall := h.2 _ (Array.getElem_mem hk')
  rw [Array.getElem_modify]
  split
  · intro g hg
    rw [Array.set!_eq_setIfInBounds] at hg
    obtain ⟨m, hm, rfl⟩ := Array.mem_iff_getElem.mp hg
    rw [Array.getElem_setIfInBounds (by simpa using hm)]
    split
    · exact hf.2
    · exact hall _ (Array.getElem_mem _)
  · exact hall

/-- `addTerms` adds at most one monomial for each term, and each term costs its product `mul` and a sum. -/
theorem addTerms_costs {degree : Nat} (f : SymForm) (terms : List (List Nat × Val)) (w : Val) {mul : Sizes}
    (hf : FormWithin degree f) (hterms : ∀ t ∈ terms, t.1.length ≤ degree ∧ Costs (w.mul t.2) mul) :
    costs (f.addTerms terms w) (terms.length • (mul + ⟨1, 0, 0⟩))
      fun g ↦ g.size ≤ f.size + terms.length ∧ FormWithin degree g := by
  unfold SymForm.addTerms
  refine costs_foldlM_index (m := Build) (I := fun i (g : SymForm) ↦ g.size ≤ f.size + i ∧ FormWithin degree g)
    (n := mul + ⟨1, 0, 0⟩) terms (fun i g t _ ht hg ↦ ?_) ⟨Nat.le_add_right _ _, hf⟩
  obtain ⟨m, c⟩ := t
  exact costs_le (costs_bind (hterms _ ht).2 fun _ ↦ costs_bind (add_costs _ _) fun v ↦
    Counted.pure ⟨Nat.le_trans (Std.TreeMap.size_insert_le (k := m) (v := v)) (by omega),
      formWithin_insert hg.2 (hterms _ ht).1⟩) (by sizes_le)

theorem evaluate_costs {degree : Nat} (f : SymForm) (vs : List Val) (hf : FormWithin degree f) :
    Costs (f.evaluate vs) (f.size • ⟨3 * degree + 1, 0, 0⟩) := by
  unfold SymForm.evaluate
  rw [← Std.TreeMap.length_toList]
  refine costs_foldlM_le _ _ (Nat.le_refl _) fun _ p hp ↦ ?_
  obtain ⟨m, c⟩ := p
  exact costs_le (costs_bind (costs_foldlM_le (k := degree) m c (hf _ hp) fun _ _ _ ↦ mul_costs _ _) fun _ ↦
    add_costs _ _) (by sizes_le)

/-- At a row of constants, each column of a monomial costs at most one gate. -/
theorem evaluate_constants_costs {degree : Nat} (f : SymForm) (row : List E) (hf : FormWithin degree f) :
    Costs (f.evaluate (row.map Val.constant)) (f.size • ⟨degree + 1, 0, 0⟩) := by
  unfold SymForm.evaluate
  rw [← Std.TreeMap.length_toList]
  refine costs_foldlM_le _ _ (Nat.le_refl _) fun _ p hp ↦ ?_
  obtain ⟨m, c⟩ := p
  refine costs_le (costs_bind (costs_foldlM_le (k := degree) (n := ⟨1, 0, 0⟩) m c (hf _ hp) fun v j _ ↦ ?_) fun _ ↦
    add_costs _ _) (by sizes_le)
  have : (row.map Val.constant)[j]! = Val.constant (row[j]?.getD default) := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_map]
    cases row[j]? <;> rfl
  rw [this]
  exact mul_constant_costs _ _

/-! ## The bus balance -/

/-- Each monomial of the bus blocks of `l` has at most `degree` columns. -/
def BlocksWithin (l : Layout) (degree : Nat) : Prop :=
  ∀ b ∈ l.push ++ l.pull ++ l.count, ∀ c ∈ b.coordinates, ∀ t ∈ c.terms, t.1.length ≤ degree

/-- The monomials of the coordinates of a bus block. -/
def termCount (b : BusBlock) : Nat := (b.coordinates.map (·.terms.length)).sum

/-- The gates of one bus block whose monomials have at most `degree` columns. -/
def blockGates (degree : Nat) (b : BusBlock) : Nat := 2 * termCount b + (1 + termCount b) * (degree + 5) + 8

/-- The bus forms of `l` have at most one monomial for each bus block and one for each term. -/
def formsBound (l : Layout) : Nat := ((l.push ++ l.pull ++ l.count).map fun b ↦ 1 + termCount b).sum

/-- The sizes of one bus side without its blocks, with selectors of cost `select` and at most `selectors` entries. -/
def sideCost (select : Sizes) (selectors : Nat) : Sizes := select + selectors • ⟨6, 0, 0⟩ + ⟨8, 0, 0⟩

/-- The sizes of the bus balance of `l` at a bus depth `depth`, one-hots of at most `width` entries, `heights` tables
and monomials of at most `degree` columns. -/
def busBalanceCost (l : Layout) (depth width heights : Nat) (select : Sizes) (selectors degree : Nat) : Sizes :=
  (depth + 1) • ⟨23, 0, 0⟩ + gkrCost ((depth + 1) / 2 - 1) + width • ⟨1, 0, 0⟩ +
    heights • ⟨width + 12 * depth + 4, 0, 0⟩ + ⟨261, 11, 0⟩ + 3 • sideCost select selectors +
    ((l.push ++ l.pull ++ l.count).map (blockGates degree)).sum • ⟨1, 0, 0⟩

theorem busMasked_costs (point mask : List Val) {k : Nat} (hk : point.length ≤ k) :
    costs (Universal.Bus.masked point mask) (k • ⟨3, 0, 0⟩) fun m ↦ m.length ≤ k := by
  unfold Universal.Bus.masked
  have : (point.zip mask).length ≤ k := by simp only [List.length_zip]; omega
  exact Counted.mono (costs_mapM (point.zip mask) fun _ _ ↦ mul_costs _ _) (Sizes.smul_le_smul_right _ this)
    fun _ h ↦ h.1 ▸ this

/-- The fingerprints of the state, public input, memory and bytecode tuples of the bus balance. -/
theorem fingerprints_costs (weights memory inputs : List Val) (mi bi ii value pc ic mc bc : Val) : costs (do
    let a ← dot (weights.take 3) [.constant LeanVM.Protocol.Verifier.sepState, pc, .constant 1]
    let i ← dot (weights.take 5) ([.constant LeanVM.Protocol.Verifier.sepMem, ii, ic] ++ inputs)
    let m ← dot (weights.take 6) ([.constant LeanVM.Protocol.Verifier.sepMem, mi, mc] ++ memory)
    let b ← (← dot (weights.take 3) [.constant LeanVM.Protocol.Verifier.sepBytecode, bi, bc]).add value
    return [a, i, m, b] : Walk (List Val)) ⟨69, 0, 0⟩ fun r ↦ r.length = 4 :=
  costs_le (costs_bind (lift_costs (dot_costs _ _ (k := 3) (List.length_take_le ..))) fun _ ↦
    costs_bind (lift_costs (dot_costs _ _ (k := 5) (List.length_take_le ..))) fun _ ↦
    costs_bind (lift_costs (dot_costs _ _ (k := 6) (List.length_take_le ..))) fun _ ↦
    costs_bind (lift_costs (dot_costs _ _ (k := 3) (List.length_take_le ..))) fun _ ↦
    costs_bind (lift_costs (add_costs _ _)) fun _ ↦ Counted.pure rfl) (by sizes_le)

/-- The bus balance returns the point of the bus depth and forms of at most `formsBound l` monomials. On placements
that are `valid`, the selectors of each side cost at most `select`, have at most `selectors` entries and keep the
placements `valid`. -/
theorem verifyBusBalance_costs (l : Layout) (counts : Universal.Counts) (placements : Universal.Placements)
    (rows : List (List Val)) (input : Digest) {width degree selectors : Nat} {select : Sizes}
    {valid : Universal.Placements → Prop} (hvalid : valid placements) (hblocks : BlocksWithin l degree)
    (hmemory : counts.memory.entries.length ≤ width) (hheights : ∀ h ∈ counts.heights, h.entries.length ≤ width)
    (hselect : ∀ side (point : List Val) (placements : Universal.Placements), valid placements →
      point.length = counts.stacking.depth.high →
      costs ((Universal.Placements.busSelectors side point).run placements) select
        fun r ↦ r.1[0].length ≤ selectors ∧ r.1[1].length ≤ selectors ∧ valid r.2) :
    costs (Universal.verifyBusBalance l counts placements rows input)
      (busBalanceCost l counts.stacking.depth.high width counts.heights.length select selectors degree)
      fun r ↦ r.point.length = counts.stacking.depth.high ∧
        r.bytecodePoint.length = min l.logBytecode counts.stacking.depth.high + LeanVM.Protocol.Verifier.busBits ∧
        (∀ c ∈ r.claims, c.point.length ≤ counts.stacking.depth.high) ∧ FormsWithin (formsBound l) degree r.forms := by
  have hdepth : counts.stacking.depth.entries.length ≤ counts.stacking.depth.high + 1 := by
    unfold OneHot.high; omega
  let grow := fun bs : List BusBlock ↦ (bs.map fun b ↦ 1 + termCount b).sum
  let sides := [l.push, l.pull, l.count]
  unfold Universal.verifyBusBalance
  dsimp only
  apply costs_le
  · apply Counted.bind (samples_costs _); intro slotPoint hslot
    apply costs_bind (lift_costs (eqKernel_costs slotPoint (Nat.le_of_eq hslot))); intro weights
    apply costs_bind sample_costs; intro beta
    apply Counted.bind (lift_costs (slots_costs _)); intro slots hslots
    apply Counted.bind (Counted.mono (k := gkrCost ((counts.stacking.depth.high + 1) / 2 - 1))
      (verifyGkrGrandProducts_costs slots) (by rw [hslots.2]; exact Sizes.le_refl _)
      fun r hr ↦ show r.2.1.length = counts.stacking.depth.high by rw [hr, hslots.1, hslots.2]; omega)
    intro x hx
    apply costs_bind (lift_costs (assertNonzero_costs _)); intro _
    apply costs_bind (lift_costs (oneHot_mask_costs _)); intro mask
    apply Counted.bind (lift_costs (busMasked_costs x.2.1 mask (Nat.le_of_eq hx))); intro m hm
    apply Counted.bind (nextScalars_costs 3); intro memory _
    apply costs_bind nextScalar_costs; intro mf
    apply costs_bind nextScalar_costs; intro bf
    apply costs_bind (lift_costs (indexMle_costs m hm)); intro mi
    apply costs_bind (lift_costs (indexMle_costs (x.2.1.take l.logBytecode) (k := counts.stacking.depth.high)
      (by simp only [List.length_take]; omega))); intro bi
    apply costs_bind nextScalar_costs; intro value
    apply costs_bind (lift_costs (costs_mapM_le (n := ⟨8, 0, 0⟩) (k := 2) _ (by simp) fun ⟨_, _⟩ _ ↦
      costs_le (costs_bind (add_costs _ _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
        costs_bind (mul_costs _ _) fun _ ↦ add_costs _ _) (by sizes_le))); intro inputs
    apply costs_bind (lift_costs (indexMle_costs (x.2.1.take 1) (k := 1) (List.length_take_le _ _))); intro ii
    apply costs_bind (lift_costs (costs_mapM_le (n := ⟨width + 12 * counts.stacking.depth.high + 4, 0, 0⟩)
      (k := counts.heights.length) _ (by simp only [List.length_zip]; omega) ?pad)); intro pads
    case pad =>
      intro z hz
      have := hheights z.2 (List.of_mem_zip hz).2
      exact costs_le (costs_bind (oneHot_mask_costs z.2) fun mask ↦
        Counted.bind (busMasked_costs x.2.1 mask (Nat.le_of_eq hx)) fun m hm ↦ paddingWeight_costs m z.1 hm)
        (by sizes_le)
    apply Counted.bind (fingerprints_costs weights memory inputs mi bi ii value _ _ _ _); intro p hp
    apply Counted.bind (fingerprints_costs weights memory inputs mi bi ii value _ _ mf bf); intro q hq
    apply Counted.bind (costs_le (costs_forIn_sum (n := fun z : (List BusBlock × List Val × List Val × Val) × Nat ↦
        sideCost select selectors + (z.1.1.map (blockGates degree)).sum • ⟨1, 0, 0⟩) _
      (I := fun i (s : Array Val × Array (Array SymForm) × Universal.Placements) ↦
        FormsWithin (((sides.take i).map grow).sum) degree s.2.1 ∧ valid s.2.2) ?side ?sideInit)
      (k := 3 • sideCost select selectors + ((l.push ++ l.pull ++ l.count).map (blockGates degree)).sum • ⟨1, 0, 0⟩)
      (by simp only [List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
            List.map_append, List.sum_append]
          sizes_le))
    case sideInit => exact ⟨by simpa using formsWithin_replicate _ degree, hvalid⟩
    case side =>
      intro i z s hz hs
      have hside : sides[i]? = some z.1.1 ∧ z.1.2.1.length ≤ 4 := by
        rcases i with _ | _ | _ | i <;> simp at hz <;> subst hz <;> simp [sides, hp, hq]
      obtain ⟨⟨bs, known, ws, shift⟩, side⟩ := z
      dsimp only at hside ⊢
      have hmem : ∀ b ∈ bs, b ∈ l.push ++ l.pull ++ l.count := by
        have := List.mem_of_getElem? hside.1
        simp only [sides, List.mem_cons, List.mem_nil_iff, or_false] at this
        rcases this with rfl | rfl | rfl <;> intro b hb <;> simp [hb]
      have hnext : ((sides.take (i + 1)).map grow).sum = ((sides.take i).map grow).sum + grow bs := by
        simp [List.take_add_one, hside.1]
      apply costs_le
      · apply Counted.bind (lift_costs (hselect side x.2.1 s.2.2 hs.2 hx)); intro y hy
        apply costs_bind (lift_costs (costs_mapM_le _ hside.2 fun _ _ ↦ add_costs _ _)); intro _
        apply costs_bind (lift_costs (dot_costs _ _ hy.1)); intro _
        apply Counted.bind (Counted.mono
          (costs_forIn_sum (n := fun w ↦ 0 + blockGates degree w.2 • ⟨1, 0, 0⟩) _
            (I := fun j (t : Array (Array SymForm) × Val) ↦ FormsWithin (((sides.take i).map grow).sum +
              (((y.1[1].zip bs).take j).map fun w ↦ 1 + termCount w.2).sum) degree t.1)
            ?block ?blockInit)
          (k := (bs.map (blockGates degree)).sum • ⟨1, 0, 0⟩) ?blockCost
          (Q := fun t ↦ FormsWithin (((sides.take (i + 1)).map grow).sum) degree t.1) ?blockPost)
        case blockInit => simpa using hs.1
        case blockCost =>
          have := sum_add_smul_le 0 ⟨1, 0, 0⟩ (fun w ↦ blockGates degree w.2) (y.1[1].zip bs)
          have := sum_zip_snd_le (blockGates degree) y.1[1] bs
          sizes_le
        case blockPost =>
          intro t ht
          refine formsWithin_mono ht ?_
          rw [List.take_of_length_le (Nat.le_of_eq rfl), hnext]
          exact Nat.add_le_add_left (sum_zip_snd_le (fun b ↦ 1 + termCount b) _ _) _
        case block =>
          intro j w t hw ht
          obtain ⟨selector, block⟩ := w
          dsimp only
          have hdeg := hblocks block (hmem block (List.of_mem_zip (List.mem_of_getElem? hw)).2)
          have hfst : block.coordinates.zipIdx.map Prod.fst = block.coordinates := by
            rw [List.zipIdx_eq_zip_range', List.map_fst_zip (by simp)]
          have hterms : (block.coordinates.zipIdx.map fun c ↦ c.1.terms.length).sum = termCount block := by
            simpa only [termCount, List.map_map, Function.comp_def] using
              congrArg (fun l : List LeanVM.Protocol.Verifier.Form ↦ (l.map (·.terms.length)).sum) hfst
          apply costs_le
          · apply Counted.bind (Counted.mono
              (costs_forIn_sum (n := fun c ↦ 0 + c.1.terms.length • ⟨2, 0, 0⟩) _
                (I := fun k (form : SymForm) ↦ form.size ≤ 1 +
                  ((block.coordinates.zipIdx.take k).map fun c ↦ c.1.terms.length).sum ∧ FormWithin degree form)
                ?coordinate ?coordinateInit)
              (k := termCount block • ⟨2, 0, 0⟩) ?coordinateCost
              (Q := fun form : SymForm ↦ form.size ≤ 1 + termCount block ∧ FormWithin degree form) ?coordinatePost)
            case coordinateInit =>
              exact ⟨Nat.le_trans Std.TreeMap.size_insert_le (by simp),
                formWithin_insert (formWithin_empty degree) (by simp)⟩
            case coordinateCost =>
              have := sum_add_smul_le 0 ⟨2, 0, 0⟩ (fun c ↦ c.1.terms.length) block.coordinates.zipIdx
              rw [hterms] at this
              sizes_le
            case coordinatePost =>
              intro form hform
              rw [List.take_of_length_le (Nat.le_of_eq rfl), hterms] at hform
              exact hform
            case coordinate =>
              intro k c form hc hf
              obtain ⟨coord, index⟩ := c
              dsimp only
              have hcoord := hdeg coord (List.fst_mem_of_mem_zipIdx (List.mem_of_getElem? hc))
              refine costs_le (Counted.bind (lift_costs (addTerms_costs form _ _ (mul := ⟨1, 0, 0⟩) hf.2
                fun t ht ↦ ?_)) fun g hg ↦ Counted.pure ⟨g, rfl, ?_, hg.2⟩) ?_
              · obtain ⟨⟨mon, c⟩, hmem, rfl⟩ := List.mem_map.mp ht
                exact ⟨hcoord _ (List.mem_mergeSort.mp hmem), mul_constant_costs _ _⟩
              · simp only [List.length_map, List.length_mergeSort] at hg
                simp only [List.take_add_one, hc, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
                  List.sum_append, List.sum_cons, List.sum_nil]
                omega
              · simp only [List.length_map, List.length_mergeSort]; sizes_le
            intro form hform
            have hlength : form.toList.length ≤ 1 + termCount block := by
              rw [Std.TreeMap.length_toList]; exact hform.1
            apply Counted.bind (lift_costs (Counted.mono (addTerms_costs _ form.toList selector (mul := ⟨3, 0, 0⟩)
              (formsWithin_get ht _ _) fun p hp ↦ ⟨hform.2 p hp, mul_costs _ _⟩)
              (Sizes.smul_le_smul_right _ hlength) fun f hf ↦ hf)); intro f hf
            apply costs_bind (lift_costs (mul_costs _ _)); intro _
            apply costs_bind (lift_costs (costs_le (evaluate_constants_costs form _ hform.2)
              (Sizes.smul_le_smul_right _ hform.1))); intro _
            apply costs_bind (lift_costs (add_costs _ _)); intro _
            apply costs_bind (lift_costs (mul_costs _ _)); intro _
            apply Counted.bind (lift_costs (add_costs _ _)); intro _ _
            refine Counted.pure ⟨_, rfl, formsWithin_mono (formsWithin_modify ht _ _ hf) ?_⟩
            simp only [List.take_add_one, hw, Option.toList_some, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil]
            omega
          · simp only [blockGates]; sizes_le
        intro t ht
        apply costs_bind (lift_costs (sum_costs _ (k := 2 * selectors)
          (by simp only [List.length_append]; omega))); intro _
        apply costs_bind (lift_costs (add_costs _ _)); intro _
        apply costs_bind (lift_costs (add_costs _ _)); intro _
        apply costs_bind (lift_costs (add_costs _ _)); intro _
        apply Counted.bind (lift_costs (add_costs _ _)); intro _ _
        exact Counted.pure ⟨_, rfl, ht, hy.2.2⟩
      · simp only [sideCost]; sizes_le
    intro s hs
    refine Counted.pure ⟨hx, ?_, fun c hc ↦ ?_, formsWithin_mono hs.1 (Nat.le_of_eq ?_)⟩
    · simp only [List.length_append, List.length_take, hx, hslot]
    · simp only [List.mem_append, List.mem_map, List.mem_cons, List.mem_nil_iff, or_false] at hc
      rcases hc with ⟨_, _, rfl⟩ | rfl | rfl
      · exact hm
      · exact hm
      · exact Nat.le_trans (List.length_take_le' _ _) (Nat.le_of_eq hx)
    · simp [sides, grow, formsBound]
  · simp only [busBalanceCost, LeanVM.Protocol.Verifier.busBits]; sizes_le

/-! ## The table sumcheck -/

theorem foldl_max_le {xs : List Nat} {bound init : Nat} (h : ∀ x ∈ xs, x ≤ bound) (hi : init ≤ bound) :
    xs.foldl max init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hi
  | cons x xs ih => exact ih (fun y hy ↦ h y (List.mem_cons_of_mem x hy)) (Nat.max_le.mpr ⟨hi, h x (by simp)⟩)

/-- The rows of the forms at the indices of a loop from `k` have at most the monomials of the forms from `k`. -/
theorem sum_rows_le {α : Type} (forms : Array (Array SymForm)) : ∀ (xs : List α) (k : Nat),
    ((xs.zipIdx k).map fun x ↦ (forms[x.2]!.toList.map (·.size)).sum).sum ≤
      ((forms.toList.drop k).map fun a ↦ (a.toList.map (·.size)).sum).sum
  | [], _ => by simp
  | _ :: xs, k => by
    have := sum_rows_le forms xs (k + 1)
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons]
    by_cases hk : k < forms.toList.length
    · rw [List.drop_eq_getElem_cons hk, List.map_cons, List.sum_cons,
        getElem!_of_toList (List.getElem?_eq_getElem hk)]
      omega
    · have hempty : forms[k]! = #[] := by
        rw [getElem!_def, ← Array.getElem?_toList, List.getElem?_eq_none (by omega)]
        rfl
      rw [List.drop_eq_nil_of_le (by omega)] at this
      rw [hempty, List.drop_eq_nil_of_le (by omega)]
      simp only [List.map_nil, List.sum_nil] at this ⊢
      omega

private theorem costs_mapM_sum_length {α β : Type} {f : α → Walk β} {n : α → Sizes} {Q : β → Prop}
    (xs : List α) (h : ∀ x ∈ xs, costs (f x) (n x) Q) :
    costs (xs.mapM f) (xs.map n).sum fun ys ↦ ys.length = xs.length ∧ ∀ y ∈ ys, Q y := by
  induction xs with
  | nil => exact costs_le (Counted.pure (by simp)) (by simp only [List.map_nil, List.sum_nil]; sizes_le)
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact costs_le (Counted.bind (h a (by simp)) fun y hy ↦ Counted.bind (ih fun x hx ↦ h x (by simp [hx]))
      fun ys hys ↦ Counted.pure ⟨by simp [hys.1], List.forall_mem_cons.mpr ⟨hy, hys.2⟩⟩)
      (by simp only [List.map_cons, List.sum_cons]; sizes_le)

/-- The sizes of the table sumcheck of `tables` with `heights` heights of at most `entries` entries, `rounds` rounds,
forms of at most `size` monomials of at most `degree` columns, and `powers` form powers. -/
def tableCost (tables : List Table) (heights rounds entries size degree powers : Nat) : Sizes :=
  heights • (entries • ⟨1, 0, 0⟩) + rounds • ⟨4 * tables.length + 1, 0, 0⟩ + rounds • (roundCost 4 + ⟨89, 0, 0⟩) +
    rounds • ⟨8 * tables.length + 4, 0, 0⟩ + tables.length • (rounds • ⟨3, 0, 0⟩) +
    (tables.map (·.width)).sum • ⟨4, 1, 0⟩ + tables.length • (⟨21, 0, 0⟩ + powers • ⟨4, 0, 0⟩) +
    size • ⟨3 * degree + 1, 0, 0⟩ + ⟨1, 0, 0⟩

/-- The table sumcheck runs at most `rounds` rounds, and each point of a table has at most `rounds` coordinates. -/
theorem tableSumcheck_costs (tables : List Table) (counts : Universal.Counts) (busForms : Array (Array SymForm))
    (formPowers equalityPoint : List Val) (target : Val) {rounds entries size degree : Nat}
    (hheights : ∀ h ∈ counts.heights, h.high ≤ rounds ∧ h.entries.length ≤ entries)
    (hforms : FormsWithin size degree busForms) :
    costs (Universal.tableSumcheck tables counts busForms formPowers equalityPoint target)
      (tableCost tables counts.heights.length rounds entries size degree formPowers.length)
      fun r ↦ ∀ e ∈ r, e.1.length ≤ rounds := by
  have hrounds : (counts.heights.map OneHot.high).foldl max 0 ≤ rounds := foldl_max_le (fun x hx ↦ by
    obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hx; exact (hheights h hh).1) (Nat.zero_le _)
  unfold Universal.tableSumcheck
  dsimp only
  apply costs_le
  · apply costs_bind (lift_costs (costs_mapM_le (n := entries • ⟨1, 0, 0⟩) _ (Nat.le_refl _) fun h hh ↦
      costs_le (oneHot_mask_costs h) (Sizes.smul_le_smul_right _ (hheights h hh).2))); intro below
    apply Counted.bind (lift_costs (Counted.mono (k := rounds • ⟨4 * tables.length + 1, 0, 0⟩)
      (costs_mapM (n := ⟨4 * tables.length + 1, 0, 0⟩) (Q := fun _ ↦ True) _ fun _ _ ↦ ?active)
      (Sizes.smul_le_smul_right _ (by simpa using hrounds)) fun active h ↦ show active.length ≤ rounds by
        simpa [h.1] using hrounds)); intro active hactive
    case active =>
      refine costs_le (costs_ite (costs_pure _) (Counted.bind (costs_mapM (Q := fun _ ↦ True) _
        fun _ _ ↦ add_costs _ _) fun cs hcs ↦ costs_bind (product_costs cs (k := tables.length)
          (by simp [hcs.1])) fun _ ↦ add_costs _ _)) (by simp only [List.length_map, List.length_range]; sizes_le)
    apply Counted.bind (costs_le (switchedSumcheck_costs target 4 _) (k := rounds • (roundCost 4 + ⟨89, 0, 0⟩))
      (Sizes.smul_le_smul_right _ (by simpa using hactive))); intro x hx
    apply costs_bind (costs_forIn_le (n := ⟨8 * tables.length + 4, 0, 0⟩) (k := rounds) _ _
      (by simp only [List.length_zipIdx, List.length_zip, List.length_reverse]; omega) fun _ _ _ ↦ ?weights)
    case weights =>
      refine costs_le (costs_bind (lift_costs (add_costs _ _)) fun _ ↦ costs_bind (lift_costs (add_costs _ _))
        fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦
        costs_bind (costs_forIn_le (n := ⟨8, 0, 0⟩) (k := tables.length) _ _ (by simp) fun _ _ _ ↦
          costs_bind (lift_costs (mux_costs _ _ _)) fun _ ↦ costs_bind (lift_costs (mul_costs _ _)) fun _ ↦
            costs_pure _) fun _ ↦ costs_pure _) (by sizes_le)
    intro _
    have hzip : (tables.zip below).length ≤ tables.length := by simp only [List.length_zip]; omega
    apply Counted.bind (costs_le (k := tables.length • (rounds • ⟨3, 0, 0⟩) + (tables.map (·.width)).sum • ⟨4, 1, 0⟩)
      (costs_mapM_sum_length (n := fun e ↦ rounds • ⟨3, 0, 0⟩ + e.1.width • ⟨4, 1, 0⟩)
        (Q := fun e : TableEvaluations ↦ e.1.length ≤ rounds) _ fun e _ ↦ ?row) ?rowsCost); intro rows hrows
    case row =>
      refine costs_le (Counted.bind (lift_costs (busMasked_costs _ e.2 (k := rounds)
        (by simpa [hx] using hactive))) fun point hpoint ↦ costs_bind (nextScalars_costs _) fun _ ↦
          Counted.pure hpoint) (by sizes_le)
    case rowsCost => exact sum_add_smul_le_of hzip (sum_zip_fst_le (·.width) tables below)
    have hloop : (rows.zipIdx).length ≤ tables.length := by
      simp only [List.length_zipIdx]; have := hrows.1; simp only [List.length_zip] at this; omega
    apply costs_bind (costs_le (costs_forIn_sum (n := fun z ↦ (⟨21, 0, 0⟩ + formPowers.length • ⟨4, 0, 0⟩) +
        (busForms[z.2]!.toList.map (·.size)).sum • ⟨3 * degree + 1, 0, 0⟩) _ (I := fun _ _ ↦ True)
        (fun _ z _ _ _ ↦ ?table) trivial)
      (k := tables.length • (⟨21, 0, 0⟩ + formPowers.length • ⟨4, 0, 0⟩) + size • ⟨3 * degree + 1, 0, 0⟩) ?tablesCost);
      intro _
    case table =>
      refine costs_le (costs_bind (lift_costs (costs_mapM_sum (n := fun f ↦ 0 + f.size • ⟨3 * degree + 1, 0, 0⟩)
          (Q := fun _ ↦ True) _ fun f hf ↦ costs_le
            (evaluate_costs f _ (formsWithin_row hforms z.2 f (by simpa using hf)))
            (by sizes_le))) fun _ ↦
        costs_bind (lift_costs (dot_costs formPowers _ (Nat.le_refl _))) fun _ ↦
        costs_bind (lift_costs (mul_costs _ _)) fun _ ↦
        costs_bind (lift_costs (add_costs _ _)) fun _ ↦ Counted.pure ⟨_, rfl, trivial⟩) ?_
      · have := sum_add_smul_le 0 ⟨3 * degree + 1, 0, 0⟩ (·.size) busForms[z.2]!.toList
        sizes_le
    case tablesCost => exact sum_add_smul_le_of hloop (Nat.le_trans (sum_rows_le busForms _ 0) hforms.1)
    apply costs_bind (lift_costs (assertEq_costs _ _)); intro _
    exact Counted.pure hrows.2
  · simp only [tableCost]; sizes_le

/-! ## The claims of the Keccak reduction -/

private theorem powers_length_costs (base : Val) (count : Nat) :
    costs (powers base count) (count • ⟨3, 0, 0⟩) fun xs ↦ xs.length = count := by
  simp only [powers, Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine costs_le (Counted.bind (costs_forIn_index _ (I := fun i (b : Val × Array Val) ↦ b.2.size = i)
    (n := ⟨3, 0, 0⟩) (fun i _ b _ _ hb ↦ ?_) rfl) fun b hb ↦ Counted.pure (by simpa using hb)) (by sizes_le)
  exact costs_le (Counted.bind (mul_costs _ _) fun _ _ ↦ Counted.pure ⟨_, rfl, by simp [hb]⟩) (by sizes_le)

/-- The claims of the Keccak reduction. `weights` bounds the output weights of at most `keccakOutputWords` words. -/
theorem keccakClaims_costs (out input : List Val) {weights : Sizes} {P : List Val → Prop}
    (hweights : ∀ ws : List Val, ws.length ≤ LeanVM.Protocol.Verifier.keccakOutputWords →
      costs (KeccakGkr.outputWeights ws) weights P) :
    costs (keccakClaims out input)
      (⟨5, 1, 0⟩ + (LeanVM.Protocol.Verifier.keccakOutputWords +
          LeanVM.Protocol.Verifier.keccakInputWords) • ⟨3, 0, 0⟩ +
          weights +
        (LeanVM.Protocol.Verifier.keccakOutputWords + LeanVM.Protocol.Verifier.keccakInputWords) • ⟨4, 0, 0⟩)
      fun r ↦ P r.1.1 ∧ r.2.1.length ≤ LeanVM.Protocol.Verifier.keccakInputWords := by
  unfold keccakClaims
  simp only [List.splitAt_eq]
  exact costs_le (Counted.bind sample_costs fun s _ ↦
    Counted.bind (lift_costs (powers_length_costs s _)) fun ws hws ↦
    Counted.bind (lift_costs (hweights _ (List.length_take_le _ _))) fun _ ho ↦
    costs_bind (lift_costs (dot_costs _ out (List.length_take_le _ _))) fun _ ↦
    costs_bind (lift_costs (dot_costs _ input (k := LeanVM.Protocol.Verifier.keccakInputWords)
      (by simp [hws]))) fun _ ↦
    Counted.pure ⟨ho, by simp [hws]⟩) (by sizes_le)

end VerifierCircuit.Count

end
