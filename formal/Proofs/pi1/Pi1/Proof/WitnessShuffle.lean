module

public import Pi1.Proof.WitnessGates

/-!
# The shuffles

Shuffle `k` has the rows `o_k … o_k + n_k` of each half of the record table, and only these rows have level `k`
(`level_at`, `level_block`). `π` keeps the level of each row, so it permutes the rows of each shuffle, and the fields
of each row read its record (`record_value`). So each shuffle holds on the witness (**`shuffles_hold`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1 Pi1.Statement LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit (Circuit Ext Record Gate Permutation Shuffle readExt words)

/-- Each row of a flattened list is a row of one part. -/
theorem flatMap_index {α β : Type} (l : List β) (f : β → List α) {z : ℕ} (hz : z < (l.flatMap f).length) :
    ∃ k, ∃ hk : k < l.length, ∃ t < (f l[k]).length, z = ((l.take k).flatMap f).length + t := by
  induction l generalizing z with
  | nil => simp only [List.flatMap_nil, List.length_nil, not_lt_zero] at hz
  | cons b l ih =>
    by_cases hb : z < (f b).length
    · exact ⟨0, by simp, z, hb, by simp only [List.take_zero, List.flatMap_nil, List.length_nil, zero_add]⟩
    · obtain ⟨k, hk, t, ht, hzt⟩ := ih (z := z - (f b).length)
        (by simp only [List.flatMap_cons, List.length_append] at hz; omega)
      exact ⟨k + 1, by simpa using hk, t, by simpa only [List.getElem_cons_succ] using ht, by
        simp only [List.take_succ_cons, List.flatMap_cons, List.length_append]; omega⟩

theorem rightpad_getElem? {α : Type} (l : List α) (n : ℕ) (a : α) {i : ℕ} (hi : i < l.length) :
    (l.rightpad n a)[i]? = l[i]? := by
  simp only [List.rightpad, List.getElem?_append_left hi]

theorem rightpad_pad {α : Type} (l : List α) {n : ℕ} (a : α) {i : ℕ} (hi : l.length ≤ i) (hn : i < n) :
    (l.rightpad n a)[i]? = some a := by
  simp only [List.rightpad, List.getElem?_append_right hi, List.length_replicate,
    show i - l.length < n - l.length by omega, getElem?_pos, List.getElem_replicate]

/-- A permutation of the rows below `n` permutes the list. -/
theorem perm_of_injOn {α : Type} [Inhabited α] (u v : List α) (hlen : v.length = u.length) (τ : ℕ → ℕ)
    (hτ : ∀ t < u.length, τ t < u.length) (hinj : ∀ a < u.length, ∀ b < u.length, τ a = τ b → a = b)
    (hv : ∀ t (ht : t < v.length), v[t] = u[τ t]'(hτ t (hlen ▸ ht))) : u.Perm v := by
  set n := u.length
  have himg : (Finset.range n).image τ = Finset.range n :=
    Finset.eq_of_subset_of_card_le (fun x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_range.mpr (hτ t (Finset.mem_range.mp ht)))
      (by rw [Finset.card_image_of_injOn fun a ha b hb ↦ hinj a (by simpa using ha) b (by simpa using hb)])
  have hrange : ((List.range n).map τ).Perm (List.range n) := by
    refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_range.map_on fun a ha b hb ↦
      hinj a (by simpa only [List.mem_range] using ha) b (by simpa only [List.mem_range] using hb)) List.nodup_range ?_
    ext a
    simp only [List.mem_toFinset, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact hτ t ht
    · intro ha
      obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp (himg ▸ Finset.mem_range.mpr ha)
      exact ⟨t, Finset.mem_range.mp ht, hta⟩
  have hu : u = (List.range n).map fun i ↦ u[i]! :=
    List.ext_getElem (by simp [n]) fun i h1 _ ↦ by simp [h1]
  have hv' : v = ((List.range n).map τ).map fun i ↦ u[i]! :=
    List.ext_getElem (by simp [n, hlen]) fun i h1 _ ↦ by
      simp only [hv i h1, List.getElem!_eq_getElem?_getD, List.map_map, List.getElem_map, List.getElem_range,
        Function.comp_apply, List.getElem?_eq_getElem (hτ i (hlen ▸ h1)), Option.getD_some]
  rw [hv']
  conv_lhs => rw [hu]
  exact (hrange.map _).symm

/-- `o_k`, the first row of shuffle `k` in each half of the record table. -/
def startOf (c : Circuit) (k : ℕ) : ℕ := ((c.shuffles.toList.take k).flatMap (·.src)).length

theorem zipIdx_start (c : Circuit) (k : ℕ) :
    ((c.shuffles.toList.zipIdx.take k).flatMap fun p ↦ List.replicate p.1.src.length p.2).length = startOf c k := by
  simp only [startOf, List.length_flatMap, List.length_replicate]
  conv_rhs => rw [← List.zipIdx_map_fst 0 c.shuffles.toList, ← List.map_take, List.map_map]
  rfl

theorem records_total (c : Circuit) : (c.shuffles.toList.flatMap (·.src)).length ≤ 2 ^ recordVars c := by
  have h1 := le_two_pow_bits ((c.shuffles.toList.map (·.src.length)).sum)
  have h2 : 2 ^ bits ((c.shuffles.toList.map (·.src.length)).sum) ≤ 2 ^ recordVars c :=
    Nat.pow_le_pow_right two_pos (le_max_left _ _)
  rw [List.length_flatMap]
  omega

/-- **Row `o_k + t` of a half has level `k`.** -/
theorem level_at {c : Circuit} {k t : ℕ} (hk : k < c.shuffles.toList.length)
    (ht : t < c.shuffles.toList[k].src.length) : (halfLevels c)[startOf c k + t]? = some k := by
  have hget := flatMap_getElem? c.shuffles.toList.zipIdx (fun p ↦ List.replicate p.1.src.length p.2)
    (k := k) (t := t) (by simpa only [List.length_zipIdx, Array.length_toList] using hk) (by simpa using ht)
  simp only [zipIdx_start, List.getElem_zipIdx, Nat.zero_add, List.getElem?_replicate, ht, ↓reduceIte] at hget
  rw [halfLevels, rightpad_getElem? _ _ _ (List.getElem?_eq_some_iff.mp hget).1, hget]

/-- **A row of level `k` is a row of shuffle `k`.** -/
theorem level_block {c : Circuit} {k z : ℕ} (hk : k < c.shuffles.toList.length) (hz : z < 2 ^ recordVars c)
    (hlev : (halfLevels c)[z]? = some k) : startOf c k ≤ z ∧ z < startOf c k + c.shuffles.toList[k].src.length := by
  set l := c.shuffles.toList.zipIdx.flatMap fun p ↦ List.replicate p.1.src.length p.2
  by_cases hzl : z < l.length
  · obtain ⟨k', hk', t, ht, rfl⟩ := flatMap_index _ _ hzl
    simp only [List.getElem_zipIdx, List.length_replicate, Nat.zero_add] at ht
    rw [zipIdx_start] at hlev ⊢
    rw [level_at (by simpa only [Array.length_toList, List.length_zipIdx] using hk') ht] at hlev
    obtain rfl := Option.some.inj hlev
    omega
  · have hle : (c.shuffles.toList.zipIdx.flatMap fun (s, level) ↦ List.replicate s.src.length level).length ≤ z :=
      not_lt.mp hzl
    rw [halfLevels, rightpad_pad _ _ hle hz] at hlev
    simp only [Array.length_toList, Option.some.injEq] at hlev hk
    omega

theorem record_src {c : Circuit} {k t : ℕ} (hk : k < c.shuffles.toList.length)
    (ht : t < c.shuffles.toList[k].src.length) :
    (recordsOf c)[startOf c k + t]? = some (some c.shuffles.toList[k].src[t]) := by
  have hget := flatMap_getElem? c.shuffles.toList (fun s ↦ s.src.map some) hk (t := t) (by simpa using ht)
  have hstart : ((c.shuffles.toList.take k).flatMap fun s ↦ s.src.map some).length = startOf c k := by
    simp only [List.length_flatMap, List.length_map, List.map_take, startOf]
  simp only [hstart, List.getElem?_map, List.getElem?_eq_getElem ht, Option.map_some] at hget
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have htot : (c.shuffles.toList.flatMap fun s ↦ s.src.map some).length ≤ 2 ^ recordVars c := by
    simpa only [List.length_flatMap, List.length_map] using records_total c
  rw [recordsOf, List.getElem?_append_left (by simp [List.rightpad]; omega), rightpad_getElem? _ _ _ hlt, hget]

theorem record_dst {c : Circuit} (heq : (c.shuffles.all fun s ↦ s.src.length = s.dst.length) = true) {k t : ℕ}
    (hk : k < c.shuffles.toList.length) (ht : t < c.shuffles.toList[k].src.length) :
    ∃ htd : t < c.shuffles.toList[k].dst.length,
      (recordsOf c)[2 ^ recordVars c + (startOf c k + t)]? = some (some c.shuffles.toList[k].dst[t]) := by
  have hsd : ∀ s ∈ c.shuffles.toList, s.dst.length = s.src.length := fun s hs ↦
    (by simpa using (Array.all_eq_true_iff_forall_mem.mp heq) s (by simpa using hs) : s.src.length = s.dst.length).symm
  have htd : t < c.shuffles.toList[k].dst.length := by rw [hsd _ (List.getElem_mem hk)]; exact ht
  refine ⟨htd, ?_⟩
  have hget := flatMap_getElem? c.shuffles.toList (fun s ↦ s.dst.map some) hk (t := t) (by simpa using htd)
  have hstart : ((c.shuffles.toList.take k).flatMap fun s ↦ s.dst.map some).length = startOf c k := by
    simp only [startOf, List.length_flatMap, List.length_map]
    exact congrArg List.sum (List.map_congr_left fun s hs ↦ hsd s (List.mem_of_mem_take hs))
  simp only [hstart, List.getElem?_map, List.getElem?_eq_getElem htd, Option.map_some] at hget
  have hlt := (List.getElem?_eq_some_iff.mp hget).1
  have hdst : (c.shuffles.toList.flatMap fun s ↦ s.dst.map some).length =
      (c.shuffles.toList.flatMap (·.src)).length := by
    simp only [List.length_flatMap, List.length_map]
    exact congrArg List.sum (List.map_congr_left fun s hs ↦ hsd s hs)
  have htot := records_total c
  have hpad : ((c.shuffles.toList.flatMap fun s ↦ s.src.map some).rightpad (2 ^ recordVars c) none).length =
      2 ^ recordVars c := by
    simp only [List.rightpad, List.length_append, List.length_replicate, List.length_flatMap, List.length_map]
    rw [List.length_flatMap] at htot
    omega
  rw [recordsOf, List.getElem?_append_right (by omega), hpad, Nat.add_sub_cancel_left,
    rightpad_getElem? _ _ _ hlt, hget]

theorem levels_le {c : Circuit} {z v : ℕ} (hv : (halfLevels c)[z]? = some v) : v ≤ c.shuffles.toList.length := by
  have hmem := List.mem_of_getElem? hv
  simp only [halfLevels, List.rightpad, List.mem_append, List.mem_flatMap, List.mem_replicate] at hmem
  rcases hmem with ⟨⟨s, k⟩, hsk, -, rfl⟩ | ⟨-, rfl⟩
  · exact (List.getElem?_eq_some_iff.mp (List.mk_mem_zipIdx_iff_getElem?.mp hsk)).1.le
  · exact le_rfl

theorem level_inj {v v' : ℕ} (hv : v < 2 ^ 64) (hv' : v' < 2 ^ 64)
    (h : ofK (K.ofLane v.toUInt64) = ofK (K.ofLane v'.toUInt64)) : v = v' := by
  have := congrArg (fun k : K ↦ k.lane.toNat) (ofK_injective h)
  simp only [Nat.toUInt64, UInt64.toNat_ofNat'] at this
  omega

variable {c : Circuit} {bytecode : List UInt64} {L : Layout} {W : ℕ → ℕ → K} {ports : List E} {σ : ℕ → ℕ}
  (h : Tables c bytecode L W ports σ)
include h

/-- **Row `r` of each half has its level.** -/
theorem record_level {r v : ℕ} (hr : r < 2 ^ recordVars c) (hv : (halfLevels c)[r]? = some v) :
    recordField L (fun g x ↦ ofK (W g x)) r 0 = ofK (K.ofLane v.toUInt64) ∧
      recordField L (fun g x ↦ ofK (W g x)) (2 ^ recordVars c + r) 0 = ofK (K.ofLane v.toUInt64) := by
  have hvars : (fPlaced c bytecode).1[68]!.vars = recordVars c + 1 := by
    rw [fPlaced_vars c bytecode (by omega)]
    simp only [Nat.reduceLT, ↓reduceIte, lt_self_iff_false]
  have hlen := halfLevels_length c
  have hcol : ∀ r' < 2 ^ (recordVars c + 1), (halfLevels c ++ halfLevels c)[r']? = some v →
      recordField L (fun g x ↦ ofK (W g x)) r' 0 = ofK (K.ofLane v.toUInt64) := by
    intro r' hr' hv'
    simp only [recordField, ↓reduceIte, (tables_records h).2.1]
    rw [polyAt_setupFixed c bytecode h.bytecodeSize W h.fixedWords (by omega) (fixed_vars h (by omega))
      (by rw [hvars]; exact hr')]
    simp only [fixedColumn, levColumn, Nat.reduceLT, ↓reduceIte, List.getElem!_eq_getElem?_getD, List.getElem?_map, hv',
      Option.map_some, Option.getD_some]
  refine ⟨hcol r (by rw [pow_succ]; omega) (by rw [List.getElem?_append_left (by omega), hv]),
    hcol _ (by rw [pow_succ]; omega) (by rw [List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left, hv])⟩

/-- **The fields of a record row read the record's operands.** -/
theorem record_value {r : ℕ} (hr : r < 2 ^ (recordVars c + 1)) {a b : Ext}
    (hrec : (recordsOf c)[r]? = some (some (a, b))) :
    recordField L (fun g x ↦ ofK (W g x)) r 1 = readExt (fun k ↦ (witnessOf c L W ports).getD k 0) a ∧
      recordField L (fun g x ↦ ofK (W g x)) r 2 = readExt (fun k ↦ (witnessOf c L W ports).getD k 0) b := by
  have hmem : some (a, b) ∈ recordsOf c := List.mem_of_getElem? hrec
  obtain ⟨h1, h2⟩ := nodesOf_record c hmem
  have hcell : ∀ cell, cell ∈ a.toList ∨ cell ∈ b.toList → cell < c.cells := fun cell hcell ↦
    h.wellFormed.1 _ (List.mem_append_left _ (record_cell_slot c hmem hcell))
  have hv : ∀ k < 2, varsAt c (59 + k) = recordVars c + 1 := fun k hk ↦ by
    simp only [varsAt, show ¬59 + k < 4 by omega, ↓reduceIte, show ¬59 + k < 54 by omega, show ¬59 + k < 58 by omega,
      show 59 + k ≠ 58 by omega, show 59 + k < 61 by omega]
  have hu59 : ((offsetsOf c)[59]! + r, (nodesOf c).node a false) ∈ usesOf c :=
    (mem_usesOf c).mpr ⟨59, by omega, r, by rw [hv 0 (by omega)]; exact hr,
      by simp [nodeAt, hrec, List.getD_eq_getElem?_getD], rfl⟩
  have hu60 : ((offsetsOf c)[60]! + r, (nodesOf c).node b false) ∈ usesOf c :=
    (mem_usesOf c).mpr ⟨60, by omega, r, by rw [hv 1 (by omega)]; exact hr,
      by simp [nodeAt, hrec, List.getD_eq_getElem?_getD], rfl⟩
  constructor
  · rw [read_false h h1 hu59 fun j ↦ hcell _ (Or.inl (Vector.mem_toList_iff.mpr (Vector.getElem_mem j.isLt))),
      value_block h (by omega) (by rw [hv 0 (by omega)]; exact hr), show 59 = 57 + 2 from rfl,
      valuesOf_tail c bytecode (by omega)]
    simp only [recordField, Fin.isValue, one_ne_zero, ↓reduceIte, (tables_records h).2.2, Fin.coe_ofNat_eq_mod,
      Nat.one_mod, tsub_self, List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add, Nat.reduceAdd,
      Order.lt_two_iff, zero_le, getElem?_pos, List.getElem_cons_zero, Option.getD_some, Nat.reduceLT, getElem!_pos,
      List.getElem_cons_succ]
  · rw [read_false h h2 hu60 fun j ↦ hcell _ (Or.inr (Vector.mem_toList_iff.mpr (Vector.getElem_mem j.isLt))),
      value_block h (by omega) (by rw [hv 1 (by omega)]; exact hr), show 60 = 57 + 3 from rfl,
      valuesOf_tail c bytecode (by omega)]
    simp only [recordField, Fin.isValue, Fin.reduceEq, ↓reduceIte, (tables_records h).2.2, Fin.coe_ofNat_eq_mod,
      Nat.mod_succ, Nat.add_one_sub_one, List.getD_eq_getElem?_getD, List.length_cons, List.length_nil, zero_add,
      Nat.reduceAdd, Order.lt_two_iff, Std.le_refl, getElem?_pos, List.getElem_cons_succ, List.getElem_cons_zero,
      Option.getD_some, Nat.lt_add_one, getElem!_pos]

/-- **The shuffles hold** on the witness. `π` keeps the level of each row, so it maps the rows of each shuffle to
themselves, and the destinations are the sources in the order of `π`. -/
theorem shuffles_hold : ∀ s ∈ c.shuffles, s.Holds fun k ↦ (witnessOf c L W ports).getD k 0 := by
  intro s hs
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (Array.mem_toList_iff.mpr hs)
  obtain ⟨π, hinj, hπ⟩ := h.copyHolds.2
  rw [(tables_records h).1] at hinj hπ
  have hlen := halfLevels_length c
  have hsize : c.shuffles.toList.length < 2 ^ 64 := by simpa using h.wellFormed.2.2
  have hrow : ∀ t < c.shuffles.toList[k].src.length, startOf c k + t < 2 ^ recordVars c := fun t ht ↦
    hlen ▸ (List.getElem?_eq_some_iff.mp (level_at hk ht)).1
  have hblock : ∀ t < c.shuffles.toList[k].src.length, startOf c k ≤ π (startOf c k + t) ∧
      π (startOf c k + t) < startOf c k + c.shuffles.toList[k].src.length := by
    intro t ht
    obtain ⟨hπlt, -, hfield⟩ := hπ _ (hrow t ht)
    obtain ⟨v, hv⟩ : ∃ v, (halfLevels c)[π (startOf c k + t)]? = some v :=
      ⟨_, List.getElem?_eq_getElem (hlen ▸ hπlt)⟩
    have h0 := congrFun hfield 0
    rw [(record_level h (hrow t ht) (level_at hk ht)).2, (record_level h hπlt hv).1] at h0
    obtain rfl := level_inj (by omega) (lt_of_le_of_lt (levels_le hv) hsize) h0
    exact level_block hk hπlt hv
  have hsd : c.shuffles.toList[k].src.length = c.shuffles.toList[k].dst.length := by
    simpa only [Array.getElem_toList,
      decide_eq_true_eq] using (Array.all_eq_true_iff_forall_mem.mp h.shufflesEqual) _ hs
  refine perm_of_injOn _ _ (by rw [List.length_map, List.length_map, hsd]) (fun t ↦ π (startOf c k + t) - startOf c k)
    (fun t ht ↦ ?_) (fun a ha b hb hab ↦ ?_) (fun t ht ↦ ?_)
  · rw [List.length_map] at ht ⊢
    have := hblock t ht
    omega
  · rw [List.length_map] at ha hb
    have h1 := hblock a ha
    have h2 := hblock b hb
    have := hinj (Finset.mem_coe.mpr (Finset.mem_range.mpr (hrow a ha)))
      (Finset.mem_coe.mpr (Finset.mem_range.mpr (hrow b hb))) (by omega)
    omega
  · rw [List.length_map, ← hsd] at ht
    have hτ := hblock t ht
    obtain ⟨htd, hdst⟩ := record_dst h.shufflesEqual hk ht
    have hsrc := record_src hk (t := π (startOf c k + t) - startOf c k) (by omega)
    rw [show startOf c k + (π (startOf c k + t) - startOf c k) = π (startOf c k + t) by omega] at hsrc
    obtain ⟨hπlt, -, hfield⟩ := hπ _ (hrow t ht)
    have hd := record_value h (by rw [pow_succ]; have := hrow t ht; omega) hdst
    have hs := record_value h (by rw [pow_succ]; omega) hsrc
    simp only [List.getElem_map, Prod.map]
    exact Prod.ext (hd.1.symm.trans ((congrFun hfield 1).trans hs.1))
      (hd.2.symm.trans ((congrFun hfield 2).trans hs.2))

end Pi1.Proof

end
