module

public import VerifierCircuit.Proof.SizesUAnnounced
public import VerifierCircuit.Proof.SizesUBaseReplay

/-! # The class that honest announced sizes give

Where the announced scalars hold the memory log, the row counts and the rate of an admitted class `c` of the range
with a stack log at most the capacity, `Range.find` decodes them to `c` and keeps the builder (`find_replay`). The
stack of `c` fits the stack of the circuit (`class_stack`), and the one-hot of an announced size has an honest run
(`announcedSize_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (Layout busBits tables tableLogFloors)
open Spec.VerifierCircuit.Universal (Range)

private theorem words_of_small :
    ∀ ns : List Nat, (∀ n ∈ ns, n < 2 ^ 64) →
      ((ns.map eOfNat).mapM fun v => if v.c1 = 0 ∧ v.c2 = 0 then some v.c0.lane.toNat else none) = some ns
  | [], _ => rfl
  | n :: ns, small => by
    rw [List.map_cons, List.mapM_cons, words_of_small ns fun m hm => small m (List.mem_cons_of_mem _ hm)]
    have : (eOfNat n).c0.lane.toNat = n := UInt64.toNat_ofNat_of_lt' (small n List.mem_cons_self)
    simp only [show (eOfNat n).c1 = 0 from rfl, show (eOfNat n).c2 = 0 from rfl, and_self, ite_true, this]
    rfl

/-- The scalars of an admitted class of the range with a stack log at most the capacity decode to the class. -/
theorem find_replay {r : Range} {code : List K} {vs : List Val} {s : Builder} {c : Shape} {lc : Layout}
    {ns : List Nat} (has : r.has c = true) (fixed : c.layout code = some lc) (fits : lc.stackLog ≤ r.capacity)
    (len : ns.length = tables.length) (classes : rowHeights ns = c.tableLogHeights)
    (values : vs.map (eval (s.values[·]!)) = eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate])) :
    (r.find vs code).run s = some (some c, s) := by
  obtain ⟨memory, -, -, heights⟩ := fixed_rows_valid fixed
  obtain ⟨-, rate, -, -⟩ := fixed_layout_limits fixed
  have rowsSmall : ∀ n ∈ ns, n < 2 ^ 64 := by
    intro n hn
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hn
    have jf : j < tableLogFloors.length := (len.trans (by rfl : tables.length = tableLogFloors.length)) ▸ hj
    have jh : j < (rowHeights ns).length := by simp [rowHeights, hj, jf]
    have h30 := heights _ (by rw [← classes]; exact List.getElem_mem jh)
    simp only [rowHeights, List.getElem_zipWith] at h30
    exact Nat.lt_of_le_of_lt ((log2Ceil_le _ 30).mp (le_trans (le_max_left _ _) h30)) (by decide)
  have words : ((vs.map (·.assigned (s.values[·]!))).mapM fun v =>
      if v.c1 = 0 ∧ v.c2 = 0 then some v.c0.lane.toNat else none) = some (c.logMemory :: (ns ++ [c.logInvRate])) := by
    change ((vs.map (eval (s.values[·]!))).mapM _) = _
    rw [values, show eOfNat c.logMemory :: (ns.map eOfNat ++ [eOfNat c.logInvRate]) =
      (c.logMemory :: (ns ++ [c.logInvRate])).map eOfNat by simp]
    refine words_of_small _ fun n hn => ?_
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | hn | rfl
    · exact memory
    · exact rowsSmall n hn
    · exact Nat.lt_of_le_of_lt rate (by decide)
  have decoded : (⟨(c.logMemory :: (ns ++ [c.logInvRate]))[0]!,
      (((c.logMemory :: (ns ++ [c.logInvRate])).drop 1).take tables.length).zipWith
        (fun rows floor => max (log2Ceil rows) floor) tableLogFloors,
      (c.logMemory :: (ns ++ [c.logInvRate]))[1 + tables.length]!⟩ : Shape) = c := by
    have cut : ((c.logMemory :: (ns ++ [c.logInvRate])).drop 1).take tables.length = ns := by simp [← len]
    have last : (c.logMemory :: (ns ++ [c.logInvRate]))[1 + tables.length]! = c.logInvRate := by
      rw [getElem!_pos _ _ (by simp [len]; omega)]
      simp [Nat.add_comm 1, List.getElem_append_right, len]
    have first : (c.logMemory :: (ns ++ [c.logInvRate]))[0]! = c.logMemory := rfl
    rw [cut, last, first]
    change (⟨c.logMemory, rowHeights ns, c.logInvRate⟩ : Shape) = c
    rw [classes]
  unfold Range.find
  rw [StateT.run_bind, announcedValues_run]
  change (StateT.run (match ((vs.map (·.assigned (s.values[·]!))).mapM fun v =>
      if v.c1 = 0 ∧ v.c2 = 0 then some v.c0.lane.toNat else none) with
    | some words =>
      let c : Shape := ⟨words[0]!, ((words.drop 1).take tables.length).zipWith
        (fun rows floor => max (log2Ceil rows) floor) tableLogFloors, words[1 + tables.length]!⟩
      pure (if (r.has c && (c.layout code).any (·.stackLog ≤ r.capacity)) = true then some c else none)
    | _ => pure none) s) = _
  rw [words]
  dsimp only
  rw [decoded, fixed]
  simp [has, fits]

private theorem le_log2Ceil_pow (h : Nat) : h ≤ log2Ceil (2 ^ h) := by
  rcases Nat.lt_or_ge (log2Ceil (2 ^ h)) h with lt | ge
  · have := (log2Ceil_le (2 ^ h) (h - 1)).mp (by omega)
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) (show h - 1 < h by omega)
    omega
  · exact ge

/-- An admitted class of the range with a stack log at most the capacity has the stack log of its total, and its
stack fits the stack of the circuit. -/
theorem class_stack {r : Range} {code : List K} {l : Layout} (hr : r.layout code = some l) {c : Shape} {lc : Layout}
    (has : r.has c = true) (fixed : c.layout code = some lc) (fits : lc.stackLog ≤ r.capacity) :
    lc.stackLog = max LeanVM.Parameters.Whir.minLogStack
        (log2Ceil (stackTotal l.logBytecode c.logMemory c.tableLogHeights)) ∧
      stackTotal l.logBytecode c.logMemory c.tableLogHeights ≤ 2 ^ l.stackLog := by
  obtain ⟨_, _, _, _, highLayout, highBuilt, rfl⟩ := range_layout_facts hr
  obtain ⟨built, sameHeights, -, -⟩ := fixed_facts fixed
  obtain ⟨logLength, hlog, -, -, -, -, -, -, -, stack, -, -, -⟩ := buildLayout_parts built
  obtain ⟨logLength', hlog', -, -, -, -, -, highRows, highZip, highStack, -, highBytecode, -⟩ :=
    buildLayout_parts highBuilt
  rw [hlog] at hlog'
  cases hlog'
  have cLength : c.tableLogHeights.length = tables.length := (fixed_rows_valid fixed).2.1
  obtain ⟨_, highLength, -, -, memoryBelow, -, -, -, -, -, window⟩ := class_window hr has cLength
  have stackLog : lc.stackLog = max LeanVM.Parameters.Whir.minLogStack
      (log2Ceil (stackTotal (logLength - busBits) c.logMemory c.tableLogHeights)) := by
    rw [stack, sameHeights, (placementsOf_stack _ _ _).1, stackTotal_groups]
    rfl
  have floors : tableLogFloors.length = tables.length := by decide
  have heightsBelow : List.Forall₂ (· ≤ ·) c.tableLogHeights highLayout.tableLogHeights := by
    rw [highZip, List.forall₂_iff_get]
    refine ⟨by simp [cLength, highLength, floors], fun i h₁ h₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_zipWith, List.getElem_map]
    have := (window i (by omega)).2.2.1
    rw [getElem!_pos c.tableLogHeights i h₁, getElem!_pos r.high.tableLogHeights i (by omega)] at this
    exact this.trans ((le_log2Ceil_pow _).trans (Nat.le_max_left _ _))
  have below : lc.stackLog ≤ highLayout.stackLog := by
    rw [stack, highStack, sameHeights]
    exact stackLog_mono _ _ _ _ _ memoryBelow heightsBelow
  refine ⟨by rw [stackLog, highBytecode], ?_⟩
  change stackTotal highLayout.logBytecode c.logMemory c.tableLogHeights ≤ 2 ^ min highLayout.stackLog r.capacity
  rw [highBytecode]
  exact ((log2Ceil_le _ _).mp (Nat.le_max_right LeanVM.Parameters.Whir.minLogStack _)).trans
    (Nat.pow_le_pow_right (by decide) (stackLog ▸ Nat.le_min.mpr ⟨below, fits⟩))

/-- `mapM` of honest runs, with a bound of each output that depends on its input and keeps where an assignment agrees
with an earlier builder, as a reading does. -/
theorem HonestBuild.mapMReads {α β : Type} (f : β → Build α) (B : β → α → Builder → Prop)
    (grow : ∀ {x y s t}, B x y s → s.values.size ≤ t.values.size → (∀ w, Agrees w t → Agrees w s) → B x y t)
    (xs : List β) {s : Builder} (hs : Allocated s) (h : Honest s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → Honest t → s.values.size ≤ t.values.size → HonestBuild t (f x) (B x)) :
    HonestBuild s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys) := by
  induction xs generalizing s with
  | nil => exact HonestBuild.pure hs h .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs h (Nat.le_refl _)).bind fun y t ht wt st _ hy => ?_
    exact (ih ht wt fun x' hx' u hu wu tu => step x' (by simp [hx']) u hu wu (st.trans tu)).bind
      fun ys u hu wu tu back hys => HonestBuild.pure hu wu (.cons (grow hy tu back) hys)

/-- At a value in the interval whose scalar the announced value reads, the one-hot of an announced size has an honest
run that reads as the value. -/
theorem announcedSize_replay {s : Builder} (hs : Allocated s) (h : Honest s) {low high value : Nat}
    (lowV : low ≤ value) (valueHigh : value ≤ high) {announced : Val} (ha : ValBound announced s)
    (reads : ∀ w, Agrees w s → eval w announced = eOfNat value) :
    HonestBuild s (announcedSize low high value announced) (fun o t => o.low = low ∧
      o.entries.length = high - low + 1 ∧ OneHotBound o t ∧ ∀ w, Agrees w t → OneHotReads w o value) := by
  unfold announcedSize
  obtain ⟨o, t, run, ht, wt, st, back, hl, hn, hb, hr⟩ := oneHot_new_replay hs h lowV valueHigh
  refine HonestBuild.bind (B := fun o t => o.low = low ∧ o.entries.length = high - low + 1 ∧ OneHotBound o t ∧
    ∀ w, Agrees w t → OneHotReads w o value) ⟨o, t, run, ht, wt, st, back, hl, hn, hb, hr⟩
    fun o t ht wt st back ⟨hl, hn, hb, hr⟩ => ?_
  let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
  have wordsBound : ListBound words t := fun x hx => by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ _
  refine ((HonestBuild.ofReplay wt (oneHot_select_replay ht o words hb wordsBound (by simp [words, hn]; omega)
    (by simp [words]; omega))).reads (oneHot_select_reads ht hb wordsBound)).bind
    fun x u hu wu tu bu ⟨hx, xr⟩ => ?_
  refine (HonestBuild.assertEq hu wu (valBound_grow ha (st.trans tu)) hx fun w aw => ?_).bind
    fun _ q hq wq uq bq _ => HonestBuild.pure hq wq ⟨hl, hn, hb.grow (tu.trans uq), fun w aw => hr w (bu w (bq w aw))⟩
  have readsO := hr w (bu w aw)
  have inside : value - low < high + 1 - low := by omega
  rw [reads w (back w (bu w aw)), xr w aw value readsO, hl, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range' inside]
  simp only [Option.map_some, Option.getD_some, eval_constant, eOfNat]
  congr 2
  omega

end VerifierCircuit.Proof
