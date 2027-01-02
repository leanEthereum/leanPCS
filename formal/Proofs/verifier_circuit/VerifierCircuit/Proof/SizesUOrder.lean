module

public import VerifierCircuit.Proof.SizesUOrderStep
public import VerifierCircuit.Proof.BusOffsets
import LeanPcs.Field
import Mathlib.Data.List.SplitBy

/-! # The layout of blocks by their kappas

`Order.layOut` lays blocks of `2^kappa` words end to end, largest first. It keeps the order. Its total power reads as
`x` to the sum of `2^kappa` over the blocks, and each block power as `x` to the offset of the block in the stock layout
of the values (`layOut_offsets`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

attribute [local instance] lexOrd

private theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, h => by
    cases h
    exact .nil
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨zs, hz, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    exact .cons hy (mapM_some hz)

/-- `product` reads as the product of its factors. -/
theorem product_checked {s : Builder} (hs : Allocated s) {xs : List Val} (hx : ListBound xs s) :
    Checked s (product xs) ValBound (fun w p => eval w p = (xs.map (eval w)).prod) := by
  suffices h : ∀ (xs : List Val) (acc : Val) (s : Builder), Allocated s → ListBound xs s → ValBound acc s →
      Checked s (xs.foldlM Val.mul acc) ValBound (fun w p => eval w p = eval w acc * (xs.map (eval w)).prod) from
    (h xs _ s hs hx (constant_bound 1 s)).imp (fun _ _ _ _ h => h) fun w p _ e => by rw [e, eval_constant, one_mul]
  intro xs
  induction xs with
  | nil => exact fun acc s hs _ ha => Checked.pure hs ha fun w _ => by simp
  | cons x xs ih =>
    intro acc s hs hx ha
    rw [List.foldlM_cons]
    refine Checked.seq (mul_checked hs ha (hx x List.mem_cons_self)) fun m t ht st hm => ?_
    exact (ih m t ht (listBound_grow (fun y hy => hx y (List.mem_cons_of_mem _ hy)) st) hm).imp
      (fun _ _ _ _ h => h) fun w p _ e e' => by rw [e, e', List.map_cons, List.prod_cons, mul_assoc]

private theorem map_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ (fun x y => g y = f x) xs ys → ys.map g = xs.map f
  | _, _, .nil => rfl
  | _, _, .cons h rest => by rw [List.map_cons, List.map_cons, h, map_of_forall₂ rest]

private theorem prod_gpow (es : List Nat) : (es.map gpow).prod = gpow es.sum := by
  induction es with
  | nil => simp [gpow]
  | cons e es ih => rw [List.map_cons, List.prod_cons, ih, List.sum_cons, gpow, gpow, gpow, pow_add]

/-- The runs of equal sources, each as its source and its count, give back the sources. -/
private theorem runs_flatMap {kappas : List Source} {groups : List (Source × Nat)}
    (h : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x)
      (kappas.splitBy (· == ·)) groups) :
    groups.flatMap (fun x => List.replicate x.2 x.1) = kappas := by
  have run : ∀ group ∈ kappas.splitBy (· == ·), ∀ k, group.head? = some k →
      group = List.replicate group.length k := by
    intro group hg k hk
    obtain ⟨rest, rfl⟩ : ∃ rest, group = k :: rest := by
      cases group with
      | nil => cases hk
      | cons k' rest => cases hk; exact ⟨rest, rfl⟩
    have chain := List.isChain_of_mem_splitBy hg
    refine List.eq_replicate_iff.mpr ⟨rfl, ?_⟩
    clear hg hk
    induction rest generalizing k with
    | nil => simp
    | cons z rest ih =>
      obtain ⟨e, tail⟩ := List.isChain_cons_cons.mp chain
      have e : k = z := by simpa using e
      subst e
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · rfl
      · exact ih k tail y hy
  conv_rhs => rw [← List.flatten_splitBy (· == ·) kappas]
  generalize kappas.splitBy (· == ·) = runs at h run ⊢
  induction h with
  | nil => rfl
  | @cons group x _ _ hx _ ih =>
    obtain ⟨k, hk, e⟩ := Option.bind_eq_some_iff.mp hx
    cases e
    rw [List.flatMap_cons, ih fun g hg => run g (List.mem_cons_of_mem _ hg), List.flatten_cons,
      ← run group List.mem_cons_self k hk]

private theorem sum_replicate (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

/-- The sum over the runs of equal sources, each as its count times the value of its source, is the sum over the
sources. -/
private theorem sum_groups (f : Source → Nat) {kappas : List Source} {groups : List (Source × Nat)}
    (h : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x)
      (kappas.splitBy (· == ·)) groups) :
    (groups.map fun x => x.2 * f x.1).sum = (kappas.map f).sum := by
  conv_rhs => rw [← runs_flatMap h]
  rw [List.flatMap, List.map_flatten, List.sum_flatten, List.map_map, List.map_map]
  congr 1
  exact List.map_congr_left fun x _ => by
    simp only [Function.comp_apply, List.map_replicate, sum_replicate]

private theorem stackOffsets_length (sizes : List Nat) :
    (LeanVM.Protocol.Verifier.stackOffsets sizes).1.length = sizes.length := by
  suffices h : ∀ (order : List Nat) (acc : List Nat × Nat), (order.foldl (fun (acc : List Nat × Nat) i =>
      (acc.1.set i acc.2, acc.2 + 2 ^ sizes.getD i 0)) acc).1.length = acc.1.length by
    unfold LeanVM.Protocol.Verifier.stackOffsets
    rw [h, List.length_replicate]
  intro order
  induction order with
  | nil => exact fun _ => rfl
  | cons i order ih => exact fun acc => by rw [List.foldl_cons, ih, List.length_set]

/-- The blocks of the groups of a layout are the values of its sources. -/
private theorem groupSizes_runs (value : Source → Nat) {kappas : List Source} {groups : List (Source × Nat)}
    (h : List.Forall₂ (fun group x => (do let k ← group.head?; pure (k, group.length)) = some x)
      (kappas.splitBy (· == ·)) groups) :
    groupSizes (groups.map fun x => (x.2, value x.1)) = kappas.map value := by
  conv_rhs => rw [← runs_flatMap h]
  rw [groupSizes, List.flatMap_map, List.map_flatMap]
  simp only [List.map_replicate]

private theorem sum_filter {α : Type} (l : List α) (p : α → Bool) (f : α → Nat) :
    ((l.filter p).map f).sum = (l.map fun y => if p y then f y else 0).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => by_cases h : p y <;> simp [h, ih]

/-- The exponent that the fold of the start of group `g` collects is the offset of group `g`. -/
private theorem start_offset (value : Source → Nat) {groups : List (Source × Nat)} {spans : List Val}
    (lengths : groups.length = spans.length) {g : Nat} (hg : g < groups.length) :
    (((groups.zip spans).zipIdx.filter fun y => decide (y.2 ≠ g)).map fun y =>
      if decide (value groups[g].1 < value y.1.1.1) ||
          (decide (value y.1.1.1 = value groups[g].1) && decide (y.2 < g))
        then y.1.1.2 * 2 ^ value y.1.1.1 else 0).sum =
      groupOffset (groups.map fun x => (x.2, value x.1)) g := by
  rw [groupOffset, sum_filter, sum_filter]
  congr 1
  apply List.ext_getElem (by simp [lengths])
  intro i h1 h2
  simp only [List.length_map, List.length_zipIdx, List.length_zip, lengths, Nat.min_self] at h1
  simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_range, Nat.zero_add,
    List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (lengths ▸ h1 : i < groups.length),
    List.getElem?_eq_getElem hg, Option.map_some, Option.getD_some, List.length_map]
  by_cases same : i = g
  · subst same
    simp
  · simp [same]

/-- Where each kappa reads by `value`, the sum of `2^value` over the sources lies between the sums of `2^low` and of
`2^high` of their one-hots. -/
theorem sum_between {w : Word → UInt64} {value : Source → Nat} {table : Std.TreeMap Source Kappa compare}
    (reads : ∀ (k : Source) kappa, table[k]? = some kappa → KappaReads w kappa (value k)) :
    ∀ {kappas : List Source} {sizes : List OneHot},
      List.Forall₂ (fun k o => (·.oneHot) <$> table[k]? = some o) kappas sizes →
      (sizes.map fun o => 2 ^ o.low).sum ≤ (kappas.map fun k => 2 ^ value k).sum ∧
        (kappas.map fun k => 2 ^ value k).sum ≤ (sizes.map fun o => 2 ^ o.high).sum
  | _, _, .nil => by simp
  | _, _, .cons e rest => by
    obtain ⟨kappa, found, rfl⟩ := Option.map_eq_some_iff.mp e
    have r := (reads _ _ found).1
    have ih := sum_between reads rest
    simp only [List.map_cons, List.sum_cons]
    exact ⟨Nat.add_le_add (Nat.pow_le_pow_right (by omega) r.1) ih.1,
      Nat.add_le_add (Nat.pow_le_pow_right (by omega) r.high) ih.2⟩

private theorem forall₂_zip {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ p ∈ xs.zip ys, R p.1 p.2
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact r
    · exact forall₂_zip rest _ h

private theorem groupStart_succ (groups : List (Nat × Nat)) {g : Nat} (hg : g < groups.length) :
    groupStart groups (g + 1) = groupStart groups g + (groups.getD g (0, 0)).1 := by
  rw [groupStart, groupStart, List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hg,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
  simp

/-- One factor of the start of a group. `mux before span 1` reads as `span` where `before` is one and as `1` where
it is zero. -/
private theorem start_factor {w : Word → UInt64} {start m before span a : Val} {e S : Nat} (cond : Bool)
    (ha : eval w a = eval w start * eval w m)
    (hm : eval w m = eval w before * (eval w span + eval w (.constant 1)) + eval w (.constant 1))
    (hb : eval w before = if cond then 1 else 0) (hspan : eval w span = gpow e) (hstart : eval w start = gpow S) :
    eval w a = gpow (S + if cond then e else 0) := by
  rw [ha, hm, hb, hspan, hstart, eval_constant]
  cases cond
  · simp [gpow]
  · simp only [ite_true, one_mul, add_assoc, LeanPcs.Field.add_self_E, add_zero, gpow, pow_add]

/-- `layOut kappas` keeps the order. Its blocks have the sources `kappas` in order and its total spans the sums of
`2^low` and `2^high` of their one-hots. Where the order reads by `value`, the total `T` of `2^value` lies between
`low` and `high`, the total power reads as `x^T` and each block power as `x` to the block's offset in the stock
layout of the values. -/
theorem layOut_offsets {s : Builder} (hs : Allocated s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) :
    Ordered s order (Order.layOut kappas)
      (fun r t => r.1.map (·.kappa) = kappas ∧ (∀ block ∈ r.1, ValBound block.power t) ∧ ValBound r.2.power t ∧
        ∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
          r.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧ r.2.high = (sizes.map fun o => 2 ^ o.high).sum)
      (fun w value r => r.2.low ≤ (kappas.map fun k => 2 ^ value k).sum ∧
        (kappas.map fun k => 2 ^ value k).sum ≤ r.2.high ∧
        eval w r.2.power = gpow ((kappas.map fun k => 2 ^ value k).sum) ∧
        r.1.map (fun block => eval w block.power) =
          (LeanVM.Protocol.Verifier.stackOffsets (kappas.map value)).1.map gpow) := by
  unfold Order.layOut
  refine Ordered.get ?_
  refine Ordered.seq (Ordered.option hs ho _) fun sizes t o ht st hk hob hsizes => ?_
  split
  rename_i indices _ offsets
  dsimp only
  refine Ordered.seq (Ordered.option ht hob _) fun groups u o' hu tu hk' hob' hgroups => ?_
  replace hsizes := mapM_some hsizes
  replace hgroups := mapM_some hgroups
  refine Ordered.seq (Ordered.mapM _ (fun _ span t => ValBound span t)
      (fun w value x span => eval w span = gpow (x.2 * 2 ^ value x.1))
      (fun _ _ _ _ h g => valBound_grow h g) groups hu hob' fun x _ q o2 hq uq hk2 hob2 => ?_)
    fun spans v o3 hv uv hk3 hob3 hspans => ?_
  · refine Ordered.seq (Ordered.option hq hob2 _) fun kappa r o4 hr qr hk4 hob4 found => ?_
    have kappas4 : o4.kappas[x.1]? = some kappa := by rw [hk4, hk2, hk', hk]; exact found
    exact (Ordered.lift hob4 (power_reads hr (hob4.1 _ _ kappas4).1 x.2)).imp (fun _ _ _ _ h => h)
      fun w value span _ reads p _ => p _ (reads.1 _ _ kappas4).1
  have spanBound : ∀ span ∈ spans, ValBound span v := fun span h => by
    obtain ⟨_, _, b⟩ := forall₂_mem hspans h
    exact b
  have lengths : groups.length = spans.length := hspans.length_eq
  refine Ordered.seq (Ordered.loop groups.zipIdx #[] _
      (fun pre powers t => powers.size = (pre.map fun x => x.1.2).sum ∧ (∀ y ∈ powers.toList, ValBound y t) ∧
        v.values.size ≤ t.values.size)
      (fun w value pre powers => List.Forall₂ (fun x span => eval w span = gpow (x.2 * 2 ^ value x.1)) groups spans →
        powers.toList.map (eval w) = (List.range (groupStart (groups.map fun x => (x.2, value x.1)) pre.length)).map
          fun i => gpow ((LeanVM.Protocol.Verifier.stackOffsets (groupSizes (groups.map fun x => (x.2, value
                                                                                                   x.1)))).1.getD i 0))
      hv hob3 ⟨rfl, by simp, Nat.le_refl _⟩ (fun _ _ _ _ => by simp [groupStart])
      fun pre x rest powers q o4 hxs hq hk4 hob4 ⟨hsize, hpb, vq⟩ => ?_)
    fun powers r o5 hr vr hk5 hob5 ⟨hsize, hpb, _⟩ => ?_
  · have position : groups.zipIdx[pre.length]? = some x := by rw [hxs]; simp
    have hg : pre.length < groups.length := by
      have := (List.getElem?_eq_some_iff.mp position).1
      simpa using this
    rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hg] at position
    obtain rfl : x = (groups[pre.length], pre.length) := by simpa using position.symm
    dsimp only
    refine Ordered.seq (Ordered.foldlM _ _ _ (fun _ start t => ValBound start t ∧ q.values.size ≤ t.values.size)
        (fun w value pre' start => List.Forall₂ (fun x span => eval w span = gpow (x.2 * 2 ^ value x.1)) groups spans →
          eval w start = gpow ((pre'.map fun y =>
            if decide (value groups[pre.length].1 < value y.1.1.1) ||
                (decide (value y.1.1.1 = value groups[pre.length].1) && decide (y.2 < pre.length))
              then y.1.1.2 * 2 ^ value y.1.1.1 else 0).sum))
        hq hob4 ⟨constant_bound 1 q, Nat.le_refl _⟩ (fun _ _ _ _ => by simp [gpow])
        fun pre' y rest' start q' o6 hys hq' _ hob6 ⟨hstart, qq'⟩ => ?_)
      fun start r o6 hr qr hk6 hob6 ⟨hstart, _⟩ => ?_
    · have hy : y ∈ (groups.zip spans).zipIdx := List.mem_of_mem_filter (hys ▸ List.mem_append_right _
        List.mem_cons_self)
      have hy1 : y.1 ∈ groups.zip spans := List.zipIdx_map_fst 0 (groups.zip spans) ▸ List.mem_map_of_mem hy
      have span : ValBound y.1.2 q' := valBound_grow (spanBound _ (List.of_mem_zip hy1).2) (vq.trans qq')
      split
      · rename_i earlier
        refine Ordered.seq (greater_ordered hq' _ _ hob6) fun d q1 o7 hq1 s1 _ hob7 hd => ?_
        refine Ordered.seq (Ordered.lift hob7 (add_checked hq1 (constant_bound 1 q1) hd))
          fun before q2 o8 hq2 s2 _ hob8 hb => ?_
        refine Ordered.seq (Ordered.lift hob8 (mux_checked hq2 hb (valBound_grow span (s1.trans s2))
          (constant_bound 1 q2))) fun m q3 o9 hq3 s3 _ hob9 hm => ?_
        refine (Ordered.lift hob9 (mul_checked hq3 (valBound_grow hstart (s1.trans (s2.trans s3))) hm)).imp
          (fun _ _ _ s4 h => ⟨h, qq'.trans (s1.trans (s2.trans (s3.trans s4)))⟩)
          fun w value a _ _ ha hm hb hd hprev spansRead => ?_
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        refine start_factor _ ha hm ?_ (forall₂_zip spansRead _ hy1) (hprev spansRead)
        rw [hb, hd, eval_constant]
        by_cases lt : value y.1.1.1 < value groups[pre.length].1
        · simp [lt, Nat.not_lt.mpr (Nat.le_of_lt lt), Nat.ne_of_lt lt, LeanPcs.Field.add_self_E]
        · simp [lt, earlier]
          omega
      · rename_i later
        refine Ordered.seq (greater_ordered hq' _ _ hob6) fun before q2 o8 hq2 s2 _ hob8 hb => ?_
        refine Ordered.seq (Ordered.lift hob8 (mux_checked hq2 hb (valBound_grow span s2)
          (constant_bound 1 q2))) fun m q3 o9 hq3 s3 _ hob9 hm => ?_
        refine (Ordered.lift hob9 (mul_checked hq3 (valBound_grow hstart (s2.trans s3)) hm)).imp
          (fun _ _ _ s4 h => ⟨h, qq'.trans (s2.trans (s3.trans s4))⟩)
          fun w value a _ _ ha hm hb hprev spansRead => ?_
        rw [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
        refine start_factor _ ha hm ?_ (forall₂_zip spansRead _ hy1) (hprev spansRead)
        rw [hb]
        simp [later]
    refine Ordered.seq (Ordered.option hr hob6 _) fun kA q5 o7 hq5 rq5 hk7 hob7 found => ?_
    have kappasA : ∀ o : Order, o.kappas = o7.kappas → o.kappas[groups[pre.length].1]? = some kA := fun o e => by
      rw [e, hk7, hk6, hk4, hk3, hk', hk]
      exact found
    have stepBound : ValBound kA.step q5 := (hob7.1 _ _ (kappasA o7 rfl)).2.2
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine Ordered.seq (Ordered.loop _ (powers, start) _
        (fun pre' state t => state.1.size = powers.size + pre'.length ∧ (∀ y ∈ state.1.toList, ValBound y t) ∧
          ValBound state.2 t ∧ q5.values.size ≤ t.values.size)
        (fun w value pre' state =>
          eval w start = gpow (groupOffset (groups.map fun x => (x.2, value x.1)) pre.length) →
          state.1.toList.map (eval w) = powers.toList.map (eval w) ++ (List.range pre'.length).map (fun j =>
            gpow (groupOffset (groups.map fun x => (x.2, value x.1)) pre.length + j * 2 ^ value groups[pre.length].1)) ∧
          eval w state.2 = gpow (groupOffset (groups.map fun x => (x.2, value x.1)) pre.length +
            pre'.length * 2 ^ value groups[pre.length].1))
        hq5 hob7
        ⟨rfl, fun y hy => valBound_grow (hpb y hy) (qr.trans rq5), valBound_grow hstart rq5, Nat.le_refl _⟩
        (fun _ _ _ h => ⟨by simp, by simpa using h⟩)
        fun pre' j rest' state q6 o8 _ hq6 hk8 hob8 ⟨hps, hpsb, hpw, s6⟩ => ?_)
      fun inner q7 o9 hq7 s7 _ hob9 ⟨hsize', hpb', _, _⟩ => ?_
    · refine Ordered.seq (Ordered.lift hob8 (mul_checked hq6 hpw (valBound_grow stepBound s6)))
        fun p q8 o10 hq8 s8 hk10 hob10 hp => ?_
      refine Ordered.pure hq8 hob10 ⟨_, rfl, by simp [hps, Nat.add_assoc], fun y hy => ?_, hp, s6.trans s8⟩
        fun w value _ reads hmul hprev => ⟨_, rfl, fun hstartRead => ?_⟩
      · simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hy
        rcases hy with hy | rfl
        · exact valBound_grow (hpsb y hy) s8
        · exact valBound_grow hpw s8
      obtain ⟨old, current⟩ := hprev hstartRead
      have stepRead := ((reads.1 _ _ (kappasA o10 (hk10.trans hk8))).2.2)
      refine ⟨?_, ?_⟩
      · rw [Array.toList_push, List.map_append, old, List.length_append, List.length_singleton, List.range_succ,
          List.map_append, List.append_assoc, List.map_singleton, List.map_singleton, current]
      · rw [hmul, current, stepRead, List.length_append, List.length_singleton, gpow, gpow, gpow, ← pow_add]
        congr 1
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    refine Ordered.pure hq7 hob9 ⟨inner.1, rfl, ?_, hpb', vq.trans (qr.trans (rq5.trans s7))⟩
      fun w value _ _ hinner _ hfold hprev => ⟨_, rfl, fun spansRead => ?_⟩
    · rw [hsize', hsize]
      simp [Std.Legacy.Range.size]
    have startRead := hfold spansRead
    rw [start_offset value lengths hg] at startRead
    have countRead : (List.range' 0 [:groups[pre.length].2].size 1).length = groups[pre.length].2 := by
      simp [Std.Legacy.Range.size]
    have hgG : pre.length < (groups.map fun x => (x.2, value x.1)).length := by simpa using hg
    have getG : (groups.map fun x => (x.2, value x.1)).getD pre.length (0, 0) =
        (groups[pre.length].2, value groups[pre.length].1) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hg]
      rfl
    rw [(hinner startRead).1, countRead, hprev spansRead, List.length_append, List.length_singleton,
      groupStart_succ _ hgG, getG, List.range_add, List.map_append, List.map_map]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have := stackOffsets_group (groups.map fun x => (x.2, value x.1)) pre.length j hgG
      (by rw [getG]; exact List.mem_range.mp hj)
    rw [getG] at this
    simp only [Function.comp_apply, this]
  refine Ordered.seq (Ordered.lift hob5 (product_checked hr fun y hy => valBound_grow (spanBound y hy) vr))
    fun p q o6 hq rq hk6 hob6 hp => ?_
  have count : (groups.map fun x => x.2).sum = kappas.length := by
    simpa using sum_groups (fun _ => 1) hgroups
  have lengthPowers : powers.toList.length = kappas.length := by
    rw [Array.length_toList, hsize, ← count,
      show (fun x : (Source × Nat) × Nat => x.1.2) = (·.2) ∘ Prod.fst from rfl, ← List.map_map, List.zipIdx_map_fst]
  have lengthIndices : kappas.length ≤ indices.length := by
    have := congrArg (·.1.length) offsets
    simp only [stackOffsets_length, List.length_map] at this
    rw [hsizes.length_eq, this]
  refine Ordered.pure hq hob6 ⟨?_, fun block hb => ?_, hp, sizes, hsizes, rfl, rfl⟩
    fun w value _ reads hprod hloop hspansReads _ _ => ?_
  · rw [List.map_map, show ((fun x : Block => x.kappa) ∘ fun x : (Source × Val) × Nat =>
      ({ kappa := x.1.1, power := x.1.2, index := x.2 } : Block)) = Prod.fst ∘ Prod.fst from rfl, ← List.map_map,
      List.map_fst_zip (by simp; omega), List.map_fst_zip (by omega)]
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact valBound_grow (hpb _ (List.of_mem_zip (List.of_mem_zip hx).1).2) rq
  have kappasRead : ∀ (k : Source) kappa, order.kappas[k]? = some kappa → KappaReads w kappa (value k) :=
    fun k kappa e => reads.1 k kappa (by rw [hk6, hk5, hk3, hk', hk]; exact e)
  refine ⟨(sum_between kappasRead hsizes).1, (sum_between kappasRead hsizes).2, ?_, ?_⟩
  · change eval w p = _
    rw [hprod, map_of_forall₂ hspansReads, ← sum_groups (fun k => 2 ^ value k) hgroups, ← prod_gpow, List.map_map]
    rfl
  · rw [List.map_map, show ((fun block : Block => eval w block.power) ∘ fun x : (Source × Val) × Nat =>
      ({ kappa := x.1.1, power := x.1.2, index := x.2 } : Block)) = eval w ∘ Prod.snd ∘ Prod.fst from rfl,
      ← List.map_map, ← List.map_map, List.map_fst_zip (by simp; omega), List.map_snd_zip (by omega),
      hloop hspansReads, List.length_zipIdx, groupSizes_runs value hgroups]
    have full : groupStart (groups.map fun x => (x.2, value x.1)) groups.length = kappas.length := by
      rw [groupStart, List.take_of_length_le (by simp), List.map_map, ← count]
      rfl
    rw [full]
    apply List.ext_getElem (by simp [stackOffsets_length])
    intro i h1 h2
    have inside : i < (LeanVM.Protocol.Verifier.stackOffsets (kappas.map value)).1.length := by
      simpa [stackOffsets_length] using h1
    simp only [List.getElem_map, List.getElem_range]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

/-- `layOut kappas` keeps the order, with the structure and the reading of its total (`layOut_offsets`). -/
theorem layOut_ordered {s : Builder} (hs : Allocated s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) :
    Ordered s order (Order.layOut kappas)
      (fun r t => r.1.map (·.kappa) = kappas ∧ (∀ block ∈ r.1, ValBound block.power t) ∧ ValBound r.2.power t ∧
        ∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
          r.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧ r.2.high = (sizes.map fun o => 2 ^ o.high).sum)
      (fun w value r => r.2.low ≤ (kappas.map fun k => 2 ^ value k).sum ∧
        (kappas.map fun k => 2 ^ value k).sum ≤ r.2.high ∧
        eval w r.2.power = gpow ((kappas.map fun k => 2 ^ value k).sum)) :=
  (layOut_offsets hs kappas ho).imp (fun _ _ _ _ h => h) fun _ _ _ _ _ ⟨low, high, power, _⟩ => ⟨low, high, power⟩

end VerifierCircuit.Proof
