module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.SwitchChecked

/-! # The kappas of the sources and their comparisons

`Order.new` gives each source a kappa that reads as the value of the source (`order_new_checked`). `Order.greater`
reads as `[kappa_a > kappa_b]` (`greater_ordered`). A step of the order keeps the kappas, the bounds and the reading of
the order (`Ordered`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

attribute [local instance] lexOrd

/-- Under `w`, the one-hot of the kappa reads as `v`, its mask as `[k < v]` and its step as `x^(2^v)`. -/
def KappaReads (w : Word → UInt64) (kappa : Kappa) (v : Nat) : Prop :=
  OneHotReads w kappa.oneHot v ∧
    kappa.mask.map (eval w) = (List.range kappa.oneHot.high).map (fun k => if k < v then 1 else 0) ∧
    eval w kappa.step = gpow (2 ^ v)

/-- The one-hot, the mask and the step of the kappa are bounded by `s`. -/
def KappaBound (kappa : Kappa) (s : Builder) : Prop :=
  OneHotBound kappa.oneHot s ∧ ListBound kappa.mask s ∧ ValBound kappa.step s

/-- Under `w`, the kappa of each source reads as `value source` and the comparison of `a` with `b` as
`[value a > value b]`. -/
def OrderReads (w : Word → UInt64) (value : Source → Nat) (order : Order) : Prop :=
  (∀ (source : Source) kappa, order.kappas[source]? = some kappa → KappaReads w kappa (value source)) ∧
    ∀ (a b : Source) x, order.compared[(a, b)]? = some x → eval w x = if value b < value a then 1 else 0

/-- Each kappa and each comparison of the order is bounded by `s`. -/
def OrderBound (order : Order) (s : Builder) : Prop :=
  (∀ (source : Source) kappa, order.kappas[source]? = some kappa → KappaBound kappa s) ∧
    ∀ (pair : Source × Source) x, order.compared[pair]? = some x → ValBound x s

/-- The one-hot of the kappa of `source`. Source 0 has a one-hot of one entry at its offset. Another source has the
one-hot of the memory log or of a table height, shifted by its offset. -/
def KappaShape (memory : OneHot) (heights : List OneHot) (source : Source) (o : OneHot) : Prop :=
  if source.1 = 0 then o.low = source.2 ∧ o.entries.length = 1
  else ∃ size, (if source.1 = 1 then some memory else heights[source.1 - 2]?) = some size ∧
    o = { size with low := size.low + source.2, value := size.value + source.2 }

/-- Each source of `sources` has a kappa, and each kappa has the one-hot of its source. -/
def OrderShape (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) (order : Order) : Prop :=
  (∀ source ∈ sources, source ∈ order.kappas) ∧
    ∀ (source : Source) kappa, order.kappas[source]? = some kappa → KappaShape memory heights source kappa.oneHot

theorem OrderBound.grow {order : Order} {s t : Builder} (h : OrderBound order s)
    (g : s.values.size ≤ t.values.size) : OrderBound order t :=
  ⟨fun k x e => let ⟨a, b, c⟩ := h.1 k x e; ⟨a.grow g, listBound_grow b g, valBound_grow c g⟩,
    fun p x e => valBound_grow (h.2 p x e) g⟩

/-- A step of the order from `order` at `s`. Each successful run keeps the kappas and bounds the order and the result.
Each satisfying assignment that reads `order` by `value` reads the new order by `value` and the result by `P`. -/
def Ordered {α : Type} (s : Builder) (order : Order) (f : StateT Order Build α) (B : α → Builder → Prop)
    (P : (Word → UInt64) → (Source → Nat) → α → Prop) : Prop :=
  Checked s (f.run order) (fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧ B r.1 t)
    (fun w r => ∀ value, OrderReads w value order → OrderReads w value r.2 ∧ P w value r.1)

theorem Ordered.pure {α : Type} {s : Builder} {order : Order} (hs : Allocated s) (ho : OrderBound order s) {a : α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → (Source → Nat) → α → Prop} (hb : B a s)
    (hp : ∀ w value, BaseWords w → OrderReads w value order → P w value a) : Ordered s order (Pure.pure a) B P :=
  Checked.pure hs ⟨rfl, ho, hb⟩ fun w base value h => ⟨h, hp w value base h⟩

theorem Ordered.lift {α : Type} {s : Builder} {order : Order} (ho : OrderBound order s) {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : Checked s f B P) :
    Ordered s order (liftM f) B (fun w _ a => P w a) := by
  unfold Ordered
  change Checked s (f >>= fun a => Pure.pure (a, order)) _ _
  exact h.bind (fun a t ht st hb => Checked.pure ht (P := fun _ r => r = (a, order)) ⟨rfl, ho.grow st, hb⟩
    fun _ _ => rfl) fun w a r _ p e value h => e ▸ ⟨h, p⟩

theorem Ordered.option {α : Type} {s : Builder} {order : Order} (hs : Allocated s) (ho : OrderBound order s)
    (x : Option α) : Ordered s order (liftM x) (fun a _ => x = some a) (fun _ _ _ => True) := by
  cases x with
  | none => exact ⟨fun he => nomatch he⟩
  | some a => exact Ordered.pure hs ho rfl fun _ _ _ _ => trivial

theorem Ordered.get {β : Type} {s : Builder} {order : Order} {g : Order → StateT Order Build β}
    {C : β → Builder → Prop} {R : (Word → UInt64) → (Source → Nat) → β → Prop} (h : Ordered s order (g order) C R) :
    Ordered s order (MonadState.get >>= g) C R := by
  unfold Ordered at *
  rwa [StateT.run_bind, StateT.run_get, pure_bind]

theorem Ordered.bind {α β : Type} {s : Builder} {order : Order} {f : StateT Order Build α}
    {g : α → StateT Order Build β} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {P : (Word → UInt64) → (Source → Nat) → α → Prop} {Q : α → (Word → UInt64) → (Source → Nat) → β → Prop}
    {R : (Word → UInt64) → (Source → Nat) → β → Prop} (hf : Ordered s order f B P)
    (hg : ∀ a t o, Allocated t → s.values.size ≤ t.values.size → o.kappas = order.kappas → OrderBound o t → B a t →
      Ordered t o (g a) C (Q a))
    (post : ∀ w value a c, BaseWords w → P w value a → Q a w value c → R w value c) :
    Ordered s order (f >>= g) C R := by
  unfold Ordered at *
  rw [StateT.run_bind]
  exact hf.bind (fun r t ht st ⟨hk, hb, ha⟩ => (hg r.1 t r.2 ht st hk hb ha).imp
      (fun _ _ _ _ ⟨hk', hb', hc⟩ => ⟨hk'.trans hk, hb', hc⟩) fun _ _ _ h => h)
    fun w r c base p q value h =>
      let ⟨h', pa⟩ := p value h
      let ⟨h'', qc⟩ := q value h'
      ⟨h'', post w value r.1 c.1 base pa qc⟩

theorem Ordered.seq {α β : Type} {s : Builder} {order : Order} {f : StateT Order Build α}
    {g : α → StateT Order Build β} {B : α → Builder → Prop} {C : β → Builder → Prop}
    {P : (Word → UInt64) → (Source → Nat) → α → Prop} {R : (Word → UInt64) → (Source → Nat) → β → Prop}
    (hf : Ordered s order f B P)
    (hg : ∀ a t o, Allocated t → s.values.size ≤ t.values.size → o.kappas = order.kappas → OrderBound o t → B a t →
      Ordered t o (g a) C (fun w value c => P w value a → R w value c)) :
    Ordered s order (f >>= g) C R :=
  hf.bind hg fun _ _ _ _ _ p q => q p

theorem Ordered.imp {α : Type} {s : Builder} {order : Order} {f : StateT Order Build α} {B B' : α → Builder → Prop}
    {P P' : (Word → UInt64) → (Source → Nat) → α → Prop} (h : Ordered s order f B P)
    (hb : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t → B' a t)
    (hp : ∀ w value a, BaseWords w → OrderReads w value order → P w value a → P' w value a) :
    Ordered s order f B' P' :=
  Checked.imp h (fun _ _ ht st ⟨hk, ho, hb'⟩ => ⟨hk, ho, hb _ _ ht st hb'⟩)
    fun w _ base h value hr => (h value hr).imp_right (hp w value _ base hr)

/-- A loop whose body keeps an invariant of the processed prefix, the result and the state. -/
theorem Ordered.loop {α β : Type} (xs : List α) {s : Builder} {order : Order} (init : β)
    (body : α → β → StateT Order Build (ForInStep β)) (B : List α → β → Builder → Prop)
    (P : (Word → UInt64) → (Source → Nat) → List α → β → Prop) (hs : Allocated s) (ho : OrderBound order s)
    (h0 : B [] init s) (p0 : ∀ w value, BaseWords w → P w value [] init)
    (step : ∀ pre x rest b q o, xs = pre ++ x :: rest → Allocated q → o.kappas = order.kappas → OrderBound o q →
      B pre b q → Ordered q o (body x b) (fun r q' => ∃ b', r = .yield b' ∧ B (pre ++ [x]) b' q')
        (fun w value r => P w value pre b → ∃ b', r = .yield b' ∧ P w value (pre ++ [x]) b')) :
    Ordered s order (forIn xs init body) (B xs) (P · · xs) := by
  suffices h : ∀ (ys pre : List α) (b : β) (q : Builder) (o : Order), xs = pre ++ ys → Allocated q →
      o.kappas = order.kappas → OrderBound o q → B pre b q →
      Ordered q o (forIn ys b body) (B (pre ++ ys)) (fun w value c => P w value pre b → P w value (pre ++ ys) c) by
    exact (h xs [] init s order rfl hs rfl ho h0).imp (fun _ _ _ _ h => h)
      fun w value _ base _ h => h (p0 w value base)
  intro ys
  induction ys with
  | nil =>
    intro pre b q o _ hq _ hob hb
    simpa using Ordered.pure hq hob (B := B pre) (P := fun w value c => P w value pre b → P w value pre c) hb
      fun _ _ _ _ h => h
  | cons x ys ih =>
    intro pre b q o hxs hq hk hob hb
    rw [List.forIn_cons]
    refine Ordered.bind (Q := fun r w value c => ∀ b', r = .yield b' → P w value (pre ++ [x]) b' →
        P w value (pre ++ x :: ys) c) (step pre x ys b q o hxs hq hk hob hb)
      (fun r c o' hc _ hk' hob' ⟨b', hr, hb'⟩ => ?_) fun w value r c _ p q h => ?_
    · subst hr
      have k := ih (pre ++ [x]) b' c o' (by simp [hxs]) hc (hk'.trans hk) hob' hb'
      simp only [List.append_assoc, List.cons_append, List.nil_append] at k
      exact k.imp (fun _ _ _ _ h => h) fun w value c _ _ h b'' e hp => by cases e; exact h hp
    · obtain ⟨b', hr, hp⟩ := p h
      exact q b' hr hp

/-- A fold whose step keeps an invariant of the processed prefix, the accumulator and the state. -/
theorem Ordered.foldlM {α β : Type} (f : β → α → StateT Order Build β) (xs : List α) {s : Builder} {order : Order}
    (init : β) (B : List α → β → Builder → Prop) (P : (Word → UInt64) → (Source → Nat) → List α → β → Prop)
    (hs : Allocated s) (ho : OrderBound order s) (h0 : B [] init s) (p0 : ∀ w value, BaseWords w → P w value [] init)
    (step : ∀ pre x rest b q o, xs = pre ++ x :: rest → Allocated q → o.kappas = order.kappas → OrderBound o q →
      B pre b q → Ordered q o (f b x) (B (pre ++ [x])) (fun w value b' => P w value pre b →
        P w value (pre ++ [x]) b')) :
    Ordered s order (xs.foldlM f init) (B xs) (P · · xs) := by
  have form : xs.foldlM f init = forIn xs init fun x b => (fun c => ForInStep.yield c) <$> f b x := by
    rw [List.forIn_yield_eq_foldlM]
    simp only [id_map']
  rw [form]
  refine Ordered.loop xs init _ B P hs ho h0 p0 fun pre x rest b q o hxs hq hk hob hb => ?_
  rw [map_eq_pure_bind]
  exact Ordered.bind (step pre x rest b q o hxs hq hk hob hb) (fun b' u o' hu _ _ hob' hb' =>
      Ordered.pure hu hob' (B := fun r q' => ∃ b'', r = ForInStep.yield b'' ∧ B (pre ++ [x]) b'' q') ⟨b', rfl, hb'⟩
        (P := fun _ _ r => r = ForInStep.yield b') fun _ _ _ _ => rfl)
    fun w value b' r _ p e h => ⟨b', e, p h⟩

theorem Ordered.mapM {α β : Type} (f : α → StateT Order Build β) (B : α → β → Builder → Prop)
    (P : (Word → UInt64) → (Source → Nat) → α → β → Prop)
    (mono : ∀ x b t u, B x b t → t.values.size ≤ u.values.size → B x b u) (xs : List α) {s : Builder}
    {order : Order} (hs : Allocated s) (ho : OrderBound order s)
    (step : ∀ x ∈ xs, ∀ t o, Allocated t → s.values.size ≤ t.values.size → o.kappas = order.kappas →
      OrderBound o t → Ordered t o (f x) (B x) (P · · x)) :
    Ordered s order (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys)
      (fun w value ys => List.Forall₂ (P w value) xs ys) := by
  induction xs generalizing s order with
  | nil => exact Ordered.pure hs ho .nil fun _ _ _ _ => .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s order hs (Nat.le_refl _) rfl ho).bind (fun y t o ht st hk hob hy => ?_)
      (Q := fun y w value ys => P w value x y → List.Forall₂ (P w value) (x :: xs) ys) fun _ _ _ _ _ p q => q p
    exact (ih ht hob fun x' hx' u o' hu tu hk' hob' =>
      step x' (by simp [hx']) u o' hu (st.trans tu) (hk'.trans hk) hob').bind
      (fun ys u o' hu tu _ hob' hl => Ordered.pure hu hob'
        (B := fun ys' t => List.Forall₂ (fun x y => B x y t) (x :: xs) ys') (.cons (mono _ _ _ _ hy tu) hl)
        (P := fun _ _ ys' => ys' = y :: ys) fun _ _ _ _ => rfl)
      fun w value ys zs _ p e q => e ▸ .cons q p

/-- `mapM` with a bound of each output that depends on its input. -/
theorem Checked.mapM₂ {α β : Type} (f : α → Build β) (B : α → β → Builder → Prop)
    (P : (Word → UInt64) → α → β → Prop) (mono : ∀ x b t u, B x b t → t.values.size ≤ u.values.size → B x b u)
    (xs : List α) {s : Builder} (hs : Allocated s)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Checked t (f x) (B x) (P · x)) :
    Checked s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys)
      (fun w ys => List.Forall₂ (P w) xs ys) := by
  induction xs generalizing s with
  | nil => exact Checked.pure hs .nil fun _ _ => .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s hs (Nat.le_refl _)).bind (fun y t ht st hy => ?_)
      (Q := fun y w ys => P w x y → List.Forall₂ (P w) (x :: xs) ys) fun _ _ _ _ p q => q p
    exact (ih ht fun x' hx' u hu tu => step x' (by simp [hx']) u hu (st.trans tu)).bind
      (fun ys u hu tu hl => Checked.pure hu (B := fun ys' t => List.Forall₂ (fun x y => B x y t) (x :: xs) ys')
        (.cons (mono _ _ _ _ hy tu) hl) (P := fun _ ys' => ys' = y :: ys) fun _ _ => rfl)
      fun w ys zs _ p e q => e ▸ .cons q p

theorem Checked.option {α : Type} {s : Builder} (hs : Allocated s) (x : Option α) :
    Checked s (liftM x) (fun a _ => x = some a) (fun _ _ => True) := by
  cases x with
  | none => exact ⟨fun he => nomatch he⟩
  | some a => exact Checked.pure hs rfl fun _ _ => trivial

theorem forall₂_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y}, y ∈ ys → ∃ x ∈ xs, R x y
  | _, _, .nil, _, h => by simp at h
  | _, _, .cons r rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, r⟩
    · obtain ⟨x, hx, rx⟩ := forall₂_mem rest h
      exact ⟨x, List.mem_cons_of_mem _ hx, rx⟩

private theorem forall₂_keys {α β : Type} {R : α → α × β → Prop} (key : ∀ x y, R x y → y.1 = x) :
    ∀ {xs : List α} {ys : List (α × β)}, List.Forall₂ R xs ys → ys.map Prod.fst = xs
  | _, _, .nil => rfl
  | _, _, .cons r rest => by rw [List.map_cons, key _ _ r, forall₂_keys key rest]

/-- The keys of `ofList` with distinct keys are looked up as in the list. -/
theorem treeMap_ofList_getElem? {β : Type} {ys : List (Source × β)} (distinct : ys.Pairwise fun a b => a.1 ≠ b.1)
    {k : Source} {v : β} : (Std.TreeMap.ofList ys compare)[k]? = some v ↔ (k, v) ∈ ys := by
  have pairwise : ys.Pairwise fun a b => ¬ compare a.1 b.1 = .eq :=
    distinct.imp fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
  refine ⟨fun h => ?_, Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise⟩
  by_cases mem : k ∈ ys.map Prod.fst
  · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp mem
    rw [Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise hm] at h
    cases h
    exact hm
  · rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at h
    cases h

/-- `power o count` reads as `x^(count 2^v)` where `o` reads as `v`. -/
theorem power_reads {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s) (count : Nat) :
    Checked s (power o count) ValBound
      (fun w x => ∀ v, OneHotReads w o v → eval w x = gpow (count * 2 ^ v)) := by
  unfold power
  refine (oneHot_select_reads hs ho fun x hx => ?_).imp (fun _ _ _ _ h => h) fun w x _ h v hr => ?_
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ s
  · have lo := hr.1
    have hi := hr.2.1
    have top : o.high + 1 - o.low = o.entries.length := by unfold OneHot.high; omega
    rw [h v hr, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp only [List.length_map, List.length_range']; omega), Option.getD_some,
      List.getElem_map, List.getElem_range', eval_constant, Nat.one_mul, Nat.add_sub_cancel' lo]

/-- A one-hot that reads as `v` shifted by `d` reads as `v + d`. -/
theorem OneHotReads.shift {w : Word → UInt64} {o : OneHot} {v : Nat} (h : OneHotReads w o v) (d : Nat) :
    OneHotReads w { o with low := o.low + d, value := o.value + d } (v + d) := by
  obtain ⟨lo, hi, he⟩ := h
  exact ⟨by simp only; omega, by simp only; omega, by simp only [he]; congr 1; omega⟩

/-- The one-hot of the kappa of a source reads as the value of the source. -/
private theorem kappa_checked {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (source offset : Nat) :
    Checked s (if source = 0 then OneHot.new offset offset offset else
        if source = 1 then pure ⟨memory.low + offset, memory.value + offset, memory.entries⟩ else
          liftM heights[source - 2]? >>= fun size => pure ⟨size.low + offset, size.value + offset, size.entries⟩)
      (fun o t => KappaShape memory heights (source, offset) o ∧ OneHotBound o t)
      (fun w o => ∀ m hs, OneHotReads w memory m → List.Forall₂ (OneHotReads w) heights hs →
        OneHotReads w o (kappaValue m hs (source, offset))) := by
  split
  · rename_i zero
    refine ((oneHot_new_reads hs offset offset offset).impBound fun w o t ⟨hl, _, _⟩ _ ⟨v, hv, hr⟩ m hs _ _ => ?_).imp
      (fun o t _ _ ⟨hl, hn, hb⟩ => ⟨by simp [KappaShape, zero, hl, hn], hb⟩) fun _ _ _ h => h
    have := hr.1
    simpa [kappaValue, zero, show v = offset by omega] using hr
  split
  · rename_i nonzero one
    exact Checked.pure hs ⟨by simp [KappaShape, one], fun x hx => hm x hx⟩
      fun w _ m hs hr _ => by simpa [kappaValue, nonzero, one] using hr.shift offset
  · rename_i nonzero other
    refine Checked.seq (Checked.option hs _) fun size t ht st found => ?_
    have mem : size ∈ heights := List.mem_of_getElem? found
    refine Checked.pure ht ⟨by simp [KappaShape, nonzero, other, found],
      fun x hx => valBound_grow (hh size mem x hx) st⟩
      fun w _ _ m hs _ heightsRead => ?_
    obtain ⟨v, hv, hr⟩ := forall₂_getElem? heightsRead found
    simpa [kappaValue, nonzero, other, List.getD_eq_getElem?_getD, hv] using hr.shift offset

/-- `Order.new` gives each source of `sources` a kappa with the one-hot of its source. Where the memory one-hot reads as
`m` and the height one-hots as `hs`, each kappa reads as the value of its source. -/
theorem order_new_checked {s : Builder} (alloc : Allocated s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (sources : Std.TreeSet Source) :
    Checked s (Order.new memory heights sources)
      (fun order t => OrderBound order t ∧ OrderShape memory heights sources order)
      (fun w order => ∀ m hs, OneHotReads w memory m → List.Forall₂ (OneHotReads w) heights hs →
        OrderReads w (kappaValue m hs) order) := by
  unfold Order.new
  refine Checked.seq (Checked.mapM₂ _
    (fun x y t => y.1 = x ∧ KappaShape memory heights x y.2.oneHot ∧ KappaBound y.2 t)
    (fun w _ y => ∀ m hs, OneHotReads w memory m → List.Forall₂ (OneHotReads w) heights hs →
      KappaReads w y.2 (kappaValue m hs y.1))
    (fun _ _ _ _ ⟨e, k, o, m, st⟩ g => ⟨e, k, o.grow g, listBound_grow m g, valBound_grow st g⟩) _ alloc
    fun ⟨source, offset⟩ _ t ht st => ?_) fun ys t ht _ hys => ?_
  · simp only [pure_bind]
    refine Checked.seq (kappa_checked ht (hm.grow st) (fun o h => (hh o h).grow st) source offset)
      fun o u hu tu ⟨shape, bo⟩ => ?_
    refine Checked.seq (oneHot_mask_reads hu bo) fun mask v hv uv bm => ?_
    refine Checked.seq (power_reads hv (bo.grow uv) 1) fun step q hq vq bs => ?_
    refine Checked.pure hq ⟨rfl, shape, bo.grow (uv.trans vq), listBound_grow bm vq, bs⟩
      fun w _ hstep hmask hkappa m hs hmr hhr => ?_
    have reads := hkappa m hs hmr hhr
    exact ⟨reads, hmask _ reads, by simpa using hstep _ reads⟩
  · have keys : ys.map Prod.fst = sources.toList := forall₂_keys (fun _ _ h => h.1) hys
    have distinct : ys.Pairwise fun a b => a.1 ≠ b.1 := by
      rw [← List.pairwise_map (R := (· ≠ ·)), keys]
      exact Std.TreeSet.distinct_toList.imp fun {a b} h e => h (by subst e; exact Std.ReflCmp.compare_self)
    have facts : ∀ {y}, y ∈ ys → KappaShape memory heights y.1 y.2.oneHot ∧ KappaBound y.2 t := fun h => by
      obtain ⟨x, _, e, shape, bound⟩ := forall₂_mem hys h
      exact ⟨e ▸ shape, bound⟩
    have found : ∀ {k v}, (Std.TreeMap.ofList ys compare)[k]? = some v → (k, v) ∈ ys :=
      (treeMap_ofList_getElem? distinct).mp
    refine Checked.pure ht ⟨⟨fun k v e => (facts (found e)).2, fun p x e => ?_⟩, fun k hk => ?_,
      fun k v e => (facts (found e)).1⟩ fun w _ reads m hs hmr hhr => ⟨fun k v e => ?_, fun a b x e => ?_⟩
    · rw [Std.TreeMap.getElem?_emptyc] at e
      cases e
    · obtain ⟨⟨k', v⟩, hm, rfl⟩ := List.mem_map.mp (keys ▸ Std.TreeSet.mem_toList.mpr hk)
      exact Std.TreeMap.mem_iff_isSome_getElem?.mpr (by rw [(treeMap_ofList_getElem? distinct).mpr hm]; rfl)
    · obtain ⟨_, _, r⟩ := forall₂_mem reads (found e)
      exact r m hs hmr hhr
    · rw [Std.TreeMap.getElem?_emptyc] at e
      cases e

/-- `greater a b` reads as `[value a > value b]` and records the comparison. -/
theorem greater_ordered {s : Builder} (hs : Allocated s) (a b : Source) {order : Order} (ho : OrderBound order s) :
    Ordered s order (Order.greater a b) ValBound
      (fun w value x => eval w x = if value b < value a then 1 else 0) := by
  unfold Order.greater
  split
  · rename_i same
    subst same
    exact Ordered.pure hs ho (constant_bound 0 s) fun w value _ _ => by simp
  refine Ordered.get ?_
  split
  · rename_i x found
    exact Ordered.pure hs ho (ho.2 _ x found) fun w value _ h => h.2 a b x found
  refine Ordered.get ?_
  refine Ordered.seq (Ordered.option hs ho _) fun kA t o ht st hk hob foundA => ?_
  obtain ⟨kappaA, maskA, stepA⟩ := kA
  refine Ordered.get ?_
  refine Ordered.seq (Ordered.option ht hob _) fun kB u o' hu tu hk' hob' foundB => ?_
  dsimp only
  have kappasA : o'.kappas[a]? = some ⟨kappaA, maskA, stepA⟩ := by rw [hk', hk]; exact foundA
  have kappasB : o'.kappas[b]? = some kB := by rw [hk']; exact foundB
  have boundA := hob'.1 a _ kappasA
  refine Ordered.seq (Ordered.mapM _ (fun k y t => ValBound y t ∧ (k < kappaA.high → maskA[k]? = some y) ∧
      (¬ k < kappaA.high → y = .constant 0)) (fun _ _ _ _ => True)
      (fun _ _ _ _ ⟨h, e⟩ g => ⟨valBound_grow h g, e⟩) _ hu hob' fun k _ q o'' hq uq _ hob'' => ?_)
    fun below q o'' hq uq hk'' hob'' hbelow => ?_
  · split
    · rename_i lt
      exact (Ordered.option hq hob'' _).imp (fun y r _ qr e =>
        ⟨valBound_grow (boundA.2.1 y (List.mem_of_getElem? e)) (uq.trans qr), fun _ => e, fun h => absurd lt h⟩)
        fun _ _ _ _ _ _ => trivial
    · rename_i ge
      exact Ordered.pure hq hob'' ⟨constant_bound 0 q, fun h => absurd h ge, fun _ => rfl⟩ fun _ _ _ _ => trivial
  have belowBound : ListBound below q := fun y hy => by
    obtain ⟨_, _, h, _⟩ := forall₂_mem hbelow hy
    exact h
  have boundB := hob''.1 b kB (by rw [hk'']; exact kappasB)
  unfold Ordered
  simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
  refine (oneHot_select_reads hq boundB.1 belowBound).bind (fun g r hr qr hg => Checked.pure hr
      (P := fun _ y => y = (g, ({ kappas := o''.kappas, compared := o''.compared.insert (a, b) g } : Order)))
      ⟨rfl, ⟨(hob''.grow qr).1, fun p x e => ?_⟩, hg⟩ fun _ _ => rfl) fun w g y _ hg e value reads => ?_
  · rw [Std.TreeMap.getElem?_insert] at e
    split at e
    · cases e
      exact hg
    · exact (hob''.grow qr).2 p x e
  subst e
  have readsA := reads.1 a _ (by rw [hk'', kappasA])
  have readsB := reads.1 b kB (by rw [hk'', kappasB])
  have lo := readsB.1.1
  have hi := readsB.1.high
  have main : eval w g = if value b < value a then 1 else 0 := by
    obtain ⟨y, hy, -, inMask, zero⟩ := forall₂_getElem? hbelow (i := value b - kB.oneHot.low)
      (by rw [List.getElem?_range' (by omega)])
    rw [hg _ readsB.1, List.getD_eq_getElem?_getD, hy, Option.getD_some]
    rw [Nat.one_mul, Nat.add_sub_cancel' lo] at inMask zero
    by_cases lt : value b < kappaA.high
    · have := congrArg (·[value b]?) readsA.2.1
      simp only [List.getElem?_map, inMask lt, List.getElem?_range lt, Option.map_some, Option.some.injEq] at this
      exact this
    · have : value a ≤ kappaA.high := readsA.1.high
      rw [zero lt, eval_constant]
      simp only [show ¬ value b < value a by omega, ↓reduceIte]
  refine ⟨⟨reads.1, fun a' b' x e => ?_⟩, fun _ _ _ => main⟩
  rw [Std.TreeMap.getElem?_insert] at e
  split at e
  · rename_i same
    cases Std.LawfulEqCmp.compare_eq_iff_eq.mp same
    cases e
    exact main
  · exact reads.2 a' b' x e

end VerifierCircuit.Proof
