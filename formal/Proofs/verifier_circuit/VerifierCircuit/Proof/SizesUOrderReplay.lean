module

public import VerifierCircuit.Proof.SizesUOrder
public import VerifierCircuit.Proof.SizesUBaseReplay
import Mathlib.Data.List.SplitBy

/-! # The honest recording of the order

At the hints of a class, `Order.new`, `Order.greater` and `Order.layOut` record runs that leave an honest builder
(`order_new_replay`, `greater_replay`, `layOut_replay`). They record gates only, so the runs exist where each lookup
finds its kappa. The bounds and the readings come from the extract lemmas of `SizesUOrderStep` and `SizesUOrder`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

attribute [local instance] lexOrd

/-- A step of the order from `order` at `s` with an honest run. It keeps the kappas and bounds the order. -/
def OrderRun {α : Type} (s : Builder) (order : Order) (f : StateT Order Build α)
    (B : α → Builder → Prop) : Prop :=
  HonestBuild s (f.run order) (fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧ B r.1 t)

/-- Each kappa of the order has a one-hot with entries and one mask entry for each value below its largest. -/
def Fits (order : Order) : Prop :=
  ∀ (source : Source) kappa, order.kappas[source]? = some kappa →
    kappa.oneHot.entries ≠ [] ∧ kappa.mask.length = kappa.oneHot.high

private theorem fits_of_reads {w : Word → UInt64} {value : Source → Nat} {order : Order}
    (reads : OrderReads w value order) : Fits order := fun source kappa found => by
  have r := reads.1 source kappa found
  refine ⟨fun e => ?_, by simpa using congrArg List.length r.2.1⟩
  have := r.1.2.1
  rw [e, List.length_nil] at this
  have := r.1.1
  omega

namespace OrderRun

variable {α β γ : Type} {s : Builder} {order : Order} {B : α → Builder → Prop}

theorem pure (hs : Allocated s) (h : Honest s) (ho : OrderBound order s) {a : α} (hb : B a s) :
    OrderRun s order (Pure.pure a) B :=
  HonestBuild.pure hs h ⟨rfl, ho, hb⟩

theorem bind {f : StateT Order Build α} {g : α → StateT Order Build β} {C : β → Builder → Prop}
    (hf : OrderRun s order f B)
    (hg : ∀ a t o, Allocated t → Honest t → s.values.size ≤ t.values.size → o.kappas = order.kappas →
      OrderBound o t → B a t → OrderRun t o (g a) C) : OrderRun s order (f >>= g) C := by
  unfold OrderRun at *
  rw [StateT.run_bind]
  exact hf.bind fun r t ht wt st _ ⟨hk, hob, hb⟩ =>
    (hg r.1 t r.2 ht wt st hk hob hb).imp fun _ _ ⟨hk', hob', hc⟩ => ⟨hk'.trans hk, hob', hc⟩

theorem get {g : Order → StateT Order Build β} {C : β → Builder → Prop} (h : OrderRun s order (g order) C) :
    OrderRun s order (MonadState.get >>= g) C := by
  unfold OrderRun at *
  rwa [StateT.run_bind, StateT.run_get, pure_bind]

theorem lift (ho : OrderBound order s) {f : Build α} (h : HonestBuild s f B) : OrderRun s order (liftM f) B := by
  unfold OrderRun
  change HonestBuild s (f >>= fun a => Pure.pure (a, order)) _
  exact h.bind fun a t ht wt st _ hb => HonestBuild.pure ht wt ⟨rfl, ho.grow st, hb⟩

theorem option (hs : Allocated s) (h : Honest s) (ho : OrderBound order s) {x : Option α} {a : α}
    (found : x = some a) : OrderRun s order (liftM x) (fun y _ => x = some y) := by
  subst found
  exact pure hs h ho rfl

theorem found (hs : Allocated s) (h : Honest s) (ho : OrderBound order s) {x : Option α} {a : α}
    (found : x = some a) (hb : B a s) : OrderRun s order (liftM x) B := by
  subst found
  exact pure hs h ho hb

theorem mapM (f : β → StateT Order Build α) (B : α → Builder → Prop)
    (grow : ∀ {y : α} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t) (xs : List β)
    (hs : Allocated s) (h : Honest s) (ho : OrderBound order s)
    (step : ∀ x ∈ xs, ∀ t o, Allocated t → Honest t → s.values.size ≤ t.values.size → o.kappas = order.kappas →
      OrderBound o t → OrderRun t o (f x) B) :
    OrderRun s order (xs.mapM f) (fun ys t => ys.length = xs.length ∧ ∀ y ∈ ys, B y t) := by
  induction xs generalizing s order with
  | nil => exact pure hs h ho ⟨rfl, by simp⟩
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s order hs h (Nat.le_refl _) rfl ho).bind fun y t o ht wt st hk hob hy => ?_
    refine (ih ht wt hob fun x' hx' u o' hu wu tu hk' hob' =>
      step x' (by simp [hx']) u o' hu wu (st.trans tu) (hk'.trans hk) hob').bind
      fun ys u o' hu wu tu _ hob' ⟨len, hys⟩ => pure hu wu hob' ⟨by simp [len], fun z hz => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz
    · exact grow hy tu
    · exact hys z hz

/-- A loop whose body yields and keeps an invariant of the state. -/
theorem loop (xs : List β) (init : γ) (body : β → γ → StateT Order Build (ForInStep γ)) {B : γ → Builder → Prop}
    (hs : Allocated s) (h : Honest s) (ho : OrderBound order s) (h0 : B init s)
    (step : ∀ x ∈ xs, ∀ b q o, Allocated q → Honest q → s.values.size ≤ q.values.size → o.kappas = order.kappas →
      OrderBound o q → B b q → OrderRun q o (body x b) (fun r u => ∃ b', r = .yield b' ∧ B b' u)) :
    OrderRun s order (forIn xs init body) B := by
  induction xs generalizing s order init with
  | nil => exact pure hs h ho h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (step x (by simp) init s order hs h (Nat.le_refl _) rfl ho h0).bind
      fun r t o ht wt st hk hob ⟨b', hr, hb'⟩ => ?_
    subst hr
    exact ih b' ht wt hob hb' fun y hy b u o' hu wu tu hk' hob' hb =>
      step y (by simp [hy]) b u o' hu wu (st.trans tu) (hk'.trans hk) hob' hb

theorem foldlM (f : γ → β → StateT Order Build γ) (xs : List β) (init : γ) {B : γ → Builder → Prop}
    (hs : Allocated s) (h : Honest s) (ho : OrderBound order s) (h0 : B init s)
    (step : ∀ x ∈ xs, ∀ b q o, Allocated q → Honest q → s.values.size ≤ q.values.size → o.kappas = order.kappas →
      OrderBound o q → B b q → OrderRun q o (f b x) B) :
    OrderRun s order (xs.foldlM f init) B := by
  have form : xs.foldlM f init = forIn xs init fun x b => (fun c => ForInStep.yield c) <$> f b x := by
    rw [List.forIn_yield_eq_foldlM]
    simp only [id_map']
  rw [form]
  refine loop xs init _ hs h ho h0 fun x hx b q o hq wq sq hk hob hb => ?_
  rw [map_eq_pure_bind]
  exact (step x hx b q o hq wq sq hk hob hb).bind fun b' u o' hu wu _ _ hob' hb' => pure hu wu hob' ⟨b', rfl, hb'⟩

end OrderRun

/-- `greater` records gates only where both kappas are in the order. -/
private theorem greater_run {s : Builder} (hs : Allocated s) (h : Honest s) (a b : Source) {order : Order}
    (ho : OrderBound order s) (fits : Fits order) (ha : a ∈ order.kappas) (hb : b ∈ order.kappas) :
    OrderRun s order (Order.greater a b) ValBound := by
  unfold Order.greater
  split
  · exact OrderRun.pure hs h ho (constant_bound 0 s)
  refine OrderRun.get ?_
  split
  · rename_i x found
    exact OrderRun.pure hs h ho (ho.2 _ x found)
  refine OrderRun.get ?_
  obtain ⟨kA, foundA⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp ha)
  obtain ⟨kB, foundB⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp hb)
  refine (OrderRun.option hs h ho foundA).bind fun kA' t o ht wt st hk hob e => ?_
  cases foundA.symm.trans e
  obtain ⟨kappaA, maskA, stepA⟩ := kA
  refine OrderRun.get ?_
  refine (OrderRun.option ht wt hob (x := o.kappas[b]?) (by rw [hk]; exact foundB)).bind
    fun kB' u o' hu wu tu hk' hob' e => ?_
  cases (show o.kappas[b]? = some kB by rw [hk]; exact foundB).symm.trans e
  dsimp only
  have fitsA := fits a _ foundA
  have fitsB := fits b _ foundB
  have boundA := hob'.1 a _ (by rw [hk', hk]; exact foundA)
  have boundB := hob'.1 b _ (by rw [hk', hk]; exact foundB)
  refine (OrderRun.mapM _ ValBound (fun h g => valBound_grow h g) _ hu wu hob'
    fun k _ q o'' hq wq uq _ hob'' => ?_).bind fun below q o'' hq wq uq hk'' hob'' ⟨len, hbelow⟩ => ?_
  · split
    · rename_i lt
      exact OrderRun.found hq wq hob'' (List.getElem?_eq_getElem (by simp only at fitsA; omega))
        (valBound_grow (boundA.2.1 _ (List.getElem_mem _)) uq)
    · exact OrderRun.pure hq wq hob'' (constant_bound 0 q)
  have selected := oneHot_select_replay hq kB.oneHot below (boundB.1.grow uq) hbelow ?_ ?_
  · unfold OrderRun
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    refine (HonestBuild.ofReplay wq selected).bind fun g r hr wr qr _ hg => HonestBuild.pure hr wr
      ⟨rfl, ⟨(hob''.grow qr).1, fun p x e => ?_⟩, hg⟩
    rw [Std.TreeMap.getElem?_insert] at e
    split at e
    · cases e
      exact hg
    · exact (hob''.grow qr).2 p x e
  · rw [len, List.length_range']
    unfold OneHot.high
    have := List.length_pos_of_ne_nil fitsB.1
    omega
  · intro e
    rw [e, List.length_nil, List.length_range'] at len
    unfold OneHot.high at len
    have := List.length_pos_of_ne_nil fitsB.1
    omega

theorem mapM_some {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → List.Forall₂ (fun x y => f x = some y) xs ys
  | [], ys, e => by
    cases e
    exact .nil
  | x :: xs, ys, e => by
    rw [List.mapM_cons] at e
    obtain ⟨y, hy, e⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨zs, hz, e⟩ := Option.bind_eq_some_iff.mp e
    cases e
    exact .cons hy (mapM_some hz)

theorem mapM_isSome {α β : Type} {f : α → Option β} :
    ∀ {xs : List α}, (∀ x ∈ xs, (f x).isSome) → (xs.mapM f).isSome
  | [], _ => rfl
  | x :: xs, h => by
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (h x List.mem_cons_self)
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp (mapM_isSome fun z hz => h z (List.mem_cons_of_mem _ hz))
    rw [List.mapM_cons, hy, hys]
    rfl

theorem product_gates {s : Builder} (hs : Allocated s) {xs : List Val} (hx : ListBound xs s) :
    Replay s (product xs) ValBound := by
  unfold product
  exact Replay.listFold _ _ hs (constant_bound 1 s) fun x hx' b hb sb acc hacc =>
    mul_replay hb acc x hacc (valBound_grow (hx x hx') sb)

theorem power_gates {s : Builder} (hs : Allocated s) {o : OneHot} (ho : OneHotBound o s)
    (nonempty : o.entries ≠ []) (count : Nat) : Replay s (power o count) ValBound := by
  have top : o.high + 1 = o.low + o.entries.length := by
    have := List.length_pos_of_ne_nil nonempty
    unfold OneHot.high
    omega
  have := List.length_pos_of_ne_nil nonempty
  unfold power
  refine oneHot_select_replay hs o _ ho (fun x hx => ?_) ?_ ?_
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx
    exact constant_bound _ s
  · rw [List.length_map, List.length_range']
    omega
  · rw [← List.length_pos_iff_ne_nil, List.length_map, List.length_range']
    omega

theorem Fits.keep {order o : Order} (fits : Fits order) (hk : o.kappas = order.kappas) : Fits o :=
  fun source kappa e => fits source kappa (hk ▸ e)

/-- `layOut` records gates only where each kappa is in the order. -/
private theorem layOut_run {s : Builder} (hs : Allocated s) (h : Honest s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) (fits : Fits order) (inside : ∀ k ∈ kappas, k ∈ order.kappas) :
    OrderRun s order (Order.layOut kappas) (fun r _ => ∃ sizes : List OneHot,
      List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
        r.2.value = (sizes.map fun o => 2 ^ o.value).sum) := by
  have lookup : ∀ k ∈ kappas, ∃ kappa, order.kappas[k]? = some kappa := fun k hk =>
    Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp (inside k hk))
  unfold Order.layOut
  refine OrderRun.get ?_
  obtain ⟨sizes, hsizes⟩ := Option.isSome_iff_exists.mp (mapM_isSome (f := fun kappa =>
    (·.oneHot) <$> order.kappas[kappa]?) (xs := kappas) fun k hk => by
      obtain ⟨kappa, e⟩ := lookup k hk
      simp [e])
  refine (OrderRun.option hs h ho hsizes).bind fun sizes' t o ht wt st hk hob e => ?_
  cases hsizes.symm.trans e
  split
  rename_i indices _ offsets
  dsimp only
  obtain ⟨groups, hgroups⟩ := Option.isSome_iff_exists.mp (mapM_isSome
    (f := fun group : List Source => do pure ((← group.head?), group.length)) (xs := kappas.splitBy (· == ·))
    fun group hg => by
      obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hg)
      rfl)
  refine (OrderRun.option ht wt hob hgroups).bind fun groups' u o' hu wu tu hk' hob' e => ?_
  cases hgroups.symm.trans e
  have inGroups : ∀ x ∈ groups, x.1 ∈ kappas := fun x hx => by
    obtain ⟨group, hg, e⟩ := forall₂_mem (mapM_some hgroups) hx
    obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hg)
    cases e
    exact List.mem_flatten_of_mem hg List.mem_cons_self |> fun m => by rwa [List.flatten_splitBy] at m
  refine (OrderRun.mapM _ ValBound (fun h g => valBound_grow h g) groups hu wu hob'
    fun x hx q o2 hq wq uq hk2 hob2 => ?_).bind fun spans v o3 hv wv uv hk3 hob3 ⟨spanLength, spanBound⟩ => ?_
  · obtain ⟨kappa, found⟩ := lookup x.1 (inGroups x hx)
    refine (OrderRun.option hq wq hob2 found).bind fun kappa' r o4 hr wr qr hk4 hob4 e => ?_
    cases found.symm.trans e
    have kappas4 : o4.kappas[x.1]? = some kappa := by rw [hk4, hk2, hk', hk]; exact found
    exact OrderRun.lift hob4 (HonestBuild.ofReplay wr (power_gates hr (hob4.1 _ _ kappas4).1
      (fits _ _ found).1 x.2))
  have kappasAt : ∀ o'' : Order, o''.kappas = o3.kappas → o''.kappas = order.kappas := fun o'' e => by
    rw [e, hk3, hk', hk]
  refine (OrderRun.loop groups.zipIdx #[] _ (B := fun _ _ => True) hv wv hob3 trivial
      fun x hx powers q o4 hq wq vq hk4 hob4 _ => ?_).bind fun powers r o5 hr wr vr hk5 hob5 _ => ?_
  · have hx1 : x.1.1 ∈ kappas := inGroups _ (List.fst_mem_of_mem_zipIdx hx)
    refine (OrderRun.foldlM _ _ _ (B := ValBound) hq wq hob4 (constant_bound 1 q)
        fun y hy start q' o6 hq' wq' qq' hk6 hob6 hstart => ?_).bind
      fun start r o6 hr wr qr hk6 hob6 hstart => ?_
    · have h1 : y.1 ∈ groups.zip spans := List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter hy)
      have span : ValBound y.1.2 q' := valBound_grow (spanBound _ (List.of_mem_zip h1).2) (vq.trans qq')
      have other : y.1.1.1 ∈ kappas := inGroups _ (List.of_mem_zip h1).1
      have same : o6.kappas = order.kappas := kappasAt o6 (hk6.trans hk4)
      have member : ∀ k ∈ kappas, k ∈ o6.kappas := fun k hk' => by rw [same]; exact inside k hk'
      split
      · refine (greater_run hq' wq' _ _ hob6 (fits.keep same) (member _ hx1) (member _ other)).bind
          fun d q1 o7 hq1 wq1 s1 _ hob7 hd => ?_
        refine (OrderRun.lift hob7 (HonestBuild.ofReplay wq1 (add_replay hq1 _ _ (constant_bound 1 q1) hd))).bind
          fun before q2 o8 hq2 wq2 s2 _ hob8 hb => ?_
        refine (OrderRun.lift hob8 (HonestBuild.ofReplay wq2 (mux_replay hq2 hb (valBound_grow span (s1.trans s2))
          (constant_bound 1 q2)))).bind fun m q3 o9 hq3 wq3 s3 _ hob9 hm => ?_
        exact OrderRun.lift hob9 (HonestBuild.ofReplay wq3 (mul_replay hq3 _ _
          (valBound_grow hstart (s1.trans (s2.trans s3))) hm))
      · refine (greater_run hq' wq' _ _ hob6 (fits.keep same) (member _ other) (member _ hx1)).bind
          fun before q2 o8 hq2 wq2 s2 _ hob8 hb => ?_
        refine (OrderRun.lift hob8 (HonestBuild.ofReplay wq2 (mux_replay hq2 hb (valBound_grow span s2)
          (constant_bound 1 q2)))).bind fun m q3 o9 hq3 wq3 s3 _ hob9 hm => ?_
        exact OrderRun.lift hob9 (HonestBuild.ofReplay wq3 (mul_replay hq3 _ _ (valBound_grow hstart (s2.trans s3)) hm))
    obtain ⟨kA, found⟩ := lookup _ hx1
    refine (OrderRun.option hr wr hob6 found).bind fun kA' q5 o7 hq5 wq5 rq5 hk7 hob7 e => ?_
    cases found.symm.trans e
    have stepBound : ValBound kA.step q5 :=
      (hob7.1 _ _ (by rw [kappasAt o7 (hk7.trans (hk6.trans hk4))]; exact found)).2.2
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (OrderRun.loop _ (powers, start) _ (B := fun state t => ValBound state.2 t) hq5 wq5 hob7
        (valBound_grow hstart rq5) fun j _ state q6 o8 hq6 wq6 s6 _ hob8 hpw => ?_).bind
      fun inner q7 o9 hq7 wq7 _ _ hob9 _ => OrderRun.pure hq7 wq7 hob9 ⟨_, rfl, trivial⟩
    exact (OrderRun.lift hob8 (HonestBuild.ofReplay wq6 (mul_replay hq6 _ _ hpw (valBound_grow stepBound s6)))).bind
      fun p q8 o10 hq8 wq8 _ _ hob10 hp => OrderRun.pure hq8 wq8 hob10 ⟨_, rfl, hp⟩
  exact (OrderRun.lift hob5 (HonestBuild.ofReplay wr (product_gates hr fun y hy => valBound_grow (spanBound y hy)
    vr))).bind fun p q o6 hq wq _ _ hob6 _ => OrderRun.pure hq wq hob6 ⟨sizes, mapM_some hsizes, rfl⟩

/-- At the hints of a class, `layOut` records gates only where each kappa is in the order. Its total power reads as
`x` to the sum of `2^value` over the kappas. -/
theorem layOut_replay {s : Builder} (hs : Allocated s) (h : Honest s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) (value : Source → Nat) (reads : ∀ w, Agrees w s → OrderReads w value order)
    (inside : ∀ k ∈ kappas, k ∈ order.kappas) :
    ∃ r o t, ((Order.layOut kappas).run order).run s = some ((r, o), t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ o.kappas = order.kappas ∧ OrderBound o t ∧
      (r.1.map (·.kappa) = kappas ∧ (∀ block ∈ r.1, ValBound block.power t) ∧ ValBound r.2.power t ∧
        ∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
          r.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧ r.2.high = (sizes.map fun o => 2 ^ o.high).sum) ∧
      (∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
        r.2.value = (sizes.map fun o => 2 ^ o.value).sum) ∧
      ∀ w, Agrees w t → OrderReads w value o ∧ r.2.low ≤ (kappas.map fun k => 2 ^ value k).sum ∧
        (kappas.map fun k => 2 ^ value k).sum ≤ r.2.high ∧
        eval w r.2.power = gpow ((kappas.map fun k => 2 ^ value k).sum) := by
  obtain ⟨⟨r, o⟩, t, run, ht, wt, st, ag, ⟨hk, hob, values⟩, ⟨_, _, bound⟩, reading⟩ := HonestBuild.extract
    (layOut_run hs h kappas ho (fits_of_reads (reads _ fun _ _ => rfl)) inside) (layOut_ordered hs kappas ho)
  exact ⟨r, o, t, run, ht, wt, st, ag, hk, hob, bound, values, fun w hw => reading w hw value (reads w (ag w hw))⟩

private theorem kappa_run {s : Builder} (hs : Allocated s) (h : Honest s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (memoryFull : memory.entries ≠ [])
    (heightsFull : ∀ o ∈ heights, o.entries ≠ []) (source offset : Nat)
    (inside : 2 ≤ source → source - 2 < heights.length) :
    HonestBuild s (if source = 0 then OneHot.new offset offset offset else
        if source = 1 then pure ⟨memory.low + offset, memory.value + offset, memory.entries⟩ else
          liftM heights[source - 2]? >>= fun size => pure ⟨size.low + offset, size.value + offset, size.entries⟩)
      (fun o t => OneHotBound o t ∧ o.entries ≠ [] ∧
        o.value = kappaValue memory.value (heights.map (·.value)) (source, offset)) := by
  split
  · rename_i zero
    rw [OneHot.new_point]
    exact HonestBuild.pure hs h ⟨fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound 1 s, by simp, by simp [kappaValue, zero]⟩
  split
  · rename_i zero one
    exact HonestBuild.pure hs h ⟨hm, memoryFull, by simp [kappaValue, one]⟩
  · rename_i zero one
    have lt := inside (by omega)
    exact HonestBuild.option (List.getElem?_eq_getElem lt) (HonestBuild.pure hs h
      ⟨fun x hx => hh heights[source - 2] (List.getElem_mem lt) x hx,
        heightsFull heights[source - 2] (List.getElem_mem lt),
        by simp [kappaValue, zero, one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]⟩)

/-- The lookup of a key in `ofList` with distinct keys finds a pair of the list. -/
theorem mem_of_ofList {β : Type} {ys : List (Source × β)} (distinct : ys.Pairwise fun a b => a.1 ≠ b.1)
    {k : Source} {v : β} (h : (Std.TreeMap.ofList ys compare)[k]? = some v) : (k, v) ∈ ys := by
  have pairwise : ys.Pairwise fun a b => ¬ compare a.1 b.1 = .eq :=
    distinct.imp fun h e => h (Std.LawfulEqCmp.compare_eq_iff_eq.mp e)
  by_cases mem : k ∈ ys.map Prod.fst
  · obtain ⟨⟨k', v'⟩, hm, rfl⟩ := List.mem_map.mp mem
    rw [Std.TreeMap.getElem?_ofList_of_mem Std.ReflCmp.compare_self pairwise hm] at h
    cases h
    exact hm
  · rw [Std.TreeMap.getElem?_ofList_of_contains_eq_false (by simpa using mem)] at h
    cases h

private theorem order_new_run {s : Builder} (hs : Allocated s) (h : Honest s) {memory : OneHot}
    {heights : List OneHot} (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s)
    (memoryFull : memory.entries ≠ []) (heightsFull : ∀ o ∈ heights, o.entries ≠ []) (sources : Std.TreeSet Source)
    (inside : ∀ source ∈ sources, 2 ≤ source.1 → source.1 - 2 < heights.length) :
    HonestBuild s (Order.new memory heights sources) (fun order _ => ∀ (source : Source) kappa,
      order.kappas[source]? = some kappa →
        kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source) := by
  unfold Order.new
  refine (HonestBuild.mapM₂ _ (fun x y _ => y.1 = x ∧
      y.2.oneHot.value = kappaValue memory.value (heights.map (·.value)) x) (by intro _ _ _ _ h _; exact h) _ hs h
    fun ⟨source, offset⟩ hx t ht wt st => ?_).bind fun ys u hu wu _ _ hys => HonestBuild.pure hu wu ?_
  · have keys : ys.map Prod.fst = sources.toList :=
      (map_of_forall₂ (hys.imp fun _ _ e => e.1)).trans (List.map_id _)
    have distinct : ys.Pairwise fun a b => a.1 ≠ b.1 := by
      rw [← List.pairwise_map (R := (· ≠ ·)), keys]
      exact Std.TreeSet.distinct_toList.imp fun {a b} h e => h (by subst e; exact Std.ReflCmp.compare_self)
    intro source kappa found
    obtain ⟨x, _, e, value⟩ := forall₂_mem hys (mem_of_ofList distinct found)
    simp only at e
    exact e ▸ value
  simp only [pure_bind]
  refine (kappa_run ht wt (hm.grow st) (fun o ho => (hh o ho).grow st) memoryFull heightsFull source offset
    (inside _ (Std.TreeSet.mem_toList.mp hx))).bind fun o u hu wu tu _ ⟨ho, full, value⟩ => ?_
  refine (HonestBuild.ofReplay wu (mask_gates hu ho)).bind fun mask v hv wv uv _ _ => ?_
  refine (HonestBuild.ofReplay wv (power_gates hv (ho.grow uv) full 1)).bind fun step q hq wq _ _ _ => ?_
  exact HonestBuild.pure hq wq ⟨rfl, value⟩

private theorem full_of_reads {w : Word → UInt64} {o : OneHot} {v : Nat} (h : OneHotReads w o v) :
    o.entries ≠ [] := fun e => by
  have := h.2.1
  rw [e, List.length_nil] at this
  have := h.1
  omega

/-- At the hints of a class, `Order.new` records gates only where each source of a table has its height. Each kappa
reads as the value of its source where the memory one-hot reads as `m` and the height one-hots as `hs`. -/
theorem order_new_replay {s : Builder} (alloc : Allocated s) (h : Honest s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (sources : Std.TreeSet Source) (m : Nat)
    (hs : List Nat) (memoryRead : ∀ w, Agrees w s → OneHotReads w memory m)
    (heightsRead : ∀ w, Agrees w s → List.Forall₂ (OneHotReads w) heights hs)
    (inside : ∀ source ∈ sources, 2 ≤ source.1 → source.1 - 2 < heights.length) :
    ∃ order t, (Order.new memory heights sources).run s = some (order, t) ∧ Allocated t ∧ Honest t ∧
      s.values.size ≤ t.values.size ∧ (∀ w, Agrees w t → Agrees w s) ∧ OrderBound order t ∧
      OrderShape memory heights sources order ∧
      (∀ (source : Source) kappa, order.kappas[source]? = some kappa →
        kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source) ∧
      ∀ w, Agrees w t → OrderReads w (kappaValue m hs) order := by
  have heightsFull : ∀ o ∈ heights, o.entries ≠ [] := fun o ho => by
    obtain ⟨v, _, r⟩ := forall₂_mem (heightsRead _ fun _ _ => rfl).flip ho
    exact full_of_reads r
  obtain ⟨order, t, run, ht, wt, st, ag, values, ⟨hob, shape⟩, reading⟩ := HonestBuild.extract
    (order_new_run alloc h hm hh (full_of_reads (memoryRead _ fun _ _ => rfl)) heightsFull sources inside)
    (order_new_checked alloc hm hh sources)
  exact ⟨order, t, run, ht, wt, st, ag, hob, shape, values, fun w hw =>
    reading w hw m hs (memoryRead w (ag w hw)) (heightsRead w (ag w hw))⟩

end VerifierCircuit.Proof
