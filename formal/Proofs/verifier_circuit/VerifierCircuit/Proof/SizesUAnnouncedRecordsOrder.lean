module

public import VerifierCircuit.Proof.SizesUAnnouncedRecordsSpans
public import VerifierCircuit.Proof.SizesUOrderReplay
import VerifierCircuit.Proof.ComposePinsUSizesLayOutRuns
import VerifierCircuit.Proof.WhirLevelULadderReplay
import VerifierCircuit.Proof.MerkleHonestSteps
import VerifierCircuit.Proof.BusOffsetPolynomials
import Mathlib.Data.List.SplitBy

/-! # The recording of the order at any hints

`Order.new` and `Order.layOut` record runs from any allocated builder where each lookup finds its kappa
(`order_new_records`, `layOut_records`). They record gates only, so no guard reads a hint. The facts that the extract
lemmas of `SizesUOrderStep` and `SizesUOrder` give of each run come with them. Where the one-hots of the sizes fit, the
total power of `layOut` is a constant only as `x` to its total.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (gpow)

attribute [local instance] lexOrd

/-- A step of the order from `order` at `s` that records gates only. It keeps the kappas and bounds the order. -/
private def ORun {α : Type} (s : Builder) (order : Order) (f : StateT Order Build α)
    (B : α → Builder → Prop) : Prop :=
  Replay s (f.run order) (fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧ B r.1 t)

namespace ORun

variable {α β γ : Type} {s : Builder} {order : Order} {B : α → Builder → Prop}

private theorem pure (hs : Allocated s) (ho : OrderBound order s) {a : α} (hb : B a s) :
    ORun s order (Pure.pure a) B :=
  Replay.pure hs ⟨rfl, ho, hb⟩

private theorem bind {f : StateT Order Build α} {g : α → StateT Order Build β} {C : β → Builder → Prop}
    (hf : ORun s order f B)
    (hg : ∀ a t o, Allocated t → s.values.size ≤ t.values.size → o.kappas = order.kappas →
      OrderBound o t → B a t → ORun t o (g a) C) : ORun s order (f >>= g) C := by
  unfold ORun at *
  rw [StateT.run_bind]
  exact hf.bind fun r t ht st ⟨hk, hob, hb⟩ =>
    (hg r.1 t r.2 ht st.size hk hob hb).imp fun _ _ _ _ ⟨hk', hob', hc⟩ => ⟨hk'.trans hk, hob', hc⟩

private theorem get {g : Order → StateT Order Build β} {C : β → Builder → Prop} (h : ORun s order (g order) C) :
    ORun s order (MonadState.get >>= g) C := by
  unfold ORun at *
  rwa [StateT.run_bind, StateT.run_get, pure_bind]

private theorem lift (ho : OrderBound order s) {f : Build α} (h : Replay s f B) : ORun s order (liftM f) B := by
  unfold ORun
  change Replay s (f >>= fun a => Pure.pure (a, order)) _
  exact h.bind fun a t ht st hb => Replay.pure ht ⟨rfl, ho.grow st.size, hb⟩

private theorem found (hs : Allocated s) (ho : OrderBound order s) {x : Option α} {a : α}
    (found : x = some a) (hb : B a s) : ORun s order (liftM x) B := by
  subst found
  exact pure hs ho hb

private theorem option (hs : Allocated s) (ho : OrderBound order s) {x : Option α} {a : α}
    (e : x = some a) : ORun s order (liftM x) (fun y _ => x = some y) :=
  found hs ho e e

private theorem mapM₂ (f : β → StateT Order Build α) (B : β → α → Builder → Prop)
    (grow : ∀ {x : β} {y : α} {s t : Builder}, B x y s → s.values.size ≤ t.values.size → B x y t) (xs : List β)
    (hs : Allocated s) (ho : OrderBound order s)
    (step : ∀ x ∈ xs, ∀ t o, Allocated t → s.values.size ≤ t.values.size → o.kappas = order.kappas →
      OrderBound o t → ORun t o (f x) (B x)) :
    ORun s order (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => B x y t) xs ys) := by
  induction xs generalizing s order with
  | nil => exact pure hs ho .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    refine (step x (by simp) s order hs (Nat.le_refl _) rfl ho).bind fun y t o ht st hk hob hy => ?_
    refine (ih ht hob fun x' hx' u o' hu tu hk' hob' =>
      step x' (by simp [hx']) u o' hu (st.trans tu) (hk'.trans hk) hob').bind
      fun ys u o' hu tu _ hob' hys => pure hu hob' (.cons (grow hy tu) hys)

/-- A loop whose body yields and keeps an invariant of the state. -/
private theorem loop (xs : List β) (init : γ) (body : β → γ → StateT Order Build (ForInStep γ))
    {B : γ → Builder → Prop} (hs : Allocated s) (ho : OrderBound order s) (h0 : B init s)
    (step : ∀ x ∈ xs, ∀ b q o, Allocated q → s.values.size ≤ q.values.size → o.kappas = order.kappas →
      OrderBound o q → B b q → ORun q o (body x b) (fun r u => ∃ b', r = .yield b' ∧ B b' u)) :
    ORun s order (forIn xs init body) B := by
  induction xs generalizing s order init with
  | nil => exact pure hs ho h0
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine (step x (by simp) init s order hs (Nat.le_refl _) rfl ho h0).bind
      fun r t o ht st hk hob ⟨b', hr, hb'⟩ => ?_
    subst hr
    exact ih b' ht hob hb' fun y hy b u o' hu tu hk' hob' hb =>
      step y (by simp [hy]) b u o' hu (st.trans tu) (hk'.trans hk) hob' hb

private theorem foldlM (f : γ → β → StateT Order Build γ) (xs : List β) (init : γ) {B : γ → Builder → Prop}
    (hs : Allocated s) (ho : OrderBound order s) (h0 : B init s)
    (step : ∀ x ∈ xs, ∀ b q o, Allocated q → s.values.size ≤ q.values.size → o.kappas = order.kappas →
      OrderBound o q → B b q → ORun q o (f b x) B) :
    ORun s order (xs.foldlM f init) B := by
  have form : xs.foldlM f init = forIn xs init fun x b => (fun c => ForInStep.yield c) <$> f b x := by
    rw [List.forIn_yield_eq_foldlM]
    simp only [id_map']
  rw [form]
  refine loop xs init _ hs ho h0 fun x hx b q o hq sq hk hob hb => ?_
  rw [map_eq_pure_bind]
  exact (step x hx b q o hq sq hk hob hb).bind fun b' u o' hu _ _ hob' hb' => pure hu hob' ⟨b', rfl, hb'⟩

end ORun

/-- `greater` records gates only where both kappas are in the order. -/
private theorem greater_records {s : Builder} (hs : Allocated s) (a b : Source) {order : Order}
    (ho : OrderBound order s) (fits : Fits order) (ha : a ∈ order.kappas) (hb : b ∈ order.kappas) :
    ORun s order (Order.greater a b) ValBound := by
  unfold Order.greater
  split
  · exact ORun.pure hs ho (constant_bound 0 s)
  refine ORun.get ?_
  split
  · rename_i x found
    exact ORun.pure hs ho (ho.2 _ x found)
  refine ORun.get ?_
  obtain ⟨kA, foundA⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp ha)
  obtain ⟨kB, foundB⟩ := Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp hb)
  refine (ORun.option hs ho foundA).bind fun kA' t o ht st hk hob e => ?_
  cases foundA.symm.trans e
  obtain ⟨kappaA, maskA, stepA⟩ := kA
  refine ORun.get ?_
  refine (ORun.option ht hob (x := o.kappas[b]?) (by rw [hk]; exact foundB)).bind
    fun kB' u o' hu tu hk' hob' e => ?_
  cases (show o.kappas[b]? = some kB by rw [hk]; exact foundB).symm.trans e
  dsimp only
  have fitsA := fits a _ foundA
  have fitsB := fits b _ foundB
  have boundA := hob'.1 a _ (by rw [hk', hk]; exact foundA)
  have boundB := hob'.1 b _ (by rw [hk', hk]; exact foundB)
  refine (ORun.mapM₂ _ (fun _ y t => ValBound y t) (fun h g => valBound_grow h g) _ hu hob'
    fun k _ q o'' hq uq _ hob'' => ?_).bind fun below q o'' hq uq hk'' hob'' hbelow => ?_
  · split
    · exact ORun.found hq hob'' (List.getElem?_eq_getElem (by simp only at fitsA; omega))
        (valBound_grow (boundA.2.1 _ (List.getElem_mem _)) uq)
    · exact ORun.pure hq hob'' (constant_bound 0 q)
  have len := hbelow.length_eq.symm
  have selected := oneHot_select_replay hq kB.oneHot below (boundB.1.grow uq)
    (fun y hy => let ⟨_, _, h⟩ := forall₂_mem hbelow hy; h) ?_ ?_
  · unfold ORun
    simp only [StateT.run_bind, StateT.run_monadLift, StateT.run_modify, StateT.run_pure, bind_assoc, pure_bind]
    refine selected.bind fun g r hr er hg => Replay.pure hr ⟨rfl, ⟨(hob''.grow er.size).1, fun p x e => ?_⟩, hg⟩
    rw [Std.TreeMap.getElem?_insert] at e
    split at e
    · cases e
      exact hg
    · exact (hob''.grow er.size).2 p x e
  · rw [len, List.length_range']
    unfold OneHot.high
    have := List.length_pos_of_ne_nil fitsB.1
    omega
  · intro e
    rw [e, List.length_nil, List.length_range'] at len
    unfold OneHot.high at len
    have := List.length_pos_of_ne_nil fitsB.1
    omega

/-- The product of constants `x^(f x)` is `x` to the sum of `f`. -/
private theorem prod_gpow {α : Type} (f : α → Nat) : ∀ {xs : List α} {ys : List Val},
    List.Forall₂ (fun x y => y.cells = none → y.offset = gpow (f x)) xs ys → (∀ y ∈ ys, y.cells = none) →
    (ys.map (·.offset)).prod = gpow ((xs.map f).sum)
  | _, _, .nil, _ => by simp [gpow]
  | _, _, .cons h rest, c => by
    rw [List.map_cons, List.prod_cons, h (c _ List.mem_cons_self),
      prod_gpow f rest fun y hy => c y (List.mem_cons_of_mem _ hy), List.map_cons, List.sum_cons]
    simp only [gpow, pow_add]

/-- `layOut` records gates only where each kappa is in the order. Its total power is a constant only as `x` to its
total. -/
private theorem layOut_run' {s : Builder} (hs : Allocated s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) (fits : ∀ (source : Source) kappa, order.kappas[source]? = some kappa → KappaFits s kappa)
    (inside : ∀ k ∈ kappas, k ∈ order.kappas) :
    ORun s order (Order.layOut kappas) (fun r _ => ∃ sizes : List OneHot,
      List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
        r.2.value = (sizes.map fun o => 2 ^ o.value).sum ∧
        (r.2.power.cells = none → r.2.power.offset = gpow r.2.value)) := by
  have fits' : Fits order := fun source kappa e => ⟨(fits source kappa e).1.1, (fits source kappa e).2⟩
  let F : Source → Nat := fun k => 2 ^ ((order.kappas[k]?.map (·.oneHot.value)).getD 0)
  have lookup : ∀ k ∈ kappas, ∃ kappa, order.kappas[k]? = some kappa := fun k hk =>
    Option.isSome_iff_exists.mp (Std.TreeMap.mem_iff_isSome_getElem?.mp (inside k hk))
  unfold Order.layOut
  refine ORun.get ?_
  obtain ⟨sizes, hsizes⟩ := Option.isSome_iff_exists.mp (mapM_isSome (f := fun kappa =>
    (·.oneHot) <$> order.kappas[kappa]?) (xs := kappas) fun k hk => by
      obtain ⟨kappa, e⟩ := lookup k hk
      simp [e])
  refine (ORun.option hs ho hsizes).bind fun sizes' t o ht st hk hob e => ?_
  cases hsizes.symm.trans e
  split
  rename_i indices _ offsets
  dsimp only
  obtain ⟨groups, hgroups⟩ := Option.isSome_iff_exists.mp (mapM_isSome
    (f := fun group : List Source => do pure ((← group.head?), group.length)) (xs := kappas.splitBy (· == ·))
    fun group hg => by
      obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hg)
      rfl)
  refine (ORun.option ht hob hgroups).bind fun groups' u o' hu tu hk' hob' e => ?_
  cases hgroups.symm.trans e
  have inGroups : ∀ x ∈ groups, x.1 ∈ kappas := fun x hx => by
    obtain ⟨group, hg, e⟩ := forall₂_mem (mapM_some hgroups) hx
    obtain ⟨k, rest, rfl⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem_splitBy hg)
    cases e
    exact List.mem_flatten_of_mem hg List.mem_cons_self |> fun m => by rwa [List.flatten_splitBy] at m
  refine (ORun.mapM₂ _ (fun (x : Source × Nat) span t =>
      ValBound span t ∧ (span.cells = none → span.offset = gpow (x.2 * F x.1)))
    (fun h g => ⟨valBound_grow h.1 g, h.2⟩) groups hu hob'
    fun x hx q o2 hq uq hk2 hob2 => ?_).bind fun spans v o3 hv uv hk3 hob3 hspans => ?_
  · obtain ⟨kappa, found⟩ := lookup x.1 (inGroups x hx)
    refine (ORun.option hq hob2 found).bind fun kappa' r o4 hr qr hk4 hob4 e => ?_
    cases found.symm.trans e
    have kappas4 : o4.kappas[x.1]? = some kappa := by rw [hk4, hk2, hk', hk]; exact found
    have fitsR : SizeFits r kappa.oneHot := (fits _ _ found).1.grow hs hr (by omega)
    have value : F x.1 = 2 ^ kappa.oneHot.value := by simp [F, found]
    exact ORun.lift hob4 ((power_gates hr (hob4.1 _ _ kappas4).1 fitsR.1 x.2).withRunFact
      fun span _ run c => by rw [value]; exact power_constant run hr.size fitsR c)
  have spanBound : ∀ y ∈ spans, ValBound y v := fun y hy => let ⟨_, _, h⟩ := forall₂_mem hspans hy; h.1
  have kappasAt : ∀ o'' : Order, o''.kappas = o3.kappas → o''.kappas = order.kappas := fun o'' e => by
    rw [e, hk3, hk', hk]
  refine (ORun.loop groups.zipIdx #[] _ (B := fun _ _ => True) hv hob3 trivial
      fun x hx powers q o4 hq vq hk4 hob4 _ => ?_).bind fun powers r o5 hr vr hk5 hob5 _ => ?_
  · have hx1 : x.1.1 ∈ kappas := inGroups _ (List.fst_mem_of_mem_zipIdx hx)
    refine (ORun.foldlM _ _ _ (B := ValBound) hq hob4 (constant_bound 1 q)
        fun y hy start q' o6 hq' qq' hk6 hob6 hstart => ?_).bind
      fun start r o6 hr qr hk6 hob6 hstart => ?_
    · have h1 : y.1 ∈ groups.zip spans := List.fst_mem_of_mem_zipIdx (List.mem_of_mem_filter hy)
      have span : ValBound y.1.2 q' := valBound_grow (spanBound _ (List.of_mem_zip h1).2) (vq.trans qq')
      have other : y.1.1.1 ∈ kappas := inGroups _ (List.of_mem_zip h1).1
      have same : o6.kappas = order.kappas := kappasAt o6 (hk6.trans hk4)
      have member : ∀ k ∈ kappas, k ∈ o6.kappas := fun k hk' => by rw [same]; exact inside k hk'
      split
      · refine (greater_records hq' _ _ hob6 (fits'.keep same) (member _ hx1) (member _ other)).bind
          fun d q1 o7 hq1 s1 _ hob7 hd => ?_
        refine (ORun.lift hob7 (add_replay hq1 _ _ (constant_bound 1 q1) hd)).bind
          fun before q2 o8 hq2 s2 _ hob8 hb => ?_
        refine (ORun.lift hob8 (mux_replay hq2 hb (valBound_grow span (s1.trans s2))
          (constant_bound 1 q2))).bind fun m q3 o9 hq3 s3 _ hob9 hm => ?_
        exact ORun.lift hob9 (mul_replay hq3 _ _ (valBound_grow hstart (s1.trans (s2.trans s3))) hm)
      · refine (greater_records hq' _ _ hob6 (fits'.keep same) (member _ other) (member _ hx1)).bind
          fun before q2 o8 hq2 s2 _ hob8 hb => ?_
        refine (ORun.lift hob8 (mux_replay hq2 hb (valBound_grow span s2) (constant_bound 1 q2))).bind
          fun m q3 o9 hq3 s3 _ hob9 hm => ?_
        exact ORun.lift hob9 (mul_replay hq3 _ _ (valBound_grow hstart (s2.trans s3)) hm)
    obtain ⟨kA, found⟩ := lookup _ hx1
    refine (ORun.option hr hob6 found).bind fun kA' q5 o7 hq5 rq5 hk7 hob7 e => ?_
    cases found.symm.trans e
    have stepBound : ValBound kA.step q5 :=
      (hob7.1 _ _ (by rw [kappasAt o7 (hk7.trans (hk6.trans hk4))]; exact found)).2.2
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    refine (ORun.loop _ (powers, start) _ (B := fun state t => ValBound state.2 t) hq5 hob7
        (valBound_grow hstart rq5) fun j _ state q6 o8 hq6 s6 _ hob8 hpw => ?_).bind
      fun inner q7 o9 hq7 _ _ hob9 _ => ORun.pure hq7 hob9 ⟨_, rfl, trivial⟩
    exact (ORun.lift hob8 (mul_replay hq6 _ _ hpw (valBound_grow stepBound s6))).bind
      fun p q8 o10 hq8 _ _ hob10 hp => ORun.pure hq8 hob10 ⟨_, rfl, hp⟩
  have total : ∀ p t', (product spans).run r = some (p, t') → p.cells = none →
      p.offset = gpow ((sizes.map fun o => 2 ^ o.value).sum) := fun p t' run c => by
    have nonzero : ∀ y ∈ spans, y.cells = none → y.offset ≠ 0 := fun y hy cy => by
      obtain ⟨x, _, _, hc⟩ := forall₂_mem hspans hy
      rw [hc cy]
      exact Pins.Front.gpow_ne_zero _
    obtain ⟨_, constant, e⟩ := product_constant run hr.size (fun _ => one_ne_zero) nonzero c
    have sizesSum : (kappas.map F).sum = (sizes.map fun o => 2 ^ o.value).sum := by
      rw [map_of_forall₂ ((mapM_some hsizes).imp fun k o e => ?_)]
      cases h : order.kappas[k]? with
      | none => simp [h] at e
      | some kappa =>
        obtain rfl : kappa.oneHot = o := by simpa [h] using e
        simp [F, h]
    rw [e, show (Val.constant 1).offset = 1 from rfl, one_mul,
      prod_gpow (fun x : Source × Nat => x.2 * F x.1) (hspans.imp fun _ _ h => h.2) constant,
      Pins.Front.groups_sum_of_mapM F hgroups, sizesSum]
  exact (ORun.lift hob5 ((product_gates hr fun y hy => valBound_grow (spanBound y hy) vr).withRunFact
    fun p t' run => total p t' run)).bind fun p q o6 hq _ _ hob6 hp =>
      ORun.pure hq hob6 ⟨sizes, mapM_some hsizes, rfl, hp.2⟩

private theorem sum_map_le {α : Type} {f g : α → Nat} : ∀ {l : List α}, (∀ x ∈ l, f x ≤ g x) →
    (l.map f).sum ≤ (l.map g).sum
  | [], _ => le_refl _
  | x :: l, h => by
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x List.mem_cons_self) (sum_map_le fun y m => h y (List.mem_cons_of_mem _ m))

private theorem forall₂_unique {α β : Type} {f : α → Option β} : ∀ {xs : List α} {ys zs : List β},
    List.Forall₂ (fun x y => f x = some y) xs ys → List.Forall₂ (fun x y => f x = some y) xs zs → ys = zs
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons a r, .cons b q => by rw [a] at b; cases b; rw [forall₂_unique r q]

/-- `layOut` records gates only where each kappa is in the order, at any hints. Its total lies between the totals of
the least and the largest values, and its total power is a constant only as `x` to its total. -/
theorem layOut_records {s : Builder} (hs : Allocated s) (kappas : List Source) {order : Order}
    (ho : OrderBound order s) (fits : ∀ (source : Source) kappa, order.kappas[source]? = some kappa → KappaFits s kappa)
    (inside : ∀ k ∈ kappas, k ∈ order.kappas) :
    Replay s ((Order.layOut kappas).run order) (fun r t => r.2.kappas = order.kappas ∧ OrderBound r.2 t ∧
      r.1.1.map (·.kappa) = kappas ∧ (∀ block ∈ r.1.1, ValBound block.power t) ∧ ValBound r.1.2.power t ∧
      (∃ sizes : List OneHot, List.Forall₂ (fun k o => (·.oneHot) <$> order.kappas[k]? = some o) kappas sizes ∧
        r.1.2.low = (sizes.map fun o => 2 ^ o.low).sum ∧ r.1.2.value = (sizes.map fun o => 2 ^ o.value).sum ∧
        r.1.2.high = (sizes.map fun o => 2 ^ o.high).sum) ∧
      r.1.2.low ≤ r.1.2.value ∧ r.1.2.value ≤ r.1.2.high ∧
      (r.1.2.power.cells = none → r.1.2.power.offset = gpow r.1.2.value)) := by
  obtain ⟨r, t, run, ht, et, hk, hob, sizes, hsizes, value, constant⟩ := layOut_run' hs kappas ho fits inside
  obtain ⟨_, _, ⟨_, _, kappasOf, blocks, power, sizes', hsizes', low, high⟩, _⟩ :=
    (layOut_ordered hs kappas ho).check run
  obtain rfl := forall₂_unique hsizes' hsizes
  have range : ∀ o ∈ sizes', o.low ≤ o.value ∧ o.value ≤ o.high := fun o m => by
    obtain ⟨k, _, e⟩ := forall₂_mem hsizes' m
    cases h : order.kappas[k]? with
    | none => simp [h] at e
    | some kappa =>
      obtain rfl : kappa.oneHot = o := by simpa [h] using e
      exact ⟨(fits k kappa h).1.2.1, (fits k kappa h).1.2.2.1⟩
  refine ⟨r, t, run, ht, et, hk, hob, kappasOf, blocks, power, ⟨sizes', hsizes', low, value, high⟩, ?_, ?_, constant⟩
  · rw [low, value]
    exact sum_map_le fun o m => Nat.pow_le_pow_right (by decide) (range o m).1
  · rw [value, high]
    exact sum_map_le fun o m => Nat.pow_le_pow_right (by decide) (range o m).2

private theorem kappa_records {s b : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (memoryFits : SizeFits b memory)
    (heightsFits : ∀ o ∈ heights, SizeFits b o) (source offset : Nat)
    (inside : 2 ≤ source → source - 2 < heights.length) :
    Replay s (if source = 0 then OneHot.new offset offset offset else
        if source = 1 then pure ⟨memory.low + offset, memory.value + offset, memory.entries⟩ else
          liftM heights[source - 2]? >>= fun size => pure ⟨size.low + offset, size.value + offset, size.entries⟩)
      (fun o t => OneHotBound o t ∧ SizeFits b o ∧
        o.value = kappaValue memory.value (heights.map (·.value)) (source, offset)) := by
  have shift : ∀ o : OneHot, SizeFits b o → SizeFits b ⟨o.low + offset, o.value + offset, o.entries⟩ :=
    fun o ⟨full, lo, hi, sep⟩ => ⟨full, by dsimp only; omega, by
      unfold OneHot.high at hi ⊢
      have := List.length_pos_of_ne_nil full
      dsimp only
      omega, sep⟩
  split
  · rename_i zero
    rw [OneHot.new_point]
    exact Replay.pure hs ⟨fun x hx => by
      obtain rfl := List.mem_singleton.mp hx
      exact constant_bound 1 s, ⟨by simp, le_refl _, by simp [OneHot.high], .inl rfl⟩, by simp [kappaValue, zero]⟩
  split
  · rename_i zero one
    exact Replay.pure hs ⟨hm, shift memory memoryFits, by simp [kappaValue, one]⟩
  · rename_i zero one
    have lt := inside (by omega)
    exact Replay.option (List.getElem?_eq_getElem lt) (Replay.pure hs
      ⟨fun x hx => hh heights[source - 2] (List.getElem_mem lt) x hx,
        shift _ (heightsFits _ (List.getElem_mem lt)),
        by simp [kappaValue, zero, one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]⟩)

/-- `Order.new` records gates only where each source of a table has its height, at any hints. Each kappa has the value
of its source and fits where the one-hots of the sizes fit. -/
theorem order_new_records {s : Builder} (hs : Allocated s) {memory : OneHot} {heights : List OneHot}
    (hm : OneHotBound memory s) (hh : ∀ o ∈ heights, OneHotBound o s) (memoryFits : SizeFits s memory)
    (heightsFits : ∀ o ∈ heights, SizeFits s o) (sources : Std.TreeSet Source)
    (inside : ∀ source ∈ sources, 2 ≤ source.1 → source.1 - 2 < heights.length) :
    Replay s (Order.new memory heights sources) (fun order t => OrderBound order t ∧
      OrderShape memory heights sources order ∧ ∀ (source : Source) kappa, order.kappas[source]? = some kappa →
        kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source ∧ KappaFits t kappa) := by
  have records : Replay s (Order.new memory heights sources) (fun order _ => ∀ (source : Source) kappa,
      order.kappas[source]? = some kappa →
        kappa.oneHot.value = kappaValue memory.value (heights.map (·.value)) source ∧ KappaFits s kappa) := by
    unfold Order.new
    refine (Replay.mapM₂ _ hs (P := fun x y _ => y.1 = x ∧
        y.2.oneHot.value = kappaValue memory.value (heights.map (·.value)) x ∧ KappaFits s y.2) (fun h _ => by exact h)
      fun ⟨source, offset⟩ hx t ht st => ?_).bind fun ys u hu _ hys => Replay.pure hu ?_
    · have keys : ys.map Prod.fst = sources.toList :=
        (map_of_forall₂ (hys.imp fun _ _ e => e.1)).trans (List.map_id _)
      have distinct : ys.Pairwise fun a b => a.1 ≠ b.1 := by
        rw [← List.pairwise_map (R := (· ≠ ·)), keys]
        exact Std.TreeSet.distinct_toList.imp fun {a b} h e => h (by subst e; exact Std.ReflCmp.compare_self)
      intro source kappa found
      obtain ⟨x, _, e, value, kappaFits⟩ := forall₂_mem hys (mem_of_ofList distinct found)
      simp only at e
      exact e ▸ ⟨value, kappaFits⟩
    simp only [pure_bind]
    refine (kappa_records ht (hm.grow st) (fun o ho => (hh o ho).grow st) memoryFits heightsFits source offset
      (inside _ (Std.TreeSet.mem_toList.mp hx))).bind fun o u hu eu ⟨ho, sizeFits, value⟩ => ?_
    refine ((mask_gates hu ho).withResult (mask_length o)).bind fun mask v hv ev ⟨_, len⟩ => ?_
    refine (power_gates hv (ho.grow ev.size) sizeFits.1 1).bind fun step q hq _ _ => Replay.pure hq
      ⟨rfl, value, sizeFits, ?_⟩
    rw [len]
    unfold OneHot.high
    have := List.length_pos_of_ne_nil sizeFits.1
    dsimp only
    omega
  obtain ⟨order, t, run, ht, et, facts⟩ := records
  obtain ⟨_, _, ⟨bound, shape⟩, _⟩ := (order_new_checked hs hm hh sources).check run
  exact ⟨order, t, run, ht, et, bound, shape, fun source kappa e =>
    ⟨(facts source kappa e).1, (facts source kappa e).2.1.grow hs ht et.size, (facts source kappa e).2.2⟩⟩

end VerifierCircuit.Proof
