module

public import VerifierCircuit.Proof.StackUWeight
import Batteries.Control.Lemmas

/-! # The allocation of the weights of the placements

What the places of a cube share at a bounded point and the weight of a bounded place extend an allocated builder and
are bounded (`atCube_partial`, `weight_partial`). Where the lookups succeed at a point of `n` coordinates
(`CubeFits`, `PlaceFits`), they also run (`atCube_replay`, `weight_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

attribute [local instance] lexOrd

theorem PartialReplay.next {α β : Type} {s : Builder} {f : Build α} {g : α → Build β}
    {P : α → Builder → Prop} {Q : β → Builder → Prop} (hf : PartialReplay s f P)
    (hg : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → PartialReplay b (g a) Q) :
    PartialReplay s (f >>= g) Q :=
  hf.bind fun a b hb sb h => hg a b hb sb.size h

theorem PartialReplay.vectorMapM {α β : Type} {n : Nat} {s : Builder} {f : α → Build β}
    {P : List β → Builder → Prop} (v : Vector α n) (h : PartialReplay s (v.toList.mapM f) P) :
    PartialReplay s (v.mapM f) (fun out b => P out.toList b) :=
  ⟨fun run => h.run (vectorMapM_run v run)⟩

theorem option_holds {α : Type} {s : Builder} (hs : Allocated s) (o : Option α) {P : α → Builder → Prop}
    (h : ∀ a, o = some a → P a s) : PartialReplay s (liftM o : Build α) P := by
  constructor
  intro a t run
  cases o with
  | none => cases run
  | some x => cases run; exact (Replay.pure hs (h a rfl)).partial.run rfl

theorem option_partial {α : Type} {s : Builder} (hs : Allocated s) (o : Option α) :
    PartialReplay s (liftM o : Build α) (fun a _ => o = some a) :=
  option_holds hs o fun _ e => e

theorem select_partial {s : Builder} (hs : Allocated s) {o : OneHot} {values : List Val}
    (ho : ∀ x ∈ o.entries, ValBound x s) (hv : ListBound values s) : PartialReplay s (o.select values) ValBound := by
  by_cases len : values.length = o.entries.length
  · cases values with
    | nil =>
      constructor
      intro _ _ run
      simp only [OneHot.select, len, guard, ite_true, pure_bind, StateT.run_failure] at run
      cases run
    | cons first rest => exact (select_replay hs o _ ho hv len (List.cons_ne_nil _ _)).partial
  · constructor
    intro _ _ run
    simp only [OneHot.select, len, guard, ite_false, StateT.run_bind, StateT.run_failure] at run
    cases run

theorem Replay.next {α β : Type} {s : Builder} {f : Build α} {g : α → Build β} {P : α → Builder → Prop}
    {Q : β → Builder → Prop} (hf : Replay s f P)
    (hg : ∀ a b, Allocated b → s.values.size ≤ b.values.size → P a b → Replay b (g a) Q) : Replay s (f >>= g) Q :=
  hf.bind fun a b hb sb h => hg a b hb sb.size h

theorem option_replay {α : Type} {s : Builder} (hs : Allocated s) {o : Option α} {a : α} (found : o = some a)
    {P : α → Builder → Prop} (h : P a s) : Replay s (liftM o : Build α) P := by
  subst found
  exact Replay.pure hs h

/-- A `mapM` relates its inputs and its outputs and bounds the outputs. -/
theorem Replay.forall₂ {α β : Type} (f : α → Build β) (R : α → β → Prop) (B : β → Builder → Prop)
    (grow : ∀ {y : β} {s t : Builder}, B y s → s.values.size ≤ t.values.size → B y t) :
    ∀ (xs : List α) {s : Builder}, Allocated s →
      (∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f x) (fun y t => R x y ∧ B y t)) →
      Replay s (xs.mapM f) (fun ys t => List.Forall₂ R xs ys ∧ ∀ y ∈ ys, B y t)
  | [], _, hs, _ => Replay.pure hs ⟨.nil, by simp⟩
  | x :: xs, s, hs, step => by
    rw [List.mapM_cons]
    refine (step x (by simp) s hs le_rfl).next fun y t ht st ⟨r, hy⟩ => ?_
    refine (Replay.forall₂ f R B grow xs ht fun x' hx' u hu tu => step x' (by simp [hx']) u hu (by omega)).next
      fun ys u hu tu ⟨rel, hys⟩ => Replay.pure hu ⟨.cons r rel, fun z hz => ?_⟩
    exact (List.mem_cons.mp hz).elim (fun e => e ▸ grow hy tu) (hys z)

theorem Replay.vectorMapM {α β : Type} {n : Nat} {s : Builder} {f : α → Build β} {P : List β → Builder → Prop}
    (v : Vector α n) (h : Replay s (v.toList.mapM f) P) : Replay s (v.mapM f) (fun out b => P out.toList b) := by
  obtain ⟨ys, t, run, ht, e, p⟩ := h
  have map := vectorMapM_map f v s
  rw [run] at map
  cases found : (v.mapM f).run s with
  | none => rw [found] at map; cases map
  | some r =>
    rw [found] at map
    cases map
    exact ⟨r.1, r.2, found, ht, e, p⟩

/-- The stacked weight of bounded bits and points of one length runs. -/
theorem stackedWeight_replay {s : Builder} (hs : Allocated s) {bits point x : List Val} (hb : ListBound bits s)
    (hp : ListBound point s) (hx : ListBound x s) (length : bits.length = point.length ∧ point.length = x.length) :
    Replay s (stackedWeight bits point x) ValBound := by
  unfold stackedWeight
  simp only [length, guard_true, pure_bind, and_self]
  refine Replay.listFold _ _ (P := ValBound) hs (constant_bound _ _) ?_
  rintro ⟨⟨bit, p⟩, y⟩ m b hb' sb acc hacc
  have ⟨mbp, my⟩ := List.of_mem_zip m
  have ⟨mb, mp⟩ := List.of_mem_zip mbp
  refine (add_replay hb' _ _ (constant_bound _ _) (valBound_grow (hp p mp) sb)).next fun a c hc bc h₁ => ?_
  refine (add_replay hc _ _ h₁ (valBound_grow (hb bit mb) (by omega))).next fun a' d hd cd h₂ => ?_
  refine (add_replay hd _ _ h₂ (valBound_grow (hx y my) (by omega))).next fun a'' e he de h₃ => ?_
  exact mul_replay he _ _ (valBound_grow hacc (by omega)) h₃

/-- The stacked weight of bounded bits and points is bounded. -/
theorem stackedWeight_partial {s : Builder} (hs : Allocated s) {bits point x : List Val}
    (hb : ListBound bits s) (hp : ListBound point s) (hx : ListBound x s) :
    PartialReplay s (stackedWeight bits point x) ValBound := by
  unfold stackedWeight
  exact PartialReplay.guard _ fun length => by
    simpa only [stackedWeight, length, guard_true, pure_bind, and_self] using
      (stackedWeight_replay hs hb hp hx length).partial

theorem zeros_bound (n : Nat) (b : Builder) : ListBound (List.replicate n (Val.constant 0)) b :=
  fun _ m => (List.eq_of_mem_replicate m) ▸ constant_bound _ _

/-- The point, the eq weights of the group bits and the windows of what the places of a cube share are bounded. -/
def SharedBound (shared : At) (b : Builder) : Prop :=
  ListBound shared.point b ∧ (∀ h ∈ shared.highs, ∀ v ∈ h.toList, ValBound v b) ∧
    ∀ (source : Source) ws, shared.windows[source]? = some ws → ListBound ws b

theorem SharedBound.grow {shared : At} {b c : Builder} (h : SharedBound shared b)
    (g : b.values.size ≤ c.values.size) : SharedBound shared c :=
  ⟨listBound_grow h.1 g, fun hs m v n => valBound_grow (h.2.1 hs m v n) g,
    fun source ws e => listBound_grow (h.2.2 source ws e) g⟩

/-- The present `ofList_value` of `FinishUReadyOrder`, which sits far from this module in the build. -/
theorem ofList_value {β : Type} {P : β → Prop} {ys : List (Source × β)} (h : ∀ p ∈ ys, P p.2) {k : Source}
    {v : β} (e : (Std.TreeMap.ofList ys compare)[k]? = some v) : P v := by
  rw [Std.TreeMap.ofList_eq_insertMany_empty, Std.TreeMap.getElem?_insertMany_list] at e
  simp only [Std.TreeMap.getElem?_emptyc, Option.or_none, List.findSomeRev?_eq_findSome?_reverse] at e
  obtain ⟨⟨k', v'⟩, m, hv⟩ := List.exists_of_findSome?_eq_some e
  split at hv
  · cases hv; exact h _ (List.mem_reverse.mp m)
  · cases hv

theorem atCube_partial {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s)
    (cube : Nat) {point : List Val} (hp : ListBound point s) : PartialReplay s (P.atCube cube point) SharedBound := by
  unfold Placements.atCube
  dsimp only
  refine (option_partial hs _).next fun groups b hb sb found => ?_
  refine (PartialReplay.listMap groups hb (P := fun (h : Vector Val 2) b => ∀ v ∈ h.toList, ValBound v b)
    (fun h e v m => (h v m).lift e) fun group mg c hc bc => ?_).next fun highs c hc bc hhighs => ?_
  · have hgroup := hP.groups groups (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? found)) group mg
    refine (option_partial hc _).next fun above d hd cd aboveFound => ?_
    refine (PartialReplay.listMap _ hd (P := ValBound) (fun h e => h.lift e) fun k _ e he de => ?_).next
      fun masked e he de hmasked => ?_
    · split
      · exact (Replay.pure he (constant_bound _ _)).partial
      · refine (option_partial he _).next fun a f hf ef aFound => ?_
        refine (option_partial hf _).next fun q g hg fg qFound => ?_
        exact (mul_replay hg a q (valBound_grow (hP.above _ _ aboveFound a (List.mem_of_getElem? aFound))
          (by omega)) (valBound_grow (hp q (List.mem_of_getElem? qFound)) (by omega))).partial
    · refine PartialReplay.vectorMapM group.high (PartialReplay.listMap _ he (P := ValBound) (fun h e => h.lift e)
        fun bits mb f hf ef => ?_)
      split
      · exact (Replay.pure hf (constant_bound _ _)).partial
      · obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mb)
        exact stackedWeight_partial hf (fun v m => valBound_grow (hgroup ⟨i, hi⟩ v (List.mem_of_mem_take m))
          (by omega)) (zeros_bound _ _) (listBound_grow hmasked (by omega))
  split
  all_goals
    first
    | refine (Replay.pure hc (P := fun (_ : List Place) _ => True) trivial).partial.next fun places d hd cd _ => ?_
    | refine PartialReplay.next (P := fun _ _ => True) (by
        rw [map_eq_pure_bind]
        exact (option_partial hc _).bind fun _ d hd _ _ => (Replay.pure hd trivial).partial) fun places d hd cd _ => ?_
    refine (PartialReplay.listMap _ hd (P := fun (p : Source × List Val) b => ListBound p.2 b)
      (fun h e => h.lift e) fun ⟨source, width⟩ _ e he de => ?_).next fun windows e he de hw => ?_
    · exact (Replay.pure he ⟨listBound_grow hp (by omega), fun h m v n => valBound_grow (hhighs h m v n) (by omega),
        fun _ _ e => ofList_value (P := fun ws => ListBound ws _) hw e⟩).partial
    · refine (option_partial he _).next fun kappa f hf ef kappaFound => ?_
      have hkappa := (hP.kappas _ _ kappaFound).1
      refine (PartialReplay.listMap _ hf (P := ValBound) (fun h e => h.lift e) fun m _ g hg fg => ?_).next
        fun shifted g hg fg hshift => (Replay.pure hg hshift).partial
      refine (PartialReplay.listMap _ hg (P := ValBound) (fun h e => h.lift e) fun k _ h hh gh =>
        option_holds hh _ fun q found => valBound_grow (hp q (List.mem_of_getElem? found)) (by omega)).next
          fun xs h hh gh hxs => ?_
      exact select_partial hh (fun x mx => valBound_grow (hkappa x mx) (by omega)) hxs

/-- The weight of a grouped place from its candidate weights and the window coordinates of its kappa. -/
private theorem grouped_replay {s : Builder} (hs : Allocated s) {window ws : List Val} {carry : Val}
    {highs : Vector Val 2} (hwindow : ListBound window s) (hcarry : ValBound carry s)
    (hhighs : ∀ v ∈ highs.toList, ValBound v s) (hws : ListBound ws s) :
    Replay s (do
      let within ← (window.zip ws).foldlM (fun within (bit, x) => do
        within.mul (← (← (Val.constant 1).add bit).add x)) (Val.constant 1)
      (← mux carry highs[1] highs[0]).mul within) ValBound := by
  refine (Replay.listFold _ _ (P := ValBound) hs (constant_bound _ _) ?_).next fun within d hd cd hwithin => ?_
  · rintro ⟨bit, x⟩ m d hd cd acc hacc
    have ⟨mb, mx⟩ := List.of_mem_zip m
    refine (add_replay hd _ _ (constant_bound _ _) (valBound_grow (hwindow bit mb) cd)).next
      fun a e he de h₁ => ?_
    refine (add_replay he _ _ h₁ (valBound_grow (hws x mx) (by omega))).next fun a' f hf ef h₂ => ?_
    exact mul_replay hf _ _ (valBound_grow hacc (by omega)) h₂
  · have entry (c : Fin 2) : ValBound highs[c] d :=
      valBound_grow (hhighs _ (Vector.mem_toList_iff.mpr (Vector.getElem_mem _))) cd
    refine (mux_replay hd (valBound_grow hcarry cd) (entry 1) (entry 0)).next fun mx e he de hmx => ?_
    exact mul_replay he _ _ hmx (valBound_grow hwithin de)

theorem weight_partial {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s)
    {place : Place} (hplace : PlaceBound place s) {shared : At} (hshared : SharedBound shared s) :
    PartialReplay s (P.weight place shared) ValBound := by
  unfold Placements.weight
  cases place with
  | fixed bits kappa =>
    dsimp only
    refine (option_partial hs _).next fun above b hb sb found => ?_
    refine (masked_replay hb above shared.point (listBound_grow (hP.above _ _ found) sb)
      (listBound_grow hshared.1 sb)).partial.next fun m c hc bc hm => ?_
    exact stackedWeight_partial hc (listBound_grow hplace (by omega)) (zeros_bound _ _) hm.2
  | grouped group kappa window carry =>
    dsimp only
    refine (option_partial hs _).next fun highs b hb sb found => ?_
    have hhighs := hshared.2.1 highs (List.mem_of_getElem? found)
    refine (option_partial hb _).next fun ws c hc bc wsFound => ?_
    have hws := hshared.2.2 kappa ws wsFound
    exact (grouped_replay hc (listBound_grow hplace.1 (by omega)) (valBound_grow hplace.2 (by omega))
      (fun v m => valBound_grow (hhighs v m) (by omega)) (listBound_grow hws (by omega))).partial

/-- The lookups of `atCube` succeed at a point of `n` coordinates. The cube is one of the three. Each group of the
cube has a window above its kappa that covers the point past the width of the group, and each nonempty candidate of
the group has a bit for each coordinate. Each kappa of a grouped place of the cube has a one-hot, and a nonempty window
of the place needs a nonempty one-hot whose top keeps the window in the point. -/
structure CubeFits (P : Placements) (cube n : Nat) : Prop where
  index : cube < 3
  groups : ∀ group : Group, group ∈ P.groups[cube]?.getD [] → ∃ above, P.aboveWindow[group.kappa]? = some above ∧
    n ≤ above.length + group.width ∧ ∀ c : Fin 2, group.high[c] ≠ [] → n ≤ group.high[c].length
  kappas : ∀ g kappa window carry, Place.grouped g kappa window carry ∈ cubePlaces P cube → ∃ k,
    P.kappas[kappa]? = some k ∧ (window ≠ [] → k.oneHot.entries ≠ [] ∧ k.oneHot.high + window.length ≤ n)

/-- The lookups of `weight` succeed for a place of cube `cube` at a point of `n` coordinates. A fixed place has a bit
for each coordinate and a window above its kappa that covers the point. A grouped place is a place of the cube in one
of its groups. -/
def PlaceFits (P : Placements) (cube n : Nat) (place : Place) : Prop :=
  match place with
  | .fixed bits kappa => bits.length = n ∧ ∃ above, P.aboveWindow[kappa]? = some above ∧ n ≤ above.length
  | .grouped g _ _ _ => g < (P.groups[cube]?.getD []).length ∧ place ∈ cubePlaces P cube

/-- What the places of cube `cube` share at a point of `n` coordinates has the point, the candidate weights of each
group and the windows of each kappa of a grouped place of the cube. -/
structure SharedFits (P : Placements) (cube n : Nat) (shared : At) : Prop where
  point : shared.point.length = n
  highs : shared.highs.length = (P.groups[cube]?.getD []).length
  windows : ∀ g kappa window carry, Place.grouped g kappa window carry ∈ cubePlaces P cube →
    ∃ ws, shared.windows[kappa]? = some ws

/-- Each width of a fold of the widths of the places is an old width or at most the window of a grouped place. -/
private theorem widths_source {step : Std.TreeMap Source Nat → Place → Std.TreeMap Source Nat}
    (grouped : ∀ widths g kappa window carry, step widths (.grouped g kappa window carry) =
      widths.insert kappa (max (widths.getD kappa 0) window.length))
    (fixed : ∀ widths bits kappa, step widths (.fixed bits kappa) = widths) :
    ∀ (places : List Place) (widths : Std.TreeMap Source Nat) (kappa : Source) (width : Nat),
      (places.foldl step widths)[kappa]? = some width → (∃ old, widths[kappa]? = some old ∧ width ≤ old) ∨
        ∃ g window carry, Place.grouped g kappa window carry ∈ places ∧ width ≤ window.length
  | [], _, _, width, found => .inl ⟨width, found, le_rfl⟩
  | place :: places, widths, kappa, width, found => by
    rcases widths_source grouped fixed places _ kappa width found with
      ⟨old, before, le⟩ | ⟨g, window, carry, member, le⟩
    · cases place with
      | fixed bits k => rw [fixed] at before; exact .inl ⟨old, before, le⟩
      | grouped g k window carry =>
        rw [grouped, Std.TreeMap.getElem?_insert] at before
        split at before
        · rename_i same
          have e : k = kappa := Std.LawfulEqCmp.compare_eq_iff_eq.mp same
          subst e
          cases before
          rw [Std.TreeMap.getD_eq_getD_getElem?] at le
          cases h : widths[k]? with
          | none => exact .inr ⟨g, window, carry, List.mem_cons_self, by simpa [h] using le⟩
          | some v =>
            rw [h, Option.getD_some] at le
            exact (le_max_iff.mp le).elim (fun l => .inl ⟨v, rfl, l⟩)
              fun l => .inr ⟨g, window, carry, List.mem_cons_self, l⟩
        · exact .inl ⟨old, before, le⟩
    · exact .inr ⟨g, window, carry, List.mem_cons_of_mem _ member, le⟩

/-- What the places of a cube share at a bounded point of a fitting length runs and is bounded. -/
theorem atCube_replay {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s) {cube : Nat}
    {point : List Val} (fits : CubeFits P cube point.length) (hp : ListBound point s) :
    Replay s (P.atCube cube point) (fun shared b => SharedBound shared b ∧ SharedFits P cube point.length shared) := by
  unfold Placements.atCube
  dsimp only
  have groupsFound : P.groups[cube]? = some (P.groups[cube]?.getD []) := by simp [fits.index]
  refine (option_replay hs groupsFound (P := fun g _ => g = P.groups[cube]?.getD []) rfl).next
    fun groups b hb sb e => ?_
  subst e
  refine (Replay.forall₂ _ (fun _ _ => True) (fun (h : Vector Val 2) b => ∀ v ∈ h.toList, ValBound v b)
    (fun h g v m => valBound_grow (h v m) g) _ hb fun group mg c hc bc => ?_).next
    fun highs c hc bc ⟨highsRel, hhighs⟩ => ?_
  · obtain ⟨above, aboveFound, aboveFits, highFits⟩ := fits.groups group mg
    have hgroup := hP.groups _ (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? groupsFound)) group mg
    have habove := hP.above _ _ aboveFound
    refine (option_replay hc aboveFound (P := fun a _ => a = above) rfl).next fun a d hd cd e => ?_
    subst a
    refine (Replay.forall₂ _ (fun _ _ => True) ValBound (fun h g => valBound_grow h g) _ hd
      fun k mk e he de => ?_).next fun masked e he de ⟨maskedRel, hmasked⟩ => ?_
    · have inside := List.mem_range.mp mk
      split
      · exact Replay.pure he ⟨trivial, constant_bound _ _⟩
      · refine (option_replay he (List.getElem?_eq_getElem (show k - group.width < above.length by omega))
          (P := fun a _ => a ∈ above) (List.getElem_mem _)).next fun a f hf ef ma => ?_
        refine (option_replay hf (List.getElem?_eq_getElem inside) (P := fun q _ => q ∈ point)
          (List.getElem_mem _)).next fun q g hg fg mq => ?_
        exact (mul_replay hg a q (valBound_grow (habove a ma) (by omega)) (valBound_grow (hp q mq) (by omega))).imp
          fun _ _ _ _ h => ⟨trivial, h⟩
    · have length := maskedRel.length_eq
      simp only [List.length_range] at length
      refine (Replay.vectorMapM group.high (Replay.forall₂ _ (fun _ _ => True) ValBound
        (fun h g => valBound_grow h g) _ he fun bits mb f hf ef => ?_)).imp fun _ _ _ _ h => ⟨trivial, h.2⟩
      obtain ⟨i, hi, rfl⟩ := Vector.mem_iff_getElem.mp (Vector.mem_toList_iff.mp mb)
      split
      · exact Replay.pure hf ⟨trivial, constant_bound _ _⟩
      · rename_i nonempty
        have covers := highFits ⟨i, hi⟩ (by simpa using nonempty)
        exact (stackedWeight_replay hf (fun v m => valBound_grow (hgroup ⟨i, hi⟩ v (List.mem_of_mem_take m))
          (by omega)) (zeros_bound _ _) (listBound_grow hmasked (by omega))
          ⟨by simp at covers ⊢; omega, by simp [length]⟩).imp fun _ _ _ _ h => ⟨trivial, h⟩
  rw [show ∀ (a b : Build (List Place)) (jp : List Place → Build At),
      (if cube = 0 then a >>= jp else b >>= jp) = (if cube = 0 then a else b) >>= jp from
        fun a b jp => by split <;> rfl]
  have placesReplay : Replay c (if cube = 0 then pure P.columns.reduceOption
      else (fun x => x.toList.flatten) <$> liftM P.sides[cube]?) (fun places _ => places = cubePlaces P cube) := by
    split
    · rename_i zero
      exact Replay.pure hc (by simp [cubePlaces, zero])
    · rename_i nonzero
      have sidesFound : P.sides[cube]? = some (P.sides[cube]'fits.index) := by simp [fits.index]
      rw [map_eq_pure_bind]
      exact (option_replay hc sidesFound (P := fun x _ => x = P.sides[cube]'fits.index) rfl).next fun x d hd _ e =>
        Replay.pure hd (by simp [cubePlaces, nonzero, sidesFound, e])
  refine placesReplay.next fun places d hd cd e => ?_
  subst e
  refine (Replay.forall₂ _ (fun (x : Source × Nat) (out : Source × List Val) => out.1 = x.1 ∧ True)
    (fun out b => ListBound out.2 b) (fun h g => listBound_grow h g) _ hd fun x mx e he de => ?_).next
    fun windows e he de ⟨rel, hw⟩ => ?_
  · obtain ⟨source, width⟩ := x
    obtain ⟨g, window, carry, member, le⟩ : ∃ g window carry,
        Place.grouped g source window carry ∈ cubePlaces P cube ∧ width ≤ window.length := by
      rcases widths_source (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) _ _ _ _
        (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mx) with ⟨_, empty, _⟩ | found
      · simp at empty
      · exact found
    obtain ⟨kappa, kappaFound, kappaFits⟩ := fits.kappas g source window carry member
    have hkappa := (hP.kappas _ _ kappaFound).1
    refine (option_replay he kappaFound (P := fun k _ => k = kappa) rfl).next fun k f hf ef e => ?_
    subst k
    refine (Replay.forall₂ _ (fun _ _ => True) ValBound (fun h g => valBound_grow h g) _ hf
      fun m mm g hg fg => ?_).next fun shifted g hg fg ⟨_, hshift⟩ => Replay.pure hg ⟨⟨rfl, trivial⟩, hshift⟩
    have within := List.mem_range.mp mm
    obtain ⟨nonempty, top⟩ := kappaFits (by intro e; simp [e] at le; omega)
    have entries := List.length_pos_of_ne_nil nonempty
    refine (Replay.forall₂ _ (fun _ _ => True) ValBound (fun h g => valBound_grow h g) _ hg
      fun k mk h hh gh => ?_).next fun values h hh gh ⟨valuesRel, hvalues⟩ => ?_
    · have := List.mem_range'_1.mp mk
      exact option_replay hh (List.getElem?_eq_getElem (show k + m < point.length by omega))
        ⟨trivial, valBound_grow (hp _ (List.getElem_mem _)) (by omega)⟩
    · have count : values.length = kappa.oneHot.entries.length := by
        rw [← valuesRel.length_eq, List.length_range']
        unfold OneHot.high
        omega
      exact (select_replay hh _ values (fun x mx => valBound_grow (hkappa x mx) (by omega)) hvalues count
        fun e => by simp [e] at count; omega).imp fun _ _ _ _ h => ⟨trivial, h⟩
  · exact Replay.pure he ⟨⟨listBound_grow hp (by omega), fun h m v n => valBound_grow (hhighs h m v n) (by omega),
      fun _ _ e => ofList_value (P := fun ws => ListBound ws _) hw e⟩, rfl, highsRel.length_eq.symm,
      fun g kappa window carry member => by
        obtain ⟨_, shifted, _, _, found⟩ := windows_found (fun _ _ _ _ _ => rfl) (fun _ _ _ => rfl) rel member
        exact ⟨shifted, found⟩⟩

/-- The weight of a bounded place of fitting lookups at what its cube shares runs and is bounded. -/
theorem weight_replay {P : Placements} {s : Builder} (hs : Allocated s) (hP : PlacementsBound P s) {cube n : Nat}
    {place : Place} (hplace : PlaceBound place s) (placeFits : PlaceFits P cube n place) {shared : At}
    (hshared : SharedBound shared s) (sharedFits : SharedFits P cube n shared) :
    Replay s (P.weight place shared) ValBound := by
  unfold Placements.weight
  cases place with
  | fixed bits kappa =>
    obtain ⟨length, above, found, covers⟩ := placeFits
    dsimp only
    refine (option_replay hs found (P := fun a _ => a = above) rfl).next fun a b hb sb e => ?_
    subst a
    refine (masked_replay hb above shared.point (listBound_grow (hP.above _ _ found) sb)
      (listBound_grow hshared.1 sb)).next fun m c hc bc hm => ?_
    exact stackedWeight_replay hc (listBound_grow hplace (by omega)) (zeros_bound _ _) hm.2
      ⟨by simp [length, sharedFits.point], by simp [hm.1, sharedFits.point]; omega⟩
  | grouped group kappa window carry =>
    obtain ⟨index, member⟩ := placeFits
    obtain ⟨ws, wsFound⟩ := sharedFits.windows _ _ _ _ member
    have highsFound : shared.highs[group]? = some (shared.highs[group]'(by rw [sharedFits.highs]; exact index)) :=
      List.getElem?_eq_getElem _
    dsimp only
    refine (option_replay hs highsFound (P := fun h _ => h ∈ shared.highs) (List.getElem_mem _)).next
      fun highs b hb sb mh => ?_
    refine (option_replay hb wsFound (P := fun w _ => w = ws) rfl).next fun w c hc bc e => ?_
    subst w
    exact grouped_replay hc (listBound_grow hplace.1 (by omega)) (valBound_grow hplace.2 (by omega))
      (fun v m => valBound_grow (hshared.2.1 _ mh v m) (by omega)) (listBound_grow (hshared.2.2 _ _ wsFound) (by omega))

end VerifierCircuit.Proof
