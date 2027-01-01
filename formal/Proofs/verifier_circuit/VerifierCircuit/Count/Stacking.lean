module

import VerifierCircuit.Count.Whir

public import VerifierCircuit.Count.Library
public import Spec.VerifierCircuit.Universal.Counts
public import Batteries.Data.List.Basic
import VerifierCircuit.Proof.FinishHeight
import Batteries.Control.Lemmas
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.SplitBy

/-!
# The sizes that the stacking adds

The graded lemmas of the row counts, the kappas and their order, the stacking of the columns and of the bus blocks,
and the reading of the announced sizes. A run of an action on the order of the kappas keeps its table of kappas.
-/

@[expose] public section

namespace VerifierCircuit.Count

open Spec LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

attribute [local instance] lexOrd

/-- The count of the runs of equal elements of a list. -/
def runs {α : Type} [BEq α] (l : List α) : Nat := (l.splitBy (· == ·)).length

/-- The count of the runs of blocks of one kappa. -/
def blockRuns (blocks : List Block) : Nat := runs (blocks.map (·.kappa))

section Runs

variable {α : Type} [BEq α] [LawfulBEq α]

/-- The count of the places after `a` where a list changes its element. -/
def breaks (a : α) : List α → Nat
  | [] => 0
  | b :: l => (if a == b then 0 else 1) + breaks b l

omit [LawfulBEq α] in
private theorem splitBy_loop_length : ∀ (l : List α) (a : α) (g : List α) (gs : List (List α)),
    (List.splitBy.loop (· == ·) l a g gs).length = gs.length + 1 + breaks a l
  | [], a, g, gs => by simp [List.splitBy.loop, breaks]
  | b :: l, a, g, gs => by
    simp only [List.splitBy.loop, breaks]
    split <;> rename_i h
    · simp [splitBy_loop_length, h]
    · simp [splitBy_loop_length, h]; omega

omit [LawfulBEq α] in
theorem runs_cons (a : α) (l : List α) : runs (a :: l) = 1 + breaks a l := by
  simp only [runs, List.splitBy, splitBy_loop_length, List.length_nil]

/-- A list that starts at `b` changes its element after `a` at most once more. -/
theorem breaks_le (a b : α) : ∀ l : List α, breaks a l ≤ (if a == b then 0 else 1) + breaks b l
  | [] => Nat.zero_le _
  | c :: l => by
    have step : (if a == c then 0 else 1) ≤ (if a == b then 0 else 1) + (if b == c then 0 else 1) := by
      by_cases hab : a = b
      · subst hab; simp
      · by_cases hbc : b = c
        · subst hbc; simp
        · simp only [beq_iff_eq, hab, hbc, ↓reduceIte]; split <;> omega
    simp only [breaks]; omega

theorem breaks_le_of_sublist {l₁ l₂ : List α} (h : l₁.Sublist l₂) : ∀ a, breaks a l₁ ≤ breaks a l₂ := by
  induction h with
  | slnil => exact fun _ ↦ Nat.le_refl _
  | cons b _ ih => exact fun a ↦ (breaks_le a b _).trans (by simp only [breaks]; have := ih b; omega)
  | cons_cons b _ ih => exact fun a ↦ by simp only [breaks]; have := ih b; omega

theorem runs_le_of_sublist {l₁ l₂ : List α} (h : l₁.Sublist l₂) : runs l₁ ≤ runs l₂ := by
  induction h with
  | slnil => exact Nat.le_refl _
  | @cons l₁ l₂ b _ ih =>
    refine ih.trans ?_
    cases l₂ with
    | nil => rw [runs_cons]; simp [runs, List.splitBy]
    | cons c l => simp only [runs_cons, breaks]; omega
  | cons_cons b h _ => rw [runs_cons, runs_cons]; exact Nat.add_le_add_left (breaks_le_of_sublist h b) 1

theorem runs_map_le {β : Type} [BEq β] [LawfulBEq β] (f : α → β) (l : List α) : runs (l.map f) ≤ runs l := by
  have step : ∀ (a : α) (l : List α), breaks (f a) (l.map f) ≤ breaks a l := by
    intro a l
    induction l generalizing a with
    | nil => exact Nat.le_refl _
    | cons b l ih =>
      simp only [List.map_cons, breaks]
      have := ih b
      by_cases hab : a = b
      · subst hab; simp only [beq_self_eq_true, ↓reduceIte]; omega
      · simp only [beq_iff_eq, hab, ↓reduceIte]; split <;> omega
  cases l with
  | nil => exact Nat.le_refl _
  | cons a l => rw [List.map_cons, runs_cons, runs_cons]; exact Nat.add_le_add_left (step a l) 1

end Runs

/-- A one-hot with at most 32 entries and a value not below its least value. -/
def OneHotBounded (o : OneHot) : Prop := o.entries.length ≤ 32 ∧ o.low ≤ o.value

/-- The one-hot of each kappa of a table is bounded. -/
def KappasBounded (kappas : Std.TreeMap Source Kappa) : Prop :=
  ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa → OneHotBounded kappa.oneHot

/-- The least value of each kappa of a table is at most 40. -/
def KappasLow (kappas : Std.TreeMap Source Kappa) : Prop :=
  ∀ (source : Source) (kappa : Kappa), kappas[source]? = some kappa → kappa.oneHot.low ≤ 40

/-- Actions on a state that keep an invariant of the state. -/
@[instance_reducible] def stateCounted {σ : Type} (Inv : σ → Prop) : Counted (StateT σ Build) where
  costs f n P := ∀ s, Inv s → costs (f.run s) n fun r ↦ Inv r.2 ∧ P r.1
  pure h s hs := by rw [StateT.run_pure]; exact Counted.pure (m := Build) ⟨hs, h⟩
  bind hf hg s hs := by
    rw [StateT.run_bind]; exact Counted.bind (hf s hs) fun r hr ↦ hg r.1 hr.2 r.2 hr.1
  mono h hn hq s hs := Counted.mono (h s hs) hn fun r hr ↦ ⟨hr.1, hq r.1 hr.2⟩

/-- Actions on the order of the kappas keep its bounded table of kappas. -/
instance : Counted (StateT Order Build) where
  costs f n P := ∀ o : Order, KappasBounded o.kappas → costs (f.run o) n fun r ↦ r.2.kappas = o.kappas ∧ P r.1
  pure h (o : Order) _ := by rw [StateT.run_pure]; exact Counted.pure (m := Build) ⟨rfl, h⟩
  bind hf hg (o : Order) ho := by
    rw [StateT.run_bind]
    exact Counted.bind (hf o ho) fun r hr ↦ Counted.mono (hg r.1 hr.2 r.2 (by rw [hr.1]; exact ho))
      (Sizes.le_refl _)
      fun q hq ↦ ⟨hq.1.trans hr.1, hq.2⟩
  mono h hn hq (o : Order) ho := Counted.mono (h o ho) hn fun r hr ↦ ⟨hr.1, hq r.1 hr.2⟩

/-- Each value of a table built from a list has a fact that each value of the list has. -/
theorem ofList_values {β : Type} {Q : β → Prop} (l : List (Source × β)) (h : ∀ x ∈ l, Q x.2) :
    ∀ (source : Source) (value : β), (Std.TreeMap.ofList l compare)[source]? = some value → Q value := by
  have step : ∀ (l : List (Source × β)) (t : Std.TreeMap Source β compare), (∀ x ∈ l, Q x.2) →
      (∀ (source : Source) (value : β), t[source]? = some value → Q value) →
      ∀ (source : Source) (value : β), (t.insertMany l)[source]? = some value → Q value := by
    intro l
    induction l with
    | nil => intro t _ ht; simpa [Std.TreeMap.insertMany_nil] using ht
    | cons x l ih =>
      intro t hl ht
      rw [Std.TreeMap.insertMany_cons]
      refine ih _ (fun y hy ↦ hl y (by simp [hy])) fun source value hv ↦ ?_
      rw [Std.TreeMap.getElem?_insert] at hv
      split at hv
      · cases hv; exact hl x (by simp)
      · exact ht source value hv
  rw [Std.TreeMap.ofList_eq_insertMany_empty]
  exact step l ∅ h (by simp)

/-- The result of an optional value is that value. -/
theorem option_facts {α : Type} (o : Option α) : costs (liftM o : Build α) 0 fun x ↦ o = some x := by
  intro s x t hs run
  cases o <;> simp [liftM, monadLift, MonadLift.monadLift] at run
  obtain ⟨rfl, rfl⟩ := run
  exact ⟨by sizes_le, hs, rfl⟩

theorem order_lift {α : Type} {f : Build α} {n : Sizes} {P : α → Prop} (h : costs f n P) :
    costs (liftM f : StateT Order Build α) n P := by
  intro s hs
  show costs ((StateT.lift f : StateT Order Build α).run s) n _
  rw [StateT.run_lift]
  exact costs_le (Counted.bind h fun x hx ↦ Counted.pure (m := Build)
    (P := fun y : α × Order ↦ y.2.kappas = s.kappas ∧ P y.1) ⟨rfl, hx⟩) (by sizes_le)

theorem order_get : costs (get : StateT Order Build Order) 0 fun o ↦ KappasBounded o.kappas := by
  intro o ho s x b hs run; cases run; exact ⟨by sizes_le, hs, rfl, ho⟩

theorem order_modify {f : Order → Order} (h : ∀ o, (f o).kappas = o.kappas) :
    Costs (modify f : StateT Order Build PUnit) 0 := by
  intro o ho s x b hs run; cases run; exact ⟨by sizes_le, hs, h o, trivial⟩

/-! ## One-hots, bits and powers -/

theorem oneHot_new_facts (low high value : Nat) :
    costs (OneHot.new low high value) (2 ^ log2Ceil (high - low + 1) • ⟨10, 0, 0⟩)
      fun o ↦ o.low = low ∧ o.value = value ∧ low ≤ value ∧ value ≤ high ∧ o.high = high ∧
        o.entries.length = high - low + 1 := by
  unfold OneHot.new
  have := Nat.lt_two_pow_self (n := log2Ceil (high - low + 1))
  have fits := (Proof.log2Ceil_le (high - low + 1) _).mp (Nat.le_refl _)
  refine costs_le (Counted.bind (guard_costs _) fun _ hg ↦ costs_bind (guard_costs _) fun _ ↦
    Counted.bind (booleans_costs _ (k := log2Ceil (high - low + 1)) (by simp)) fun bits hbits ↦
    Counted.bind (eqKernel_costs bits (k := log2Ceil (high - low + 1)) (by simpa using Nat.le_of_eq hbits))
      fun entries he ↦ costs_bind (costs_forIn_le (n := ⟨1, 0, 0⟩) (k := 2 ^ log2Ceil (high - low + 1)) _ _ ?_
      fun _ _ _ ↦ by count_auto) fun _ ↦ Counted.pure ?_) (by sizes_le)
  · simp only [List.length_drop, he, hbits, List.length_map, List.length_range]; omega
  · have hlength : (entries.take (high - low + 1)).length = high - low + 1 := by
      simp only [List.length_take, he, hbits, List.length_map, List.length_range]; omega
    exact ⟨rfl, rfl, hg.2.1, hg.2.2, by simp only [OneHot.high, hlength]; omega, hlength⟩

/-- A one-hot size up to 30 costs at most 320 gates and has at most 32 entries. -/
theorem oneHot_new_small (low high value : Nat) (h : high ≤ 30) :
    costs (OneHot.new low high value) ⟨320, 0, 0⟩
      fun o ↦ o.low = low ∧ o.value = value ∧ low ≤ value ∧ value ≤ high ∧ o.high = high ∧
        o.entries.length ≤ 32 := by
  have width : log2Ceil (high - low + 1) ≤ 5 := (Proof.log2Ceil_le _ _).mpr (by omega)
  have := Nat.pow_le_pow_right (n := 2) (by omega) width
  exact costs_le (Counted.mono (oneHot_new_facts low high value) (Sizes.le_refl _) fun o h ↦
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, by omega⟩) (by sizes_le)

theorem hints_costs (value start stop : Nat) :
    costs (hints value start stop) (((stop - start + 2) / 3) • ⟨5, 0, 0⟩)
      fun bits ↦ value < 2 ^ stop ∧ bits.length = start + (stop - start) := by
  unfold hints
  exact costs_le (Counted.bind (guard_costs _) fun _ hg ↦ Counted.bind (booleans_costs _ (k := stop - start)
    (by simp)) fun bits h ↦ Counted.pure ⟨hg.1, by simp [h]⟩) (by sizes_le)

theorem powerOf_costs (bits : List Val) {k : Nat} (hk : bits.length ≤ k) : Costs (powerOf bits) (k • ⟨7, 0, 0⟩) := by
  unfold powerOf; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| (with_reducible apply powerOf_costs) <;> length_le)

theorem power_costs (kappa : OneHot) (count : Nat) : Costs (power kappa count) (kappa.entries.length • ⟨5, 0, 0⟩) := by
  unfold power; count_auto
macro_rules | `(tactic| count_lemma) => `(tactic| with_reducible apply power_costs)

theorem exponentBits_costs (power : Val) (exponent start stop : Nat) (hstart : start ≤ stop) :
    costs (exponentBits power exponent start stop) (stop • ⟨9, 0, 0⟩ + ⟨5, 0, 0⟩)
      fun bits ↦ bits.length = stop ∧ exponent < 2 ^ stop := by
  unfold exponentBits
  refine costs_le (n := 0 + (stop • ⟨9, 0, 0⟩ + ⟨5, 0, 0⟩)) (costs_bind (val_value_costs power) fun _ ↦ ?_)
    (by sizes_le)
  split
  · exact costs_le (n := 0 + (0 + 0)) (costs_bind (val_value_costs power) fun _ ↦
      Counted.bind (guard_costs _) fun _ hg ↦ Counted.pure ⟨by simp, hg.1⟩) (by sizes_le)
  · exact costs_le (n := ((stop - start + 2) / 3) • ⟨5, 0, 0⟩ + (stop • ⟨7, 0, 0⟩ + (⟨1, 0, 0⟩ + 0)))
      (Counted.bind (hints_costs exponent start stop) fun bits hb ↦
      costs_bind (powerOf_costs bits (k := stop) (by omega)) fun _ ↦ costs_bind (assertEq_costs _ _) fun _ ↦
      Counted.pure (x := bits) (P := fun bits ↦ bits.length = stop ∧ exponent < 2 ^ stop) ⟨by omega, hb.1⟩)
      (by sizes_le)

/-! ## Row counts -/

theorem rowCount_costs (count : Val) (height : OneHot) (floor : Nat) (hentries : height.entries.length ≤ 32)
    (hhigh : height.high ≤ 31) : Costs (Universal.rowCount count height floor) ⟨2000, 0, 0⟩ := by
  unfold Universal.rowCount
  refine costs_le (costs_bind (val_value_costs count) fun _ ↦ Counted.bind (booleans_costs _
    (k := height.high + 1) (by simp)) fun bits hbits ↦ costs_bind (oneHot_mask_costs height) fun _ ↦
    costs_bind (costs_forIn_le (n := ⟨6, 0, 0⟩) (k := height.high) _ _ ?_ fun _ _ _ ↦ by count_auto) fun _ ↦
    (?_ : Costs _ ⟨1400, 0, 0⟩)) ?_
  · simp only [List.length_zip, List.length_drop, hbits, List.length_map, List.length_range]; omega
  · have hk : (bits.take height.high).length ≤ 32 := by simp only [List.length_take]; omega
    have hk' : (bits.take (height.high - 1)).length ≤ 32 := by simp only [List.length_take]; omega
    count_auto
  · sizes_le

/-! ## Kappas and their order -/

/-- An offset of a source of a kappa is at most 6, or at most 40 on the constant source. -/
def SourceLow (source : Source) : Prop := (source.1 = 0 ∧ source.2 ≤ 40) ∨ source.2 ≤ 6

theorem order_new_costs (memory : OneHot) (heights : List OneHot) (sources : Std.TreeSet Source) {n : Nat}
    (hn : sources.toList.length ≤ n) (hsources : ∀ x ∈ sources.toList, SourceLow x)
    (hmemory : OneHotBounded memory ∧ memory.low ≤ 30) (hheights : ∀ h ∈ heights, OneHotBounded h ∧ h.low ≤ 30) :
    costs (Order.new memory heights sources) (n • ⟨202, 0, 0⟩)
      fun o ↦ KappasBounded o.kappas ∧ KappasLow o.kappas ∧ o.kappas.toList.length ≤ n := by
  unfold Order.new
  have kappa (source : Source) (hsource : SourceLow source) : costs (match source with
      | (source, offset) => do
        if source = 0 then return ← OneHot.new offset offset offset
        let size ← if source = 1 then pure memory else liftM heights[source - 2]?
        return { size with low := size.low + offset, value := size.value + offset } : Build OneHot)
      ⟨10, 0, 0⟩ fun o ↦ OneHotBounded o ∧ o.low ≤ 40 := by
    obtain ⟨source, offset⟩ := source
    simp only [SourceLow] at hsource
    dsimp only
    split
    · have : log2Ceil (offset - offset + 1) = 0 := by rw [Nat.sub_self]; rfl
      refine costs_le (Counted.mono (oneHot_new_facts _ _ _) (Sizes.le_refl _) fun o h ↦ ?_)
        (by rw [this]; sizes_le)
      exact ⟨⟨by omega, by omega⟩, by omega⟩
    · split
      · exact costs_le (Counted.bind (Counted.pure (P := fun m ↦ OneHotBounded m ∧ m.low ≤ 30) hmemory) fun _ h ↦
          Counted.pure ⟨⟨h.1.1, Nat.add_le_add_right h.1.2 offset⟩, by simp only; omega⟩) (by sizes_le)
      · exact costs_le (Counted.bind (option_facts _) fun (size : OneHot) hs ↦
          have h := hheights size (List.mem_of_getElem? hs)
          Counted.pure ⟨⟨h.1.1, Nat.add_le_add_right h.1.2 offset⟩, by simp only; omega⟩) (by sizes_le)
  refine costs_le (Counted.bind (costs_mapM (n := ⟨202, 0, 0⟩)
    (Q := fun x : Source × Kappa ↦ OneHotBounded x.2.oneHot ∧ x.2.oneHot.low ≤ 40) _ fun source hs ↦ ?_)
    fun kappas hk ↦ Counted.pure ⟨ofList_values (Q := fun k : Kappa ↦ OneHotBounded k.oneHot) kappas
      (fun x hx ↦ (hk.2 x hx).1), ofList_values (Q := fun k : Kappa ↦ k.oneHot.low ≤ 40) kappas
      (fun x hx ↦ (hk.2 x hx).2), ?_⟩) (Sizes.smul_le_smul_right _ (by omega))
  · exact costs_le (n := ⟨10, 0, 0⟩ + (⟨32, 0, 0⟩ + (⟨160, 0, 0⟩ + 0)))
      (Counted.bind (kappa source (hsources source hs)) fun o ho ↦
      costs_bind (costs_le (oneHot_mask_costs o) (by have := ho.1.1; sizes_le)) fun _ ↦
      costs_bind (costs_le (power_costs o 1) (by have := ho.1.1; sizes_le)) fun _ ↦ Counted.pure ho) (by sizes_le)
  · simp only [Std.TreeMap.length_toList]
    exact (Std.TreeMap.size_ofList_le).trans (by omega)

/-- A tree set of a list has at most the distinct elements of the list, each of them an element of the list. -/
theorem treeSet_ofList (L : List Source) :
    (Std.TreeSet.ofList L compare).toList.length ≤ L.eraseDups.length ∧
      ∀ x ∈ (Std.TreeSet.ofList L compare).toList, x ∈ L := by
  have mem : ∀ x ∈ (Std.TreeSet.ofList L compare).toList, x ∈ L := fun x hx ↦ by
    have := Std.TreeSet.mem_toList.mp hx
    simpa [Std.TreeSet.mem_ofList] using this
  have nodup : (Std.TreeSet.ofList L compare).toList.Nodup :=
    Std.TreeSet.distinct_toList.imp fun h e ↦ h (by rw [e]; exact Std.ReflCmp.compare_self)
  exact ⟨(nodup.subperm fun x hx ↦ List.mem_eraseDups.mpr (mem x hx)).length_le, mem⟩

theorem option_mapM {α β : Type} {f : α → Option β} {Q : α → β → Prop} (h : ∀ a b, f a = some b → Q a b) :
    ∀ (l : List α) (l' : List β), l.mapM f = some l' → l'.length = l.length ∧ ∀ b ∈ l', ∃ a ∈ l, Q a b
  | [], l', hl => by simp at hl; subst hl; simp
  | a :: l, l', hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨b, hb, l'', hl'', rfl⟩ := hl
    obtain ⟨hlen, hmem⟩ := option_mapM h l l'' hl''
    refine ⟨by simp [hlen], fun c hc ↦ ?_⟩
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨a, by simp, h a c hb⟩
    · obtain ⟨a', ha', hq⟩ := hmem c hc; exact ⟨a', by simp [ha'], hq⟩

theorem map_fst_zip_sublist {α β : Type} : ∀ (l : List α) (a : List β), ((l.zip a).map Prod.fst).Sublist l
  | [], _ => by simp
  | _ :: _, [] => by simp
  | x :: l, _ :: a => by simpa using (map_fst_zip_sublist l a)

theorem order_option {α : Type} (o : Option α) : costs (liftM o : StateT Order Build α) 0 fun x ↦ o = some x :=
  order_lift (option_facts o)

theorem greater_costs (a b : Source) : Costs (Order.greater a b) ⟨160, 0, 0⟩ := by
  unfold Order.greater
  split
  · exact costs_le (costs_pure _) (by sizes_le)
  · refine costs_le (n := 0 + ⟨160, 0, 0⟩) (costs_bind order_get fun o ↦ ?_) (by sizes_le)
    split
    · exact costs_le (costs_pure _) (by sizes_le)
    · refine costs_le (n := 0 + (0 + (0 + (0 + ⟨160, 0, 0⟩)))) (costs_bind order_get fun _ ↦
        costs_bind (order_option _) fun _ ↦ ?_) (by sizes_le)
      refine Counted.bind order_get fun o₂ ho₂ ↦ Counted.bind (order_option _) fun kappa hkappa ↦ costs_le
        (costs_bind (costs_mapM (n := 0) (Q := fun _ ↦ True) _ fun _ _ ↦ ?_) fun below ↦
          costs_bind (order_lift (oneHot_select_costs kappa.oneHot below)) fun _ ↦
          costs_bind (order_modify fun _ ↦ rfl) fun _ ↦ costs_pure _) ?_
      · split
        · exact costs_forget (order_option _)
        · exact costs_pure _
      · have := (ho₂ _ kappa hkappa).1; sizes_le

/-- The sizes of the layout of `n` blocks in `g` runs of one kappa. -/
def layOutCost (n g : Nat) : Sizes := ⟨g * (169 * g) + 3 * n + 163 * g, 0, 0⟩

/-- A `mapM` in `Option` maps each element to its result. -/
theorem option_mapM_map {α β γ : Type} {f : α → Option β} {g : β → γ} {h : α → γ}
    (hf : ∀ a b, f a = some b → g b = h a) : ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.map g = xs.map h
  | [], ys, hl => by simp at hl; subst hl; rfl
  | a :: xs, ys, hl => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl
    obtain ⟨b, hb, ys', hys', rfl⟩ := hl
    simp [hf a b hb, option_mapM_map hf xs ys' hys']

theorem layOut_costs (kappas : List Source) :
    costs (Order.layOut kappas) (layOutCost kappas.length (runs kappas))
      fun r ↦ r.1.length ≤ kappas.length ∧ blockRuns r.1 ≤ runs kappas ∧ r.2.low ≤ r.2.value := by
  unfold Order.layOut
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.sub_zero, Nat.add_sub_cancel,
    Nat.div_one]
  refine costs_le (n := 0 + (0 + (0 + layOutCost kappas.length (runs kappas)))) ?_ (by sizes_le)
  refine Counted.bind order_get fun o ho ↦ Counted.bind (order_option _) fun sizes hsizes ↦
    Counted.bind (order_option _) fun groups hgroups ↦ ?_
  have hsize := option_mapM (Q := fun _ size ↦ OneHotBounded size) (fun kappa size h ↦ by
    rcases hk : o.kappas[kappa]? with _ | k <;> rw [hk] at h
    · cases h
    · cases h; exact ho kappa k hk) _ _ hsizes
  have hgroup := option_mapM (Q := fun _ (_ : Source × Nat) ↦ True) (fun _ _ _ ↦ trivial) _ _ hgroups
  have hlength : groups.length = runs kappas := hgroup.1
  have hcounts : (groups.zipIdx.map fun x ↦ x.1.2).sum = kappas.length := by
    have := option_mapM_map (g := Prod.snd) (h := List.length) (fun group x h ↦ by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, rfl⟩ := h; rfl) _ _ hgroups
    have fst : (groups.zipIdx.map fun x ↦ x.1.2) = (groups.zipIdx.map Prod.fst).map Prod.snd := by
      rw [List.map_map]; rfl
    rw [fst, List.zipIdx_map_fst, this, ← List.length_flatten, List.flatten_splitBy]
  have hsum := sum_add_smul_le ⟨169 * runs kappas, 0, 0⟩ ⟨3, 0, 0⟩ (fun x : (Source × Nat) × Nat ↦ x.1.2)
    groups.zipIdx
  rw [hcounts, List.length_zipIdx, hlength] at hsum
  refine costs_le (Counted.bind (costs_mapM (n := ⟨160, 0, 0⟩) (Q := fun _ ↦ True) groups fun x _ ↦ ?_)
    fun spans hspans ↦ costs_bind (costs_forIn_sum (I := fun _ _ ↦ True)
      (n := fun x : (Source × Nat) × Nat ↦ ⟨169 * runs kappas, 0, 0⟩ + x.1.2 • ⟨3, 0, 0⟩) _
      (fun i x _ hx _ ↦ ?_) trivial) fun _ ↦
    costs_bind (order_lift (product_costs spans (k := runs kappas) (by omega))) fun _ ↦
    Counted.pure ⟨?_, ?_, ?_⟩) (by simp only [layOutCost, hlength]; sizes_le)
  · exact costs_le (n := 0 + ⟨160, 0, 0⟩) (Counted.bind (order_option o.kappas[x.1]?) fun (k : Kappa) hk ↦
      costs_le (k := ⟨160, 0, 0⟩) (order_lift (power_costs k.oneHot x.2)) (by have := (ho _ k hk).1; sizes_le))
      (by sizes_le)
  · refine costs_le (costs_bind (costs_foldlM_le (n := ⟨169, 0, 0⟩) (k := runs kappas) _ _ ?_ fun _ _ _ ↦ ?_)
      fun _ ↦ costs_bind (order_option _) fun _ ↦ costs_bind (costs_forIn_le (n := ⟨3, 0, 0⟩)
        (k := x.1.2) _ _ (by simp) fun _ _ _ ↦ costs_bind (order_lift (mul_costs _ _))
        fun _ ↦ costs_pure _) fun _ ↦ Counted.pure ⟨_, rfl, trivial⟩) (by sizes_le)
    · refine (List.length_filter_le _ _).trans ?_
      simp only [List.length_zipIdx, List.length_zip, hspans.1]; omega
    · split
      · exact costs_le (costs_bind (greater_costs _ _) fun _ ↦ costs_bind (order_lift (add_costs _ _)) fun _ ↦
          costs_bind (order_lift (mux_costs _ _ _)) fun _ ↦ order_lift (mul_costs _ _)) (by sizes_le)
      · exact costs_le (costs_bind (greater_costs _ _) fun _ ↦ costs_bind (order_lift (mux_costs _ _ _))
          fun _ ↦ order_lift (mul_costs _ _)) (by sizes_le)
  · simp only [List.length_map, List.length_zip]; omega
  · refine runs_le_of_sublist ?_
    simpa [List.map_map, Function.comp_def] using
      ((map_fst_zip_sublist (kappas.zip _) _).map Prod.fst).trans (map_fst_zip_sublist kappas _)
  · have sum_le : ∀ l : List OneHot, (∀ x ∈ l, OneHotBounded x) →
        (l.map fun k ↦ 2 ^ k.low).sum ≤ (l.map fun k ↦ 2 ^ k.value).sum := by
      intro l h
      induction l with
      | nil => exact Nat.le_refl _
      | cons a l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.pow_le_pow_right (by omega) (h a (by simp)).2)
          (ih fun x hx ↦ h x (by simp [hx]))
    exact sum_le sizes fun x hx ↦ by obtain ⟨_, _, h⟩ := hsize.2 x hx; exact h

theorem logSize_costs (total : Total) (floor : Nat) (hhigh : max floor (log2Ceil total.high) ≤ 32)
    (hvalue : total.low ≤ total.value) :
    costs (logSize total floor) ⟨500, 0, 0⟩
      fun r ↦ floor ≤ r.1.low ∧ r.1.entries ≠ [] ∧ r.1.high ≤ 32 ∧ r.2.length ≤ 32 := by
  unfold logSize
  dsimp only
  refine costs_le (n := ⟨3, 0, 0⟩ + (⟨293, 0, 0⟩ + (⟨128, 0, 0⟩ + (0 + (⟨32, 0, 0⟩ + 0))))) ?_ (by sizes_le)
  refine costs_bind (mul_costs _ _) fun p ↦ Counted.bind (costs_le (exponentBits_costs p _ 0 _ (Nat.zero_le _))
    (by sizes_le)) fun bits hbits ↦ Counted.bind (costs_le (costs_foldlM_index
      (I := fun i (r : List Val × Val) ↦ r.1.length = i) (n := ⟨4, 0, 0⟩) _ (fun i b k _ _ hb ↦ ?_) rfl)
      (by sizes_le)) fun r hr ↦ costs_bind (option_costs _) fun first ↦ Counted.bind (costs_le (costs_mapM
      (n := ⟨1, 0, 0⟩) (Q := fun _ ↦ True) _ fun _ _ ↦ add_costs _ _) ?_) fun entries he ↦ Counted.pure ?_
  · exact costs_le (Counted.bind (option_costs _) fun _ _ ↦ Counted.bind (add_costs _ _) fun _ _ ↦
      Counted.bind (mul_costs _ _) fun _ _ ↦ Counted.pure (by simpa using hb)) (by sizes_le)
  · simp only [List.length_zip, List.length_append, List.length_tail, hr, List.length_reverse,
      List.length_range']
    sizes_le
  · have hlow : max floor (log2Ceil total.low) ≤ max floor (log2Ceil total.high) :=
      max_le (le_max_left _ _) ((Proof.log2Ceil_le _ _).mpr (by omega))
    simp only [OneHot.high, List.length_cons, he.1, List.length_zip, List.length_append, List.length_tail, hr,
      List.length_reverse, List.length_range', hbits.1, List.length_nil, ne_eq, reduceCtorEq, not_false_eq_true,
      true_and]
    omega

/-- The level-0 lanes of a stack of the least stack log that holds it are at most 64. -/
theorem committedLanes_le (placed : Nat) :
    LeanVM.Protocol.Verifier.committedLanes placed (max LeanVM.Parameters.Whir.minLogStack (log2Ceil placed)) ≤ 64 := by
  unfold LeanVM.Protocol.Verifier.committedLanes
  have hs : 16 ≤ max LeanVM.Parameters.Whir.minLogStack (log2Ceil placed) := le_max_left _ _
  have hp := (Proof.log2Ceil_le placed _).mp (le_max_right LeanVM.Parameters.Whir.minLogStack (log2Ceil placed))
  generalize max LeanVM.Parameters.Whir.minLogStack (log2Ceil placed) = stackLog at hs hp
  have hpow : 2 ^ stackLog = 2 ^ (stackLog - LeanVM.Parameters.Whir.initialFold) * 64 := by
    rw [show (64 : Nat) = 2 ^ 6 from rfl, ← Nat.pow_add, LeanVM.Parameters.Whir.initialFold]; congr 1; omega
  have := Nat.two_pow_pos (stackLog - LeanVM.Parameters.Whir.initialFold)
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul this]
  omega

theorem lanes_costs (stack : OneHot) (bits : List Val) (total : Total) (hstack : stack.entries.length ≤ 32) :
    costs (lanes stack bits total) ⟨1300, 0, 0⟩ fun o ↦ o.entries.length ≤ 64 ∧ o.value ≤ 64 ∧ o.high ≤ 64 := by
  have hvalue := committedLanes_le total.value
  unfold lanes
  dsimp only
  refine costs_le (n := 0 + (0 + ⟨1300, 0, 0⟩))
    (Counted.bind (option_eq _) fun least hleast ↦ costs_bind (option_costs _) fun most ↦ ?_) (by sizes_le)
  have small : least ≤ 64 := by
    have h := (List.min?_eq_some_iff.mp hleast).1
    rcases List.mem_append.mp h with h | h
    · obtain ⟨x, _, rfl⟩ := List.mem_map.mp h
      exact committedLanes_le _
    · obtain rfl := List.mem_singleton.mp h
      exact committedLanes_le _
  split
  · have : log2Ceil (least - least + 1) = 0 := by rw [Nat.sub_self]; rfl
    exact costs_le (Counted.mono (oneHot_new_facts _ _ _) (Sizes.le_refl _) fun _ h ↦
      ⟨by omega, by rw [h.2.1]; exact hvalue, by omega⟩) (by rw [this]; sizes_le)
  · refine costs_le (n := LeanVM.Parameters.Whir.initialFold • ⟨160, 0, 0⟩ + (2 ^ 6 • ⟨4, 0, 0⟩ + (0 + 0)))
      (Counted.bind (costs_mapM (Q := fun _ ↦ True) _ fun _ _ ↦ ?_) fun digits hd ↦
      Counted.bind (eqKernel_costs digits (k := 6) ?_) fun entries he ↦ Counted.bind (guard_costs _) fun _ hg ↦
      Counted.pure ?_) (by simp only [LeanVM.Parameters.Whir.initialFold]; sizes_le)
    · exact costs_le (costs_bind (costs_mapM (n := 0) (Q := fun _ ↦ True) _ fun _ _ ↦ option_costs _) fun _ ↦
        oneHot_select_costs _ _) (by sizes_le)
    · simp only [hd.1, List.length_range, LeanVM.Parameters.Whir.initialFold]; omega
    · refine ⟨?_, hvalue, ?_⟩ <;>
        simp only [OneHot.high, List.length_take, List.length_drop, he, hd.1, List.length_range,
          LeanVM.Parameters.Whir.initialFold] at * <;> omega

/-! ## The stacking -/

/-- The sources of the kappas of the committed columns, in column order. -/
def stackedSources (l : LeanVM.Protocol.Verifier.Layout) : List Source := (columnKappaSources
                                                                            l.logBytecode).reduceOption

/-- The push side and the count side of the bus blocks. -/
def sideSources (l : LeanVM.Protocol.Verifier.Layout) : List Source × List Source :=
  let blocks := blockKappaSources l.logBytecode
  (blocks.take (4 + l.push.length), (blocks.drop (4 + l.push.length)).drop (4 + l.pull.length))

/-- The sources of the kappas of the stacked columns and of the bus blocks. -/
def stackingSources (l : LeanVM.Protocol.Verifier.Layout) : List Source := stackedSources l ++ blockKappaSources
                                                                            l.logBytecode

/-- Each source of the layout `l` has an offset of at most 6, or its bytecode log on the constant source. -/
theorem stackingSources_low (l : LeanVM.Protocol.Verifier.Layout) (hbytecode : l.logBytecode ≤ 40) :
    ∀ x ∈ stackingSources l, SourceLow x := by
  have slot : LeanVM.Protocol.Verifier.qkeccakSlotBits ≤ 6 := by decide
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨⟨source, column⟩, hmem, hsome⟩ := List.mem_map.mp (List.reduceOption_mem_iff.mp hx)
    have hsource : source = x := by
      dsimp only at hsome
      split at hsome
      · cases hsome
      · exact Option.some.inj hsome
    subst hsource
    have hsrc := List.fst_mem_of_mem_zipIdx hmem
    simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false, List.mem_flatMap,
      List.mem_replicate] at hsrc
    rcases hsrc with (h | h | h | h | h | h) | ⟨_, _, _, h⟩ <;> subst h <;> simp [SourceLow, slot, hbytecode]
  · have framework : ∀ x ∈ [((0 : Nat), (0 : Nat)), (0, 1), (1, 0), (0, l.logBytecode)], SourceLow x := by
      intro x hx
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> simp [SourceLow, hbytecode]
    have tables : ∀ (count : LeanVM.Protocol.Verifier.Table → Nat), ∀ x ∈ LeanVM.Protocol.Verifier.tables.flatMap fun
        table ↦ List.replicate (count table) (2 + table.opcode, 0), SourceLow x := by
      intro count x hx
      obtain ⟨_, -, hx⟩ := List.mem_flatMap.mp hx
      rw [(List.mem_replicate.mp hx).2]; simp [SourceLow]
    simp only [blockKappaSources, List.mem_append] at hx
    rcases hx with ((h | h) | (h | h)) | h
    exacts [framework x h, tables _ x h, framework x h, tables _ x h, tables _ x h]

/-- The committed blocks that lie outside the slots of q_keccak, in column order. -/
def stackedBlocks (columns : List (Option Block)) : List Block :=
  columns.zipIdx.filterMap fun (block, column) => if (LeanVM.Protocol.Verifier.keccakSlot column).isSome then none else
                                                   block

/-- The sizes of a stacking of the layout `l` that the placements read. Each one-hot is small, each list of blocks has
at most the blocks and the runs of one kappa of its sources, and the table has at most one kappa for each source. -/
def StackingShape (l : LeanVM.Protocol.Verifier.Layout) (s : Stacking) : Prop :=
  s.stack.entries.length ≤ 32 ∧ s.stack.low + (s.stack.entries.length - 1) ≤ 32 ∧ s.depth.high ≤ 32 ∧
    s.lanes.entries.length ≤ 64 ∧
    KappasBounded s.kappas ∧ KappasLow s.kappas ∧ s.kappas.toList.length ≤ (stackingSources l).eraseDups.length ∧
    s.columns.length = (columnKappaSources l.logBytecode).length ∧
    blockRuns (stackedBlocks s.columns) ≤ runs (stackedSources l) ∧
    s.sides[0].length ≤ (sideSources l).1.length ∧ blockRuns s.sides[0] ≤ runs (sideSources l).1 ∧
    s.sides[1].length ≤ (sideSources l).2.length ∧ blockRuns s.sides[1] ≤ runs (sideSources l).2 ∧
    (s.lanes.value ≤ 64 ∧ s.lanes.high ≤ 64) ∧ (stackedBlocks s.columns).length ≤ (stackedSources l).length

/-- `mapM` relates each element to its result and adds the gates of each element. -/
theorem costs_mapM_forall₂ {α β : Type} {f : α → Build β} {c : α → Nat} {R : α → β → Prop} (xs : List α)
    (h : ∀ x ∈ xs, costs (f x) ⟨c x, 0, 0⟩ (R x)) :
    costs (xs.mapM f) ⟨(xs.map c).sum, 0, 0⟩ fun ys ↦ List.Forall₂ R xs ys := by
  induction xs with
  | nil => exact costs_le (Counted.pure List.Forall₂.nil) (by sizes_le)
  | cons a xs ih =>
    rw [List.mapM_cons]
    exact costs_le (Counted.bind (h a (by simp)) fun y hy ↦ Counted.bind (ih fun x hx ↦ h x (by simp [hx]))
      fun ys hys ↦ Counted.pure (List.Forall₂.cons hy hys)) (by simp only [List.map_cons, List.sum_cons]; sizes_le)

/-- A sum of `k` at each element with a property is `k` times the count of those elements. -/
theorem sum_ite_eq {α : Type} (p : α → Bool) (k : Nat) :
    ∀ xs : List α, (xs.map fun x ↦ if p x then k else 0).sum = k * (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.sum_cons, List.filter_cons, sum_ite_eq p k xs]
    cases p x <;> simp [Nat.mul_add, Nat.add_comm]

/-- A `mapM` of steps that each take their block from the front of the list of blocks takes a prefix of it. -/
theorem consumes_mapM {α : Type} {f : α → StateT (List Block) Option (Option Block)}
    (h : ∀ x st y st', (f x).run st = some (y, st') → y.toList ++ st' = st) :
    ∀ (xs : List α) st ys st', (xs.mapM f).run st = some (ys, st') →
      ys.reduceOption ++ st' = st ∧ ys.length = xs.length
  | [], st, ys, st', run => by
    simp only [List.mapM_nil, StateT.run_pure, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl⟩ := run; simp [List.reduceOption_nil]
  | x :: xs, st, ys, st', run => by
    simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at run
    obtain ⟨⟨y, st₁⟩, h₁, ⟨ys', st₂⟩, h₂, hys⟩ := run
    cases hys
    obtain ⟨e, hl⟩ := consumes_mapM h xs st₁ ys' st₂ h₂
    have := h x st y st₁ h₁
    cases y <;> simp_all [List.reduceOption_cons_of_some, List.reduceOption_cons_of_none]

/-- The blocks outside the slots of a list that agrees with `bs` outside the slots lie in order in `bs`. -/
theorem stackedBlocks_sublist : ∀ (bs cs : List (Option Block)) (i : Nat),
    List.Forall₂ (fun (p : Option Block × Nat) y ↦ LeanVM.Protocol.Verifier.keccakSlot p.2 = none → y = p.1) (bs.zipIdx
                                                                                                               i) cs →
    ((cs.zipIdx i).filterMap fun (block, column) ↦
      if (LeanVM.Protocol.Verifier.keccakSlot column).isSome then none else block).Sublist bs.reduceOption
  | [], cs, i, h => by cases h; simp
  | b :: bs, c :: cs, i, h => by
    simp only [List.zipIdx_cons] at h
    obtain ⟨hc, h⟩ := List.forall₂_cons.mp h
    have rest := stackedBlocks_sublist bs cs (i + 1) h
    simp only [List.zipIdx_cons, List.filterMap_cons]
    cases hs : LeanVM.Protocol.Verifier.keccakSlot i with
    | some _ =>
      simp only [Option.isSome_some, ↓reduceIte]
      cases b with
      | none => simpa using rest
      | some b => simpa using rest.cons b
    | none =>
      rw [hc hs]
      cases b with
      | none => simpa using rest
      | some b => simpa using rest.cons_cons b
  | b :: bs, [], i, h => by cases h

/-- The facts of the layouts of the stacked columns and of the bus sides. -/
def LayOutShape (l : LeanVM.Protocol.Verifier.Layout) (x : List Block × Total × List Block × Total × List Block) : Prop
    :=
  x.1.length ≤ (stackedSources l).length ∧ blockRuns x.1 ≤ runs (stackedSources l) ∧
    x.2.1.low ≤ x.2.1.value ∧ x.2.1.high ≤ 2 ^ l.stackLog ∧
    x.2.2.1.length ≤ (sideSources l).1.length ∧ blockRuns x.2.2.1 ≤ runs (sideSources l).1 ∧
    x.2.2.2.1.low ≤ x.2.2.2.1.value ∧ x.2.2.2.1.high ≤ 2 ^ l.stackLog ∧
    x.2.2.2.2.length ≤ (sideSources l).2.length ∧ blockRuns x.2.2.2.2 ≤ runs (sideSources l).2

/-- The columns of the layout `l` in the slots of q_keccak. -/
def slotColumns (l : LeanVM.Protocol.Verifier.Layout) : Nat :=
  ((List.range (columnKappaSources l.logBytecode).length).filter fun c ↦ (LeanVM.Protocol.Verifier.keccakSlot
                                                                           c).isSome).length

/-- The sizes of the stacking of the layout `l`. -/
def stackingCost (l : LeanVM.Protocol.Verifier.Layout) : Sizes :=
  (stackingSources l).eraseDups.length • ⟨202, 0, 0⟩ +
    layOutCost (stackedSources l).length (runs (stackedSources l)) +
    layOutCost (sideSources l).1.length (runs (sideSources l).1) +
    layOutCost (sideSources l).2.length (runs (sideSources l).2) + ⟨2300, 0, 0⟩ + slotColumns l • ⟨163, 0, 0⟩

theorem stacking_new_costs (memory : OneHot) (heights : List OneHot) (l : LeanVM.Protocol.Verifier.Layout)
    (hmemory : OneHotBounded memory ∧ memory.low ≤ 30) (hheights : ∀ h ∈ heights, OneHotBounded h ∧ h.low ≤ 30)
    (hstack : l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack) (hbytecode : l.logBytecode ≤ 40) :
    costs (Stacking.new memory heights l) (stackingCost l) (StackingShape l) := by
  have floor : LeanVM.Parameters.Whir.minLogStack = 16 := rfl
  have hcap : ∀ total : Nat, min total (2 ^ l.stackLog) ≤ 2 ^ l.stackLog := fun _ ↦ Nat.min_le_right _ _
  have entries : ∀ o : OneHot, 16 ≤ o.low → o.entries ≠ [] → o.high ≤ 32 →
      o.entries.length ≤ 32 ∧ o.low + (o.entries.length - 1) ≤ 32 := fun o hlow hne hhigh ↦ by
    have := List.length_pos_of_ne_nil hne
    simp only [OneHot.high] at hhigh
    omega
  have height : ∀ h, heights[LeanVM.Protocol.Verifier.opKeccak]? = some h → OneHotBounded h :=
    fun h hh ↦ (hheights h (List.mem_of_getElem? hh)).1
  have inner : costs (do
      let a ← Order.layOut (stackedSources l)
      let b ← Order.layOut (sideSources l).1
      let c ← Order.layOut (sideSources l).2
      pure (a.1, { a.2 with high := min a.2.high (2 ^ l.stackLog) }, b.1,
        { b.2 with high := min b.2.high (2 ^ l.stackLog) }, c.1) : StateT Order Build _)
      (layOutCost (stackedSources l).length (runs (stackedSources l)) +
        (layOutCost (sideSources l).1.length (runs (sideSources l).1) +
        (layOutCost (sideSources l).2.length (runs (sideSources l).2) + 0))) (LayOutShape l) :=
    Counted.bind (layOut_costs _) fun _ h₁ ↦ Counted.bind (layOut_costs _) fun _ h₂ ↦
      Counted.bind (layOut_costs _) fun _ h₃ ↦ Counted.pure
        ⟨h₁.1, h₁.2.1, h₁.2.2, hcap _, h₂.1, h₂.2.1, h₂.2.2, hcap _, h₃.1, h₃.2.1⟩
  have sources := treeSet_ofList (stackingSources l)
  unfold Stacking.new
  simp only [List.splitAt_eq]
  rw [show (columnKappaSources l.logBytecode).reduceOption = stackedSources l from rfl,
    show stackedSources l ++ blockKappaSources l.logBytecode = stackingSources l from rfl,
    show List.take (4 + l.push.length) (blockKappaSources l.logBytecode) = (sideSources l).1 from rfl,
    show List.drop (4 + l.pull.length) (List.drop (4 + l.push.length) (blockKappaSources l.logBytecode)) =
      (sideSources l).2 from rfl]
  refine costs_le (n := 0 + ((stackingSources l).eraseDups.length • ⟨202, 0, 0⟩ +
    ((layOutCost (stackedSources l).length (runs (stackedSources l)) +
    (layOutCost (sideSources l).1.length (runs (sideSources l).1) +
    (layOutCost (sideSources l).2.length (runs (sideSources l).2) + 0))) + (⟨500, 0, 0⟩ + (⟨1300, 0, 0⟩ +
    (⟨500, 0, 0⟩ + (0 + (0 + (0 + (slotColumns l • ⟨163, 0, 0⟩ + 0))))))))))
    ?_ (by simp only [stackingCost]; sizes_le)
  refine costs_bind (guard_costs _) fun _ ↦ ?_
  refine Counted.bind (order_new_costs memory heights (Std.TreeSet.ofList (stackingSources l) compare)
    (n := (stackingSources l).eraseDups.length) sources.1 ?_ hmemory hheights) fun order horder ↦ ?_
  · exact fun x hx ↦ stackingSources_low l hbytecode x (sources.2 x hx)
  refine Counted.bind (inner order horder.1) fun x hx ↦ ?_
  obtain ⟨hkappas, hx⟩ := hx
  obtain ⟨hlength₁, hruns, hlow₁, hhigh₁, hlength₂, hruns₂, hlow₂, hhigh₂, hlength₃, hruns₃⟩ := hx
  have log (total : Total) (floor : Nat) (hfloor : floor ≤ 32) (h : total.high ≤ 2 ^ l.stackLog) :
      max floor (log2Ceil total.high) ≤ 32 :=
    max_le hfloor (((Proof.log2Ceil_le _ _).mpr h).trans hstack)
  refine Counted.bind (logSize_costs _ _ (log _ _ (by rw [floor]; omega) hhigh₁) hlow₁) fun stack hstack' ↦
    have hstackEntries := entries stack.1 (floor ▸ hstack'.1) hstack'.2.1 hstack'.2.2.1
    Counted.bind (lanes_costs stack.1 stack.2 _ hstackEntries.1) fun lanes hlanes ↦
    Counted.bind (logSize_costs _ _ (log _ _ (by omega) hhigh₂) hlow₂) fun depth hdepth ↦
    Counted.bind (option_facts _) fun byColumn hbyColumn ↦ ?_
  rw [StateT.run'_eq] at hbyColumn
  obtain ⟨⟨ys, rest⟩, run, hys⟩ := Option.map_eq_some_iff.mp hbyColumn
  obtain ⟨hprefix, hlength⟩ := consumes_mapM (by
    intro source st y st' run
    cases source with
    | none => simp_all [Option.mapM]
    | some _ =>
      cases st with
      | nil => simp [Option.mapM, StateT.run_failure] at run
      | cons b rest => simp [Option.mapM] at run; obtain ⟨rfl, rfl⟩ := run; rfl) _ _ _ _ run
  simp only at hys
  rw [hys] at hprefix hlength
  refine costs_bind (option_costs _) fun qkeccak ↦ Counted.bind (option_facts _) fun slotHeight hslotHeight ↦
    costs_le (Counted.bind (costs_mapM_forall₂ (c := fun p ↦ if (LeanVM.Protocol.Verifier.keccakSlot p.2).isSome then
                                                          163 else 0)
      (R := fun (p : Option Block × Nat) y ↦ LeanVM.Protocol.Verifier.keccakSlot p.2 = none → y = p.1) _ fun p _ ↦ ?_)
      fun columns hcolumns ↦ Counted.pure ?_) ?_
  · obtain ⟨block, column⟩ := p
    cases block with
    | some block => exact costs_le (Counted.pure fun _ ↦ rfl) (by sizes_le)
    | none =>
      dsimp only
      cases hslot : LeanVM.Protocol.Verifier.keccakSlot column with
      | none => exact costs_le (Counted.pure fun _ ↦ rfl) (by sizes_le)
      | some slot =>
        have := (height slotHeight hslotHeight).1
        refine Counted.mono (?_ : Costs _ ⟨163, 0, 0⟩) (Sizes.le_refl _) fun _ _ h ↦ by simp at h
        unfold Option.mapM
        dsimp only
        exact costs_le (costs_map _ (costs_bind (oneHot_select_costs _ _) fun _ ↦ costs_bind (mul_costs _ _)
          fun _ ↦ costs_pure _)) (by sizes_le)
  · have sub : (stackedBlocks columns).Sublist byColumn.reduceOption :=
      stackedBlocks_sublist byColumn columns 0 hcolumns
    have within := sub.trans (List.IsPrefix.sublist ⟨_, hprefix⟩)
    have runs_stacked : blockRuns (stackedBlocks columns) ≤ runs (stackedSources l) :=
      (runs_le_of_sublist (within.map _)).trans hruns
    have hcolumns_length := hcolumns.length_eq
    simp only [List.length_zipIdx] at hcolumns_length
    exact ⟨hstackEntries.1, hstackEntries.2, hdepth.2.2.1, hlanes.1, hkappas ▸ horder.1,
      hkappas ▸ horder.2.1, hkappas ▸ horder.2.2, hcolumns_length.symm.trans hlength, runs_stacked, hlength₂, hruns₂,
      hlength₃, hruns₃, hlanes.2, within.length_le.trans hlength₁⟩
  · have sum : ((byColumn.zipIdx.map fun p ↦ if (LeanVM.Protocol.Verifier.keccakSlot p.2).isSome then 163 else 0).sum) =
        163 * slotColumns l := by
      have := sum_ite_eq (fun c ↦ (LeanVM.Protocol.Verifier.keccakSlot c).isSome) 163 (byColumn.zipIdx.map Prod.snd)
      rw [List.map_map] at this
      refine this.trans ?_
      rw [List.zipIdx_map_snd, ← List.range_eq_range', hlength]
      rfl
    rw [sum]
    sizes_le

/-! ## The announced sizes -/

/-- The configurations of the WHIR ladder of a stacking and a rate, and the ladder, as `Counts.new` records them. -/
def ladderOf (s : Stacking) (rate : OneHot) : Build Whir.Ladder := do
  let configs ← (List.range' s.stack.low (s.stack.high + 1 - s.stack.low)).mapM fun stackLog =>
    (List.range' rate.low (rate.high + 1 - rate.low)).mapM fun logInvRate => do
      return (⟨stackLog, ← liftM (LeanVM.Parameters.Whir.ladder stackLog logInvRate)⟩ : Whir.Config)
  Whir.Ladder.new s.stack rate s.lanes configs

/-- The ladder of each stacking of the layout `l` and of each rate from 1 to 4 adds at most `ladder` and has the fact
`Q`. -/
def LadderCosts (l : LeanVM.Protocol.Verifier.Layout) (ladder : Sizes) (Q : Whir.Ladder → Prop) : Prop :=
  ∀ s rate, StackingShape l s → rate.low = 1 → rate.high = 4 → costs (ladderOf s rate) ladder Q

theorem counts_new_costs (memory : OneHot) (heights : List OneHot) (rate : OneHot) (l : LeanVM.Protocol.Verifier.Layout)
    {ladder : Sizes} {Q : Whir.Ladder → Prop} (hladder : LadderCosts l ladder Q)
    (hmemory : OneHotBounded memory ∧ memory.low ≤ 30) (hheights : ∀ h ∈ heights, OneHotBounded h ∧ h.low ≤ 30)
    (hrate : rate.low = 1 ∧ rate.high = 4) (hstack : l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (hbytecode : l.logBytecode ≤ 40) :
    costs (Counts.new memory heights rate l) (stackingCost l + ladder)
      fun c ↦ StackingShape l c.stacking ∧ Q c.ladder ∧ c.memory = memory ∧ c.heights = heights := by
  have split : Counts.new memory heights rate l = Stacking.new memory heights l >>= fun stacking ↦
      ladderOf stacking rate >>= fun ladder ↦ pure ⟨memory, heights, rate, stacking, ladder⟩ := by
    simp only [Counts.new, ladderOf, bind_assoc]
  rw [split]
  exact costs_le (Counted.bind (stacking_new_costs memory heights l hmemory hheights hstack hbytecode) fun s hs ↦
    Counted.bind (hladder s rate hs hrate.1 hrate.2) fun _ hq ↦ Counted.pure ⟨hs, hq, rfl, rfl⟩) (by sizes_le)

/-- A range that the circuit admits has each size of `high` at most 30 and its rates from 1 to 4. -/
def RangeBounded (r : Range) : Prop :=
  r.high.logMemory ≤ 30 ∧ r.low.logInvRate = 1 ∧ r.high.logInvRate = 4 ∧ ∀ t : Nat, r.high.tableLogHeights[t]! ≤ 30

/-- The sizes of the reading of the announced sizes, without the stacking and the ladder. -/
def announcedCost : Sizes :=
  (2 + LeanVM.Protocol.Verifier.tables.length) • ⟨4, 1, 0⟩ + ⟨962, 0, 0⟩ + LeanVM.Protocol.Verifier.tables.length •
      ⟨2320, 0, 0⟩

theorem find_costs (r : Range) (announced : List Val) (bytecode : List K) : Costs (r.find announced bytecode) 0 := by
  unfold Range.find; count_auto

/-- The class that the announced sizes give, or the least class after a rejection, and the rest of the reading. -/
theorem found_costs {α : Type} (found : Option Shape) (low : Shape) (rest : Shape → Walk α) {n : Sizes}
    {P : α → Prop} (h : ∀ c, costs (rest c) n P) :
    costs (match found with
      | some c => do let c ← pure c; rest c
      | none => do Transcript.reject; let c ← pure low; rest c) n P := by
  cases found with
  | some c => simpa using h c
  | none =>
    simp only [Transcript.reject, pure_bind]
    exact costs_le (k := n) (costs_bind (modify_costs fun _ ↦ rfl) fun _ ↦ h low) (by sizes_le)

theorem readAnnounced_costs (l : LeanVM.Protocol.Verifier.Layout) (r : Range) {ladder : Sizes} {Q : Whir.Ladder → Prop}
    (hladder : LadderCosts l ladder Q) (hr : RangeBounded r) (hstack : l.stackLog ≤ LeanVM.Parameters.Whir.maxLogStack)
    (hbytecode : l.logBytecode ≤ 40) :
    costs (readAnnounced l r) (announcedCost + (stackingCost l + ladder))
      fun x ↦ StackingShape l x.1.stacking ∧ Q x.1.ladder ∧ x.1.memory.entries.length ≤ 32 ∧
        x.1.heights.length = LeanVM.Protocol.Verifier.tables.length ∧ ∀ h ∈ x.1.heights, h.entries.length ≤ 32 ∧ h.high
            ≤ 30 := by
  obtain ⟨hmemory, hlow, hhigh, hheights⟩ := hr
  have size (low high value : Nat) (announced : Val) (h : high ≤ 30) : costs (do
      let oneHot ← liftM (OneHot.new low high value)
      let words := (List.range' low (high + 1 - low)).map fun word => Val.constant (ofK (K.ofBits word))
      let selected ← liftM (oneHot.select words)
      liftM (announced.assertEq selected)
      pure oneHot : Walk OneHot) ⟨481, 0, 0⟩
      fun o ↦ o.low = low ∧ o.value = value ∧ low ≤ value ∧ value ≤ high ∧ o.high = high ∧
        o.entries.length ≤ 32 :=
    costs_le (n := ⟨320, 0, 0⟩ + (⟨160, 0, 0⟩ + (⟨1, 0, 0⟩ + 0)))
      (Counted.bind (lift_costs (oneHot_new_small low high value h)) fun o ho ↦
      costs_bind (lift_costs (costs_le (oneHot_select_costs o _) (k := ⟨160, 0, 0⟩)
        (by have := ho.2.2.2.2.2; sizes_le))) fun _ ↦
      costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ Counted.pure ho) (by sizes_le)
  unfold Universal.readAnnounced
  refine costs_le (n := (2 + LeanVM.Protocol.Verifier.tables.length) • ⟨4, 1, 0⟩ + (0 + (⟨481, 0, 0⟩ + (⟨481, 0, 0⟩ +
    (LeanVM.Protocol.Verifier.tables.length • ⟨320, 0, 0⟩ + (LeanVM.Protocol.Verifier.tables.length • ⟨2000, 0, 0⟩ +
    ((stackingCost l + ladder) + 0)))))))
    (costs_bind (nextScalars_costs _) fun announced ↦ costs_bind (lift_costs (find_costs _ _ _)) fun found ↦
      found_costs found r.low _ fun c ↦
    Counted.bind (size r.low.logMemory r.high.logMemory c.logMemory _ hmemory) fun memory hm ↦
    Counted.bind (size r.low.logInvRate r.high.logInvRate c.logInvRate _ (by omega)) fun rate hrate ↦
    Counted.bind (costs_mapM (n := ⟨320, 0, 0⟩)
      (Q := fun o : OneHot ↦ o.entries.length ≤ 32 ∧ o.low ≤ o.value ∧ o.high ≤ 30 ∧ o.low ≤ 30)
      (List.range LeanVM.Protocol.Verifier.tables.length) fun t _ ↦ lift_costs
        (Counted.mono (oneHot_new_small _ _ c.tableLogHeights[t]! (hheights t)) (Sizes.le_refl _)
        fun _ h ↦ ⟨h.2.2.2.2.2, by omega, by have := hheights t; omega, by have := hheights t; omega⟩))
      fun heights hh ↦
    costs_bind (costs_mapM_le (n := ⟨2000, 0, 0⟩) (k := LeanVM.Protocol.Verifier.tables.length) _ ?_ fun x hx ↦ ?_) fun
                                                                                                          rows ↦
    Counted.bind (lift_costs (counts_new_costs memory heights rate l hladder ⟨⟨hm.2.2.2.2.2, by omega⟩, by omega⟩
      (fun h hh' ↦ ?_) ⟨by omega, by omega⟩ hstack hbytecode)) fun counts hc ↦ Counted.pure ?_)
    (by
      have bound : ∀ T : Nat, (2 + T) • (⟨4, 1, 0⟩ : Sizes) + (0 + (⟨481, 0, 0⟩ + (⟨481, 0, 0⟩ +
          (T • ⟨320, 0, 0⟩ + (T • ⟨2000, 0, 0⟩ + ((stackingCost l + ladder) + 0)))))) ≤
          ((2 + T) • ⟨4, 1, 0⟩ + ⟨962, 0, 0⟩ + T • ⟨2320, 0, 0⟩) + (stackingCost l + ladder) := by
        intro T; sizes_le
      exact bound _)
  · rw [List.length_zip]; exact (Nat.min_le_left _ _).trans (List.length_take_le _ _)
  · obtain ⟨count, height, floor⟩ := x
    have hmem := (hh.2 height (List.of_mem_zip (List.of_mem_zip hx).2).1)
    exact lift_costs (rowCount_costs _ _ _ hmem.1 (by omega))
  · exact ⟨⟨(hh.2 h hh').1, (hh.2 h hh').2.1⟩, (hh.2 h hh').2.2.2⟩
  · obtain ⟨hs, hq, hcm, hch⟩ := hc
    refine ⟨hs, hq, hcm ▸ hm.2.2.2.2.2, by rw [hch, hh.1, List.length_range], fun h hh' ↦ ?_⟩
    exact ⟨(hh.2 h (hch ▸ hh')).1, (hh.2 h (hch ▸ hh')).2.2.1⟩

end VerifierCircuit.Count

end
