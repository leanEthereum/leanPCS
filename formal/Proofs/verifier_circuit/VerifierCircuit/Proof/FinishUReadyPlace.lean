module

public import VerifierCircuit.Proof.FinishUReadyOrder
public import VerifierCircuit.Proof.StackUPlace
public import VerifierCircuit.Proof.SizesUStack
import Batteries.Control.Lemmas
import Mathlib.Data.List.SplitBy

/-! # Readiness of the placements of a class

The group of a run of blocks, the places of the blocks of a cube, the places of the q_keccak slots and the placements
of a bounded stacking keep the builder ready for the finisher and bound the placements (`PlacementsBound`), for any
hints.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Protocol.Verifier (Layout)
open Spec.VerifierCircuit.Universal (Source Kappa Block Place Group Placements Stacking)

attribute [local instance] lexOrd

theorem placementsGrow {P : Placements} {b c : Builder} (h : PlacementsBound P b)
    (z : b.values.size ≤ c.values.size) : PlacementsBound P c := h.grow z

private theorem StateReady.failure {σ α : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ}
    {B : α → Builder → Prop} : StateReady J s x (failure : StateT σ Build α) B :=
  ⟨fun _ run => by simp [StateT.run_failure, Option.failure_eq_none] at run⟩

private theorem StateReady.guard {σ : Type} {J : σ → Builder → Prop} {s : Builder} {x : σ} (p : Prop)
    [Decidable p] (hx : J x s) : StateReady J s x (guard p) (fun _ _ => True) := by
  by_cases h : p
  · simpa [h] using StateReady.pure (B := fun _ _ => True) (a := ()) hx trivial
  · simpa [h] using StateReady.failure (J := J) (s := s) (x := x) (B := fun (_ : Unit) _ => True)

private theorem getD_bound {xs : List Val} {b : Builder} (hx : ListBound xs b) (k : Nat) {d : Val}
    (hd : ValBound d b) : ValBound (xs.getD k d) b := by
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[k]? with
  | none => exact hd
  | some v => exact hx v (List.mem_of_getElem? e)

private theorem candidate_ready (value low length width : Nat) (ks : List Nat) {above : List Val} {s : Builder}
    {P : Placements} (hP : PlacementsBound P s) (ha : ListBound above s) :
    StateReady PlacementsBound s P (do
      let bits ← liftM (Universal.hints value low length)
      forIn ks PUnit.unit fun k _ => do
        let a ← liftM above[k - width]?
        let a ← liftM ((Val.constant 1).add a)
        let bit ← liftM bits[k]?
        liftM (assertEqIf a bit (Val.constant 0))
        pure (ForInStep.yield PUnit.unit)
      pure bits : StateT Placements Build (List Val)) ListBound := by
  apply (StateReady.lift placementsGrow hP (hints_ready _ _ _ _)).bind; intro bits y t z hy hb
  apply (StateReady.forList _ _ (fun _ _ => True) hy trivial ?_).bind
  · intro _ y' t' z' hy' _
    exact .pure hy' (listBound_grow hb z')
  intro k _ _ y' t' z' hy' _
  apply (StateReady.lift placementsGrow hy' (readyGet (listBound_grow ha (z.trans z')) _)).bind
  intro a y₁ t₁ z₁ hy₁ h₁
  apply (StateReady.lift placementsGrow hy₁ (readyAdd _ _ (constant_bound _ _) h₁)).bind
  intro a' y₂ t₂ z₂ hy₂ h₂
  apply (StateReady.lift placementsGrow hy₂ (readyGet (listBound_grow hb (by omega)) _)).bind
  intro bit y₃ t₃ z₃ hy₃ h₃
  apply (StateReady.lift placementsGrow hy₃ (readyAssertEqIf _ _ _ (valBound_grow h₂ z₃) h₃
    (constant_bound _ _))).bind
  intro _ y₄ t₄ z₄ hy₄ _
  exact .pure hy₄ trivial

theorem StateReady.allM {σ α : Type} {J : σ → Builder → Prop} (xs : List α) {s : Builder} {x : σ}
    {f : α → StateT σ Build Bool} (hx : J x s)
    (each : ∀ a ∈ xs, ∀ y t, s.values.size ≤ t.values.size → J y t → StateReady J t y (f a) (fun _ _ => True)) :
    StateReady J s x (xs.allM f) (fun _ _ => True) := by
  induction xs generalizing s x with
  | nil => rw [List.allM_nil]; exact StateReady.pure (B := fun _ _ => True) hx trivial
  | cons a as ih =>
    rw [List.allM_cons]
    apply (each a (by simp) x s le_rfl hx).bind; intro b y t z hy _
    split
    · exact ih hy fun c m y' u z' hy' => each c (.tail _ m) y' u (z.trans z') hy'
    · exact .pure hy trivial

/-- The group of a run of bounded blocks keeps bounded placements bounded and bounds the places of the blocks. -/
theorem Placements.group_ready (cube : Nat) (run : List Block) (top : Nat) {s : Builder} {P : Placements}
    (hP : PlacementsBound P s) (hr : ∀ block ∈ run, ValBound block.power s) :
    StateReady PlacementsBound s P (Placements.group cube run top) (fun places b => ∀ p ∈ places, PlaceBound p b) := by
  unfold Placements.group
  cases run with
  | nil => exact StateReady.failure
  | cons first tail =>
  dsimp only
  apply StateReady.get
  apply (StateReady.lift placementsGrow hP (readyOption (P := fun k _ => P.kappas[first.kappa]? = some k) _ _
    fun _ e => e)).bind
  rintro ⟨kappa, mask, step⟩ y t z hy hk
  have hkb := hP.kappas _ _ hk
  apply StateReady.get
  apply (StateReady.lift placementsGrow hy (readyOption (P := fun a _ => y.aboveWindow[first.kappa]? = some a) _ _
    fun _ e => e)).bind
  intro above y₁ t₁ z₁ hy₁ ha
  have habove := listBound_grow (hy.above _ _ ha) z₁
  apply (candidate_ready _ _ _ _ _ hy₁ habove).bind; intro low y₂ t₂ z₂ hy₂ hlow
  split
  all_goals
    first
    | apply (candidate_ready _ _ _ _ _ hy₂ (listBound_grow habove z₂)).bind
    | apply (StateReady.pure (B := ListBound) hy₂ (fun _ h => by simp at h)).bind
    intro high y₃ t₃ z₃ hy₃ hhigh
    apply (StateReady.lift placementsGrow hy₃ (powerOf_ready (listBound_grow hlow z₃))).bind
    intro lowPower y₄ t₄ z₄ hy₄ hlp
    apply (StateReady.lift placementsGrow hy₄ (powerOf_ready (listBound_grow hhigh z₄))).bind
    intro highPower y₅ t₅ z₅ hy₅ hhp
    apply (StateReady.foldList _ _ (fun (p : List Val × Val) b => ListBound p.1 b ∧ ValBound p.2 b) hy₅
      ⟨fun _ h => by simp at h, valBound_grow hkb.2.2 (by omega)⟩ ?_).bind
    rotate_left
    · rintro _ _ ⟨steps, st⟩ y u zu hy ⟨hs, hst⟩
      apply (StateReady.lift placementsGrow hy (readyMul _ _ hst hst)).bind
      intro sq y' u' zu' hy' hsq
      exact .pure hy' ⟨fun v m => (List.mem_append.mp m).elim (fun m => valBound_grow (hs v m) zu')
        (fun e => by cases List.mem_singleton.mp e; exact valBound_grow hst zu'), hsq⟩
    rintro ⟨steps, _⟩ y₆ t₆ z₆ hy₆ ⟨hsteps, _⟩
    apply StateReady.get
    apply (StateReady.lift placementsGrow hy₆ (readyOption (P := fun g _ => y₆.groups[cube]? = some g) _ _
      fun _ e => e)).bind
    intro groups y₇ t₇ z₇ hy₇ hg
    apply (StateReady.mapList _ hy₇ (B := PlaceBound) (fun h z => h.grow z) ?_).bind
    rotate_left
    · rintro ⟨block, position⟩ m y u zu hy
      apply (StateReady.lift placementsGrow hy (hints_ready _ _ _ _)).bind
      intro bits y' u' zu' hy' hbits
      apply (StateReady.foldList _ _ ValBound hy' (constant_bound _ _) ?_).bind
      rotate_left
      · rintro ⟨bit, st⟩ m' within y'' u'' zu'' hy'' hw
        have hbit := valBound_grow (hbits bit (List.mem_of_mem_take (List.of_mem_zip m').1)) zu''
        have hst : ValBound st u'' := valBound_grow (hsteps st (List.of_mem_zip m').2) (by omega)
        apply (StateReady.lift placementsGrow hy'' (readyAdd _ _ hst (constant_bound _ _))).bind
        intro a y₁ u₁ w₁ hy₁ h₁
        apply (StateReady.lift placementsGrow hy₁ (readyMul _ _ (valBound_grow hbit w₁) h₁)).bind
        intro a' y₂ u₂ w₂ hy₂ h₂
        apply (StateReady.lift placementsGrow hy₂ (readyAdd _ _ (constant_bound _ _) h₂)).bind
        intro a'' y₃ u₃ w₃ hy₃ h₃
        exact StateReady.lift placementsGrow hy₃ (readyMul _ _ (valBound_grow hw (by omega)) h₃)
      intro within y'' u'' zu'' hy'' hw
      have hcarry := getD_bound (listBound_grow hbits zu'') (LeanVM.log2Ceil (first :: tail).length)
        (constant_bound 0 _)
      apply (StateReady.lift placementsGrow hy'' (readyMux _ _ _ hcarry (valBound_grow hhp (by omega))
        (valBound_grow hlp (by omega)))).bind
      intro mx y₁ u₁ w₁ hy₁ hmx
      apply (StateReady.lift placementsGrow hy₁ (readyMul _ _ hmx (valBound_grow hw w₁))).bind
      intro p y₂ u₂ w₂ hy₂ hp
      apply (StateReady.lift placementsGrow hy₂ (readyAssertEq _ _ hp
        (valBound_grow (hr block (List.of_mem_zip m).1) (by omega)))).bind
      intro _ y₃ u₃ w₃ hy₃ _
      exact .pure hy₃ ⟨fun v m => valBound_grow (hbits v (List.mem_of_mem_take m)) (by omega),
        valBound_grow hcarry (by omega)⟩
    intro places y₈ t₈ z₈ hy₈ hplaces
    apply (StateReady.modify _ ?_).bind
    · intro _ y₉ t₉ z₉ hy₉ _
      exact .pure hy₉ fun p m => (hplaces p m).grow z₉
    refine ⟨hy₈.kappas, hy₈.above, ?_, hy₈.columns, hy₈.sides, hy₈.pushed⟩
    intro gs mgs group mgroup c
    simp only [Vector.toList_setIfInBounds] at mgs
    rcases List.mem_or_eq_of_mem_set mgs with old | rfl
    · exact hy₈.groups gs old group mgroup c
    rcases List.mem_append.mp mgroup with old | new
    · exact listBound_grow (hy₆.groups groups (Vector.mem_toList_iff.mpr (Vector.mem_of_getElem? hg)) group old c)
        (by omega)
    cases List.mem_singleton.mp new
    match c with
    | ⟨0, _⟩ => exact listBound_grow hlow (by omega)
    | ⟨1, _⟩ => exact listBound_grow hhigh (by omega)

private theorem slotConstant_ready {s : Builder} {P : Placements} (hP : PlacementsBound P s) (block : Block) :
    StateReady PlacementsBound s P (do return block.power = .constant (← liftM block.power.value) :
      StateT Placements Build Bool) (fun _ _ => True) :=
  (StateReady.lift placementsGrow hP (value_ready _ _)).bind fun _ _ _ _ hy _ => .pure hy trivial

/-- The places of bounded blocks keep bounded placements bounded and are bounded. -/
theorem Placements.place_ready (cube : Nat) (blocks : List Block) (top : Nat) {s : Builder} {P : Placements}
    (hP : PlacementsBound P s) (hb : ∀ block ∈ blocks, ValBound block.power s) :
    StateReady PlacementsBound s P (Placements.place cube blocks top)
      (fun places b => ∀ p ∈ places, PlaceBound p b) := by
  unfold Placements.place
  dsimp only
  apply (StateReady.mapList _ hP (B := fun ps b => ∀ p ∈ ps, PlaceBound p b) (fun h z p m => (h p m).grow z)
    ?_).bind
  · intro places y t z hy h
    exact .pure hy fun p m => by obtain ⟨ps, mps, mp⟩ := List.mem_flatten.mp m; exact h ps mps p mp
  intro run mrun y t z hy
  have hrun : ∀ block ∈ run, ValBound block.power t := fun block m => valBound_grow (hb block (by
    rw [← List.flatten_splitBy (fun a b => a.kappa == b.kappa) blocks]
    exact List.mem_flatten.mpr ⟨run, mrun, m⟩)) z
  apply (StateReady.allM _ hy fun block _ y' u _ hy' => slotConstant_ready hy' block).bind; intro c y' t' z' hy' _
  split
  · exact StateReady.mapList _ hy' (B := PlaceBound) (fun h z => h.grow z) fun block m y'' u z'' hy'' =>
      (StateReady.lift placementsGrow hy''
        (exponentBits_ready (valBound_grow (hrun block m) (z'.trans z'')) _ _ _)).bind
        fun _ y₃ _ z₃ hy₃ hbits => .pure hy₃ hbits
  · exact Placements.group_ready cube run top hy' fun b m => valBound_grow (hrun b m) z'

/-- The places of the q_keccak slots keep bounded placements bounded. -/
theorem Placements.placeSlots_ready (slots : List (Nat × Block)) (qkeccak : Block) (width top : Nat) {s : Builder}
    {P : Placements} (hP : PlacementsBound P s) (hs : ∀ x ∈ slots, ValBound x.2.power s)
    (hq : ValBound qkeccak.power s) :
    StateReady PlacementsBound s P (Placements.placeSlots slots qkeccak width top) (fun _ _ => True) := by
  unfold Placements.placeSlots
  apply (StateReady.allM _ hP fun x _ y u _ hy => slotConstant_ready hy x.2).bind
  intro c y t z hy _
  split
  · apply (StateReady.forList _ _ (fun _ _ => True) hy trivial ?_).bind
    · intro _ y' _ _ hy' _
      exact .pure hy' trivial
    rintro ⟨col, block⟩ m _ y' u z' hy' _
    apply (StateReady.lift placementsGrow hy' (exponentBits_ready (valBound_grow (hs _ m) (by omega)) _ _ _)).bind
    intro bits y'' u' z'' hy'' hbits
    apply (StateReady.modify _ (hy''.setColumn col (place := .fixed bits block.kappa) hbits)).bind
    intro _ y₃ _ _ hy₃ _
    exact .pure hy₃ trivial
  have slots (group : Nat) (y : Placements) (u : Builder) (hy : PlacementsBound y u) :
      StateReady PlacementsBound u y (do
        forIn slots PUnit.unit fun x _ => match x with
          | (column, block) => do
            let slot ← liftM (LeanVM.Protocol.Verifier.keccakSlot column)
            let window := (List.range width).map fun m => Val.constant (if slot.testBit m = true then 1 else 0)
            modify fun placements => { placements with
              columns := placements.columns.set column (some (Place.grouped group block.kappa window (.constant 0))) }
            pure (ForInStep.yield PUnit.unit)
        pure () : StateT Placements Build Unit) (fun _ _ => True) := by
    apply (StateReady.forList _ _ (fun _ _ => True) hy trivial ?_).bind
    · intro _ y' _ _ hy' _
      exact .pure hy' trivial
    rintro ⟨col, block⟩ _ _ y' u' _ hy' _
    apply (StateReady.lift placementsGrow hy' (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
    intro slot y'' u'' _ hy'' _
    apply (StateReady.modify _ (hy''.setColumn col (place := Place.grouped group block.kappa
      ((List.range width).map fun m => Val.constant (if slot.testBit m = true then 1 else 0)) (.constant 0))
      ⟨fun v m => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp m; exact constant_bound _ _, constant_bound _ _⟩)).bind
    intro _ y₃ _ _ hy₃ _
    exact .pure hy₃ trivial
  dsimp only
  apply StateReady.get
  apply (StateReady.lift placementsGrow hy (readyOption (P := fun _ _ => True) _ _ fun _ _ => trivial)).bind
  intro place y' t' z' hy' _
  split
  · apply (StateReady.pure (B := fun _ _ => True) hy' trivial).bind; intro group y'' _ _ hy'' _
    exact slots group y'' _ hy''
  · rw [discard_bind]
    apply (Placements.group_ready 0 [qkeccak] top hy' fun b m => by
      cases List.mem_singleton.mp m; exact valBound_grow hq (by omega)).bind
    intro _ y'' _ _ hy'' _
    apply StateReady.get
    apply (StateReady.pure (B := fun _ _ => True) hy'' trivial).bind; intro group y₃ _ _ hy₃ _
    exact slots group y₃ _ hy₃

/-- The placements of a bounded stacking keep the builder ready and are bounded. -/
theorem Placements.new_ready {st : Stacking} {s : Builder} (hst : StackingBound st s) (l : Layout) :
    ReadyStep s (Placements.new st l) PlacementsBound := by
  unfold Placements.new
  dsimp only
  obtain ⟨hstack, _, hdepth, hkappas, hcolumns, hsides⟩ := hst
  apply (StateStep.mapList _ (P := fun (p : Source × List Val) b => ListBound p.2 b)
    (fun h z => listBound_grow h z) ?_).bind
  rotate_left
  · rintro ⟨source, kappa⟩ m b z
    have hk := hkappas source kappa (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp m)
    apply (StateStep.mapList _ (P := ValBound) (fun h z => valBound_grow h z) fun k _ c z' => ?_).bind
    · intro above _ _ _ ha
      exact .pure ha
    split
    · exact .pure (constant_bound _ _)
    split
    · exact .pure (constant_bound _ _)
    exact (readyGet (listBound_grow hk.2.1 (z.trans z')) _).bind fun v _ _ _ hv =>
      readyAdd _ _ (constant_bound _ _) hv
  intro aboveWindow b _ z haw
  have init : PlacementsBound
      { kappas := st.kappas
        aboveWindow := (Std.TreeMap.ofList aboveWindow compare)
        groups := #v[[], [], []]
        columns := List.replicate st.columns.length none
        sides := #v[#v[[], []], #v[[], []], #v[[], []]]
        pushed := none } b :=
    ⟨fun source kappa e => let ⟨a, c, d⟩ := hkappas source kappa e
      ⟨a.grow z, listBound_grow c z, valBound_grow d z⟩, fun _ _ e => ofList_value (P := fun a => ListBound a b)
      (ys := aboveWindow) haw e, by simp, by simp, fun v mv places mp place m => by
        simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, or_self] at mv
        subst mv
        simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false, or_self] at mp
        subst mp
        simp at m, by simp⟩
  have blocks : ∀ x ∈ st.columns.zipIdx.filterMap (fun x => Option.map (fun b => (x.2, b)) x.1),
      ValBound x.2.power b := by
    intro x m
    obtain ⟨⟨c, i⟩, mc, e⟩ := List.mem_filterMap.mp m
    obtain ⟨block, hb, rfl⟩ := Option.map_eq_some_iff.mp e
    exact valBound_grow (hcolumns c (List.fst_mem_of_mem_zipIdx mc) block hb) z
  apply StateStep.bind (show StateReady PlacementsBound b _ _ (fun _ _ => True) from ?_)
  · rintro ⟨_, P'⟩ _ _ _ ⟨hP', _⟩
    exact .pure hP'
  apply (Placements.place_ready _ _ _ init fun block m => by
    obtain ⟨x, mx, rfl⟩ := List.mem_map.mp m
    rw [List.partition_eq_filter_filter] at mx
    exact blocks x (List.mem_filter.mp mx).1).bind
  intro places y t z₁ hy hplaces
  apply (StateReady.forList _ _ (fun _ _ => True) hy trivial ?_).bind
  rotate_left
  · rintro ⟨⟨column, _⟩, place⟩ m _ y' u z' hy' _
    apply (StateReady.modify _ (hy'.setColumn column ((hplaces place (List.of_mem_zip m).2).grow z'))).bind
    intro _ y'' _ _ hy'' _
    exact .pure hy'' trivial
  intro _ y₁ t₁ z₂ hy₁ _
  apply (StateReady.lift placementsGrow hy₁ (readyOption
    (P := fun q _ => st.columns[LeanVM.Protocol.Verifier.qkeccak]?.join = some q) _ _ fun _ e => e)).bind
  intro qk y₂ t₂ z₃ hy₂ hqk
  have hq : ValBound qk.power t₂ := by
    cases found : st.columns[LeanVM.Protocol.Verifier.qkeccak]? with
    | none => simp [found] at hqk
    | some column =>
      have e : column = some qk := by simpa [found] using hqk
      subst e
      exact valBound_grow (hcolumns _ (List.mem_of_getElem? found) qk rfl) (by omega)
  apply (Placements.placeSlots_ready _ _ _ _ hy₂ (fun x m => by
    rw [List.partition_eq_filter_filter] at m
    exact valBound_grow (blocks x (List.mem_filter.mp m).1) (by omega)) hq).bind
  intro _ y₃ t₃ z₄ hy₃ _
  have side (k : Fin 2) {y : Placements} {u : Builder} (zu : b.values.size ≤ u.values.size)
      (hy : PlacementsBound y u) (cube top tables : Nat) :
      StateReady PlacementsBound u y (do
        guard (tables ≤ st.sides[k].length)
        let framework ← Placements.place cube st.sides[k] top
        pure #v[framework.take (st.sides[k].length - tables), framework.drop (st.sides[k].length - tables)] :
          StateT Placements Build _) (fun v c => ∀ side ∈ v.toList, ∀ place ∈ side, PlaceBound place c) := by
    apply (StateReady.guard _ hy).bind; intro _ y' u' z' hy' _
    apply (Placements.place_ready _ _ _ hy' fun block m => valBound_grow (hsides _ (Vector.mem_toList_iff.mpr
      (Vector.getElem_mem k.2)) block m) (by omega)).bind
    intro fw y'' u'' _ hy'' hfw
    refine .pure hy'' fun v mv place mp => ?_
    simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mv
    rcases mv with rfl | rfl
    · exact hfw place (List.mem_of_mem_take mp)
    · exact hfw place (List.mem_of_mem_drop mp)
  apply (side 0 (by omega) hy₃ _ _ _).bind; intro push y₄ t₄ z₅ hy₄ hpush
  apply (side 1 (by omega) hy₄ _ _ _).bind; intro count y₅ t₅ z₆ hy₅ hcount
  refine StateReady.modify _ ⟨hy₅.kappas, hy₅.above, hy₅.groups, hy₅.columns, fun v mv places mp place m => ?_,
    hy₅.pushed⟩
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at mv
  rcases mv with rfl | rfl | rfl
  · exact (hpush places mp place m).grow z₆
  · exact (hpush places mp place m).grow z₆
  · exact hcount places mp place m

end VerifierCircuit.Proof
