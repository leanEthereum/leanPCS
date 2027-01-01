module

public import VerifierCircuit.Proof.StackUPlaceReplayPlace
import Mathlib.Data.List.ReduceOption
import Mathlib.Data.List.SplitBy
import Batteries.Control.Lemmas

/-! # The honest places of the slots of q_keccak

`Placements.placeSlots` records for any hints where the slots are all fixed at constant powers, or else where the
group of q_keccak fits the stack (`placeSlots_honestly`). It keeps the stack in shape (`StackKept`). Each place of a
column fits the stack, each group that it appends fits the stack, and q_keccak keeps its place.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow keccakSlot qkeccak)

attribute [local instance] lexOrd

/-- `Q` is `P` with groups that fit the stack of `top` coordinates appended to the stack and with other columns. Each
place of a column of `Q` fits the stack, and the column of q_keccak has a place. -/
def StackKept (P : Placements) (top : Nat) (Q : Placements) : Prop :=
  (∃ more cols, Q = { P with groups := P.groups.set 0 (P.groups[0] ++ more), columns := cols } ∧
    ∀ group ∈ more, GroupShape P top group) ∧
  (∀ place ∈ Q.columns.reduceOption, PlaceShape Q 0 top place) ∧ (Q.columns[qkeccak]?.join).isSome

/-- A column that has a place keeps a place after another column is set. -/
theorem join_isSome_set {l : List (Option Place)} {c i : Nat} {place : Place} (h : (l[c]?.join).isSome) :
    ((l.set i (some place))[c]?.join).isSome := by
  by_cases e : i = c
  · subst e
    have lt : i < l.length := by
      by_contra no
      rw [List.getElem?_eq_none (by omega)] at h
      simp at h
    simp [List.getElem?_set_self lt]
  · rw [List.getElem?_set_ne e]
    exact h

/-- A column set to a place that fits the stack keeps the stack in shape. -/
theorem StackKept.setColumn {P Q : Placements} {top : Nat} (h : StackKept P top Q) (column : Nat) {place : Place}
    (hp : PlaceShape Q 0 top place) : StackKept P top { Q with columns := Q.columns.set column (some place) } := by
  obtain ⟨⟨more, cols, rfl, hmore⟩, shapes, qk⟩ := h
  refine ⟨⟨more, _, rfl, hmore⟩, fun p mem => ?_, join_isSome_set qk⟩
  rcases List.mem_or_eq_of_mem_set (List.reduceOption_mem_iff.mp mem) with old | new
  · exact shapes p (List.reduceOption_mem_iff.mpr old)
  · cases new
    exact hp

/-- A group that fits the stack appended to the stack keeps the stack in shape. -/
theorem StackKept.appendGroup {P Q : Placements} {top : Nat} (h : StackKept P top Q) {group : Group}
    (hg : GroupShape P top group) :
    StackKept P top { Q with groups := Q.groups.set 0 (Q.groups[0] ++ [group]) } := by
  obtain ⟨⟨more, cols, rfl, hmore⟩, shapes, qk⟩ := h
  refine ⟨⟨more ++ [group], cols, by simp, fun g mem => ?_⟩, fun p mem => (shapes p mem).mono rfl rfl ?_, qk⟩
  · rcases List.mem_append.mp mem with mem | mem
    · exact hmore g mem
    · rw [List.mem_singleton.mp mem]
      exact hg
  · simp

/-- A place of the columns after places are set is an old place or a set place. -/
theorem mem_foldlSet {xs : List ((Nat × Block) × Place)} {cols : List (Option Place)} {place : Place}
    (h : place ∈ (xs.foldl (fun cols x => cols.set x.1.1 (some x.2)) cols).reduceOption) :
    place ∈ cols.reduceOption ∨ place ∈ xs.map Prod.snd := by
  induction xs generalizing cols with
  | nil => exact .inl h
  | cons x xs ih =>
    rcases ih h with old | new
    · rcases List.mem_or_eq_of_mem_set (List.reduceOption_mem_iff.mp old) with old | e
      · exact .inl (List.reduceOption_mem_iff.mpr old)
      · cases e
        exact .inr (by simp)
    · exact .inr (List.mem_cons_of_mem _ new)

/-- A column that has a place, or that is set, has a place after places are set. -/
theorem foldlSet_isSome {xs : List ((Nat × Block) × Place)} {cols : List (Option Place)} {c : Nat}
    (lt : c < cols.length) (h : (cols[c]?.join).isSome ∨ ∃ x ∈ xs, x.1.1 = c) :
    ((xs.foldl (fun cols x => cols.set x.1.1 (some x.2)) cols)[c]?.join).isSome := by
  induction xs generalizing cols with
  | nil =>
    rcases h with h | ⟨_, h, _⟩
    · exact h
    · cases h
  | cons x xs ih =>
    refine ih (by rw [List.length_set]; exact lt) ?_
    rcases h with h | ⟨y, hy, e⟩
    · exact .inl (join_isSome_set h)
    · rcases List.mem_cons.mp hy with rfl | hy
      · subst e
        simp [List.getElem?_set_self lt]
      · exact .inr ⟨y, hy, e⟩

/-- A block of a list lies in a run of the list. -/
theorem run_of_mem {l : List Block} {b : Block} (h : b ∈ l) :
    ∃ run ∈ l.splitBy (fun a b => a.kappa == b.kappa), b ∈ run := by
  rw [← List.flatten_splitBy (fun a b : Block => a.kappa == b.kappa) l] at h
  exact List.mem_flatten.mp h

/-- The slots that take group `group` of the stack. The place of each holds the group with the bits of its slot as the
window. -/
private theorem groupedSlots_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop}
    {P Q : Placements} {top : Nat} (hQ : PlacementsBound Q s) (kept : StackKept P top Q) (slots : List (Nat × Block))
    (group width : Nat) (slotsSome : ∀ x ∈ slots, (keccakSlot x.1).isSome)
    (hg : group < (Q.groups[0]?.getD []).length)
    (kappas : ∀ x ∈ slots, (∃ above, Q.aboveWindow[x.2.kappa]? = some above) ∧
      ∃ k, Q.kappas[x.2.kappa]? = some k ∧ k.oneHot.high + width ≤ top) :
    Honestly s ((do
        forIn slots PUnit.unit fun x _ => match x with
          | (column, block) => do
            let slot ← liftM (keccakSlot column)
            let window := (List.range width).map fun m => Val.constant (if slot.testBit m = true then 1 else 0)
            modify fun placements => { placements with
              columns := placements.columns.set column (some (Place.grouped group block.kappa window (.constant 0))) }
            pure (ForInStep.yield PUnit.unit)
        pure () : StateT Placements Build Unit).run Q)
      (fun r t => PlacementsBound r.2 t ∧ StackKept P top r.2) (fun _ _ => True) pre := by
  refine Honestly.stateSeq (Honestly.stateLoop slots _ (fun _ Q' t => PlacementsBound Q' t ∧ StackKept P top Q' ∧
      Q'.groups = Q.groups ∧ Q'.kappas = Q.kappas ∧ Q'.aboveWindow = Q.aboveWindow) hs ⟨hQ, kept, rfl, rfl, rfl⟩
    fun done x rest Q' q split hq _ ⟨hQ', kept', eg, ek, ea⟩ => ?_)
    fun r t ht _ ⟨hb, kept'', _⟩ => Honestly.pure ht ⟨hb, kept''⟩ fun _ _ _ => trivial
  obtain ⟨column, block⟩ := x
  have hx : (column, block) ∈ slots := by rw [split]; simp
  obtain ⟨slot, hslot⟩ := Option.isSome_iff_exists.mp (slotsSome _ hx)
  refine Honestly.stateOption hslot ?_
  dsimp only
  simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
  obtain ⟨⟨above, ha⟩, k, hk, fits⟩ := kappas _ hx
  refine Honestly.pure hq ⟨rfl, hQ'.setColumn column ⟨fun v hv => ?_, constant_bound 0 q⟩,
    kept'.setColumn column ⟨by rw [eg]; exact hg, ⟨above, by rw [ea]; exact ha⟩, k, by rw [ek]; exact hk,
      by simpa using fits⟩, eg, ek, ea⟩ fun _ _ _ => trivial
  obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
  exact constant_bound _ q

/-- `Placements.placeSlots` keeps the stack in shape. It records for any hints where each slot has a known column of
q_keccak, q_keccak has a place, and either each power of the slots is a constant `x^index` with the index below `2^top`
and a known kappa, or else q_keccak fits a group of its own, a constant power of q_keccak is `x^index` and the kappa of
each slot has a window above whose top keeps the bits of the slot in the stack. Its checks hold where the windows above
and the steps read their honest values and the power of q_keccak reads `x^index`. -/
theorem placeSlots_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {P : Placements}
    (hPb : PlacementsBound P s) (slots : List (Nat × Block)) (qk : Block) (width top : Nat)
    (columns : ∀ place ∈ P.columns.reduceOption, PlaceShape P 0 top place) (qkSome : (P.columns[qkeccak]?.join).isSome)
    (aboves : ∀ (source : Source) (kappa : Kappa), P.kappas[source]? = some kappa →
      ∃ above, P.aboveWindow[source]? = some above ∧ top ≤ above.length)
    (slotsSome : ∀ x ∈ slots, (keccakSlot x.1).isSome) (qkPower : ValBound qk.power s)
    (qkConstant : qk.power.cells = none → qk.power = .constant (gpow qk.index))
    (fixed : (∀ x ∈ slots, x.2.power.cells = none) → ∀ x ∈ slots,
      x.2.power = .constant (gpow x.2.index) ∧ x.2.index < 2 ^ top ∧ ∃ k, P.kappas[x.2.kappa]? = some k)
    (grouped : (∃ x ∈ slots, x.2.power.cells.isSome) → GroupFits P.kappas top [qk] ∧
      ∀ x ∈ slots, ∃ k, P.kappas[x.2.kappa]? = some k ∧ k.oneHot.high + width ≤ top)
    (values : ∀ w, Agrees w s → pre w → KappasHonest w P ∧ eval w qk.power = gpow qk.index) :
    Honestly s ((Placements.placeSlots slots qk width top).run P)
      (fun r t => PlacementsBound r.2 t ∧ StackKept P top r.2) (fun _ _ => True) pre := by
  have kept : StackKept P top P := ⟨⟨[], P.columns, by simp, by simp⟩, columns, qkSome⟩
  unfold Placements.placeSlots
  refine Honestly.stateQuiet (allConstant_run (fun x : Nat × Block => x.2) slots P s) ?_
  split
  · rename_i hall
    have none : ∀ x ∈ slots, x.2.power.cells = none := fun x hx => by
      simpa using List.all_eq_true.mp hall x hx
    refine Honestly.stateSeq (Honestly.stateLoop slots _ (fun _ Q t => PlacementsBound Q t ∧ StackKept P top Q ∧
        Q.kappas = P.kappas ∧ Q.aboveWindow = P.aboveWindow) hs ⟨hPb, kept, rfl, rfl⟩
      fun done x rest Q q split hq _ ⟨hQ, kept', ek, ea⟩ => ?_)
      fun r t ht _ ⟨hb, kept'', _⟩ => Honestly.pure ht ⟨hb, kept''⟩ fun _ _ _ => trivial
    obtain ⟨column, block⟩ := x
    have hx : (column, block) ∈ slots := by rw [split]; simp
    obtain ⟨hpow, lt, k, hk⟩ := fixed none _ hx
    obtain ⟨above, ha, alen⟩ := aboves _ _ hk
    refine Honestly.liftSeq (Honestly.ofQuiet (B := fun bits _ => bits = (List.range top).map fun k =>
        Val.constant (if block.index.testBit k then 1 else 0)) (R := fun _ _ => True) hq
      (by rw [hpow]; exact exponentBits_constant 0 top lt q) rfl fun _ _ _ => trivial) fun bits q' hq' kq' hbits => ?_
    subst hbits
    simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
    have hbits : ListBound ((List.range top).map fun k => Val.constant (if block.index.testBit k then 1 else 0)) q' :=
      fun v hv => by
        obtain ⟨m, -, rfl⟩ := List.mem_map.mp hv
        exact constant_bound _ q'
    exact Honestly.pure hq' ⟨rfl, (hQ.grow kq'.size).setColumn column hbits,
      kept'.setColumn column ⟨by simp, above, by rw [ea]; exact ha, alen⟩, ek, ea⟩ fun _ _ _ => trivial
  · rename_i hall
    have cells : ∃ x ∈ slots, x.2.power.cells.isSome := by
      by_contra no
      refine hall (List.all_eq_true.mpr fun x hx => ?_)
      simpa using fun h => no ⟨x, hx, h⟩
    obtain ⟨qkFits, slotKappas⟩ := grouped cells
    have slotFits : ∀ x ∈ slots, (∃ above, P.aboveWindow[x.2.kappa]? = some above) ∧
        ∃ k, P.kappas[x.2.kappa]? = some k ∧ k.oneHot.high + width ≤ top := fun x hx => by
      obtain ⟨k, hk, fits⟩ := slotKappas x hx
      obtain ⟨above, ha, -⟩ := aboves _ _ hk
      exact ⟨⟨above, ha⟩, k, hk, fits⟩
    obtain ⟨place, hplace⟩ := Option.isSome_iff_exists.mp qkSome
    refine Honestly.stateGet (Honestly.stateOption hplace ?_)
    have mem : place ∈ P.columns.reduceOption :=
      List.reduceOption_mem_iff.mpr (List.mem_of_getElem? (Option.join_eq_some_iff.mp hplace))
    cases place with
    | grouped g kappa window carry =>
      dsimp only
      rw [pure_bind]
      have hg : g < (P.groups[0]?.getD []).length := (columns _ mem).1
      exact groupedSlots_honestly hs hPb kept slots g width slotsSome hg slotFits
    | fixed bits kappa =>
      dsimp only
      rw [discard_bind, StateT.run_bind]
      obtain ⟨o, hk, lowValue, valueHigh, stepOne, fits, firstFits, aligned, indices⟩ := qkFits
      obtain ⟨above, ha, alen⟩ := aboves _ _ hk
      refine (group_honestly hs hPb (by decide) qk [] hk ha (by omega) lowValue valueHigh stepOne fits
        firstFits aligned indices (by simpa using qkConstant) (by simpa using qkPower) fun w hw hp => ?_).seq
        fun r t ht kt ⟨hQ, ⟨low, high, lowLen, highLen, eQ⟩, _⟩ => ?_
      · obtain ⟨kappasHonest, qkHonest⟩ := values w hw hp
        exact ⟨(kappasHonest _ _ _ hk ha).1, (kappasHonest _ _ _ hk ha).2, by simpa using qkHonest⟩
      obtain ⟨places, Q⟩ := r
      dsimp only at hQ eQ ⊢
      subst eQ
      refine Honestly.stateGet ?_
      simp only [pure_bind]
      have kept' := kept.appendGroup (group := ⟨qk.kappa, log2Ceil (([] : List Block).length + 1), #v[low, high]⟩)
        ⟨⟨above, ha, alen⟩, lowLen, highLen⟩
      refine groupedSlots_honestly ht hQ kept' slots _ width slotsSome ?_ slotFits
      simp

end VerifierCircuit.Proof
