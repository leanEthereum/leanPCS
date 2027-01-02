module

public import VerifierCircuit.Proof.WhirLevelU
public import VerifierCircuit.Proof.SizesUOrderStep
import Batteries.Control.Lemmas

/-! # The selections of the ladder by the stack log and the rate

`Ladder.pick` selects a value of each config by the rate in each row and then by the stack log. A satisfying
assignment reads it as the value of the config that the one-hots select (`Ladder.pick_checked`). The masks read as
`[j < count]` of that config (`Ladder.masks_checked`), and `Ladder.select` reads as its vector followed by zeros
(`Ladder.select_checked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder bit)

/-- `x` reads as `value c` at each config `c` that the one-hots of the stack log and the rate select. -/
def PickReads (w : Word → UInt64) (ladder : Ladder) (x : Val) (value : Config → Val) : Prop :=
  ∀ k r c, OneHotReads w ladder.stack k → OneHotReads w ladder.rate r → configAt ladder k r = some c →
    eval w x = eval w (value c)

/-- `select` of values that are all `v` gives `v`. -/
theorem OneHot.select_same {o : OneHot} {values : List Val} {v x : Val} {s t : Builder}
    (run : (o.select values).run s = some (x, t)) (same : ∀ y ∈ values, y = v) : x = v := by
  unfold OneHot.select at run
  by_cases len : values.length = o.entries.length
  · simp only [len, guard_true, pure_bind] at run
    match values, same, run with
    | [], _, run => exact absurd run (by simp [StateT.run_failure])
    | first :: rest, same, run =>
      have all : (first :: rest).all (· = first) = true := List.all_eq_true.mpr fun y hy => by
        simp [same y hy, same first List.mem_cons_self]
      simp only [all, ite_true] at run
      cases run
      exact same _ List.mem_cons_self
  · simp [len, StateT.run_failure] at run

/-- The bit of a condition reads as `1` or `0`. -/
theorem eval_bit (w : Word → UInt64) (condition : Bool) : eval w (bit condition) = if condition then 1 else 0 := by
  unfold bit; split <;> simp [eval_constant]

theorem bit_valBound (condition : Bool) (b : Builder) : ValBound (bit condition) b := by
  unfold bit; split <;> exact constant_bound _ _

private theorem map_eq_of_forall₂ {α β γ : Type} {f : α → γ} {g : β → γ} {R : α → β → Prop}
    (h : ∀ a b, R a b → g b = f a) : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ys.map g = xs.map f
  | _, _, .nil => rfl
  | _, _, .cons r rest => by rw [List.map_cons, List.map_cons, h _ _ r, map_eq_of_forall₂ h rest]

/-- A satisfying assignment reads the value of the class among `value c` of the configs as the value at the config
that the one-hots select. Where each config has the value `v`, the selection is `v`. -/
theorem Ladder.pick_checked {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) {value : Config → Val}
    (hv : ∀ c ∈ ladder.configs.flatten, ValBound (value c) s) :
    Checked s (ladder.pick value) (fun x b => ValBound x b ∧ ∀ v, (∀ c ∈ ladder.configs.flatten, value c = v) → x = v)
      (fun w x => PickReads w ladder x value) := by
  let RateReads := fun (w : Word → UInt64) (row : List Val) (x : Val) =>
    ∀ r, OneHotReads w ladder.rate r → eval w x = eval w (row.getD (r - ladder.rate.low) default)
  let Same := fun (v : Val) => ∀ c ∈ ladder.configs.flatten, value c = v
  unfold Ladder.pick
  refine Checked.seq (Checked.loop ladder.configs (([] : List (List Val × Val)), (#[] : Array Val)) _
    (fun pre st b => s.values.size ≤ b.values.size ∧ (∀ q ∈ st.1, ValBound q.2 b) ∧ ListBound st.2.toList b ∧
      ∀ v, Same v → (∀ q ∈ st.1, q.2 = v) ∧ ∀ x ∈ st.2.toList, x = v)
    (fun w pre st => (∀ q ∈ st.1, RateReads w q.1 q.2) ∧
      List.Forall₂ (fun row x => RateReads w (row.map value) x) pre st.2.toList)
    hs ⟨Nat.le_refl _, by simp, by simp [ListBound], fun _ _ => ⟨by simp, by simp⟩⟩ (fun _ _ => ⟨by simp, by simp⟩)
    ?_) fun st t ht _ ⟨sz, _, hat, same⟩ => ?_
  · rintro pre row rest ⟨rows, atStack⟩ q split hq ⟨sq, hrows, hat, same⟩
    have inside : row ∈ ladder.configs := by rw [split]; simp
    have rowBound : ListBound (row.map value) q := by
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
      exact valBound_grow (hv c (List.mem_flatten.mpr ⟨row, inside, hc⟩)) sq
    have rowSame : ∀ v, Same v → ∀ y ∈ row.map value, y = v := by
      intro v hv y hy
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hy
      exact hv c (List.mem_flatten.mpr ⟨row, inside, hc⟩)
    dsimp only
    split
    · rename_i fst selected found
      have mem := List.mem_of_find?_eq_some found
      have key : fst = row.map value := by simpa using List.find?_some found
      refine Checked.pure hq ⟨_, rfl, sq, hrows, ?_, fun v hv => ⟨(same v hv).1, ?_⟩⟩ fun w _ ⟨hr, hf⟩ =>
        ⟨_, rfl, hr, ?_⟩
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hat x) fun e => e ▸ hrows _ mem
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim ((same v hv).2 x) fun e => e ▸ (same v hv).1 _ mem
      · rw [Array.toList_push]
        exact List.rel_append hf (.cons (key ▸ hr _ mem) .nil)
    · refine Checked.seq ((oneHot_select_reads hq (hra.grow sq) rowBound).withFact
        (F := fun x _ => ∀ v, Same v → x = v) fun run v hv => OneHot.select_same run (rowSame v hv))
        fun selected u hu qu ⟨hsel, selSame⟩ => ?_
      refine Checked.pure hu ⟨_, rfl, sq.trans qu, ?_, ?_, fun v hv => ⟨?_, ?_⟩⟩ fun w _ reads ⟨hr, hf⟩ =>
        ⟨_, rfl, ?_, ?_⟩
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx => valBound_grow (hrows x hx) qu) fun e => e ▸ hsel
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun hx => valBound_grow (hat x hx) qu) fun e => e ▸ hsel
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim ((same v hv).1 x) fun e => e ▸ selSame v hv
      · intro x hx
        rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim ((same v hv).2 x) fun e => e ▸ selSame v hv
      · intro x hx
        rw [List.mem_append, List.mem_singleton] at hx
        exact hx.elim (hr x) fun e => e ▸ reads
      · rw [Array.toList_push]
        exact List.rel_append hf (.cons reads .nil)
  · refine ((oneHot_select_reads ht (hst.grow sz) hat).withFact
      (F := fun x _ => ∀ v, Same v → x = v) fun run v hv => OneHot.select_same run (same v hv).2).imp
      (fun _ _ _ _ h => h) fun w x _ reads ⟨_, hf⟩ k r c hk hr hc => ?_
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨y, hy, ry⟩ := forall₂_getElem? hf hrow
    rw [reads k hk, List.getD_eq_getElem?_getD, hy, Option.getD_some, ry r hr, List.getD_eq_getElem?_getD,
      List.getElem?_map, hc]
    rfl

/-- A satisfying assignment reads the masks as `[j < count c]` of the config `c` that the one-hots select, for each `j`
below the largest count. A config with no count reads as ones. A mask that is one at each config is the constant one.
-/
theorem Ladder.masks_checked {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (count : Config → Option Nat) :
    Checked s (ladder.masks count)
      (fun m b => ListBound m b ∧ m.length = (ladder.configs.flatten.filterMap count).max?.getD 0 ∧
        ∀ j x, m[j]? = some x → (∀ c ∈ ladder.configs.flatten, j < (count c).getD m.length) → x = .constant 1)
      (fun w m => ∀ k r c, OneHotReads w ladder.stack k → OneHotReads w ladder.rate r → configAt ladder k r = some c →
        m.map (eval w) = ones m.length ((count c).getD m.length)) := by
  unfold Ladder.masks
  dsimp only
  generalize (ladder.configs.flatten.filterMap count).max?.getD 0 = largest
  refine (Checked.mapM₂ _ (fun j x b => ValBound x b ∧
      ((∀ c ∈ ladder.configs.flatten, j < (count c).getD largest) → x = .constant 1))
    (fun w j x => PickReads w ladder x fun c => bit (decide (j < (count c).getD largest)))
    (fun _ _ _ _ h g => ⟨valBound_grow h.1 g, h.2⟩) _ hs fun j _ t ht st =>
      (Ladder.pick_checked ht (hst.grow st) (hra.grow st) fun c _ => bit_valBound _ _).imp
        (fun _ _ _ _ h => ⟨h.1, fun all => h.2 _ fun c hc => by simp [all c hc, bit]⟩) fun _ _ _ h => h).imp
    (fun m t _ _ each => ?_) fun w m _ reads k r c hk hr hc => ?_
  · have len : m.length = largest := by simpa using each.length_eq.symm
    refine ⟨fun x hx => ?_, len, fun j x hx all => ?_⟩
    · obtain ⟨j, -, rx⟩ := forall₂_mem each hx
      exact rx.1
    · obtain ⟨y, hy, rx⟩ := forall₂_getElem? each.flip hx
      have hj : j < largest := by have := (List.getElem?_eq_some_iff.mp hx).1; omega
      rw [List.getElem?_range hj, Option.some.injEq] at hy
      subst hy
      exact rx.2 (len ▸ all)
  have len : m.length = largest := by simpa using reads.length_eq.symm
  rw [len, ones]
  exact map_eq_of_forall₂ (fun j x h => by rw [h k r c hk hr hc, eval_bit]; simp) reads

/-- A satisfying assignment reads the vector of the class as `candidate c` of the config `c` that the one-hots select,
followed by zeros up to the largest stack log. -/
theorem Ladder.select_checked {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) {candidate : Config → List Val}
    (hc : ∀ c ∈ ladder.configs.flatten, ListBound (candidate c) s) :
    Checked s (ladder.select candidate) (fun p b => ListBound p b ∧ p.length = ladder.stack.high)
      (fun w p => ∀ k r c, OneHotReads w ladder.stack k → OneHotReads w ladder.rate r → configAt ladder k r = some c →
        (candidate c).length ≤ ladder.stack.high → PointReads w p ((candidate c).map (eval w))) := by
  unfold Ladder.select
  refine (Checked.mapM _ ValBound (fun w i x => PickReads w ladder x fun c => (candidate c).getD i (.constant 0))
    (fun _ _ _ h g => valBound_grow h g) _ hs fun i _ t ht st =>
      (Ladder.pick_checked ht (hst.grow st) (hra.grow st) fun c m => ?_).imp
        (fun _ _ _ _ h => h.1) fun _ _ _ h => h).imp
    (fun p t _ _ ⟨len, hb⟩ => ⟨hb, by simpa using len⟩) fun w p _ reads k r c hk hr hc fits => ?_
  · rw [List.getD_eq_getElem?_getD]
    cases e : (candidate c)[i]? with
    | none => exact constant_bound _ _
    | some x => exact valBound_grow (hc c m x (List.mem_of_getElem? e)) st
  have len : p.length = ladder.stack.high := by simpa using reads.length_eq.symm
  refine ⟨by simpa [len] using fits, ?_⟩
  rw [map_eq_of_forall₂ (fun i x h => h k r c hk hr hc) reads, len]
  refine List.ext_getElem (by simp; omega) fun i h₁ h₂ => ?_
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  by_cases hi : i < (candidate c).length
  · rw [List.getElem_append_left (by simpa using hi), List.getElem?_eq_getElem hi]
    simp
  · rw [List.getElem_append_right (by simpa using hi), List.getElem?_eq_none (by omega)]
    simp [eval_constant]

end VerifierCircuit.Proof
