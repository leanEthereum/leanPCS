module

public import VerifierCircuit.Proof.StackUPlaceReplayBlock
import VerifierCircuit.Proof.StackUGroup
import Mathlib.Tactic.Ring
import Batteries.Control.Lemmas
import LeanPcs.Field

/-! # The honest group of a run of blocks

`Placements.group` records for any hints where its run fits its cube (`group_honestly`). Each check of a candidate bit
holds where the window above reads `[k ≥ v]`, and the check of each block holds where its power reads `x^index`, since
the index of the `j`-th block is `U_c + W 2^v` for the candidate `U_c` and the window `W` of its position.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open LeanVM.Protocol.Verifier (gpow prodE)

/-- The index of the `j`-th block of a run from `index` in blocks of `2^v` words is `U_c + W 2^v`. The position
`start % 2^w + j` gives the window `W` and the carry `c`, and `U_c` holds `start >>> w + c` above them. -/
private theorem group_index {index v w j : Nat} (aligned : 2 ^ v ∣ index) :
    (index >>> v >>> w + (index >>> v % 2 ^ w + j) / 2 ^ w) * 2 ^ (v + w) +
      (index >>> v % 2 ^ w + j) % 2 ^ w * 2 ^ v = index + j * 2 ^ v := by
  have e1 := Nat.div_add_mod (index >>> v % 2 ^ w + j) (2 ^ w)
  have e3 := Nat.div_add_mod (index >>> v) (2 ^ w)
  have e4 : index >>> v * 2 ^ v = index := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_mul_cancel aligned
  rw [Nat.shiftRight_eq_div_pow (index >>> v) w, pow_add]
  calc _ = 2 ^ v * (2 ^ w * (index >>> v / 2 ^ w) + (2 ^ w * ((index >>> v % 2 ^ w + j) / 2 ^ w) +
        (index >>> v % 2 ^ w + j) % 2 ^ w)) := by ring
    _ = 2 ^ v * ((2 ^ w * (index >>> v / 2 ^ w) + index >>> v % 2 ^ w) + j) := by rw [e1]; ring
    _ = index >>> v * 2 ^ v + j * 2 ^ v := by rw [e3]; ring
    _ = _ := by rw [e4]

/-- An element of a list zipped with the positions from `o` sits at its index `j` and position `o + j`. -/
private theorem mem_zip_range' {α : Type} {l : List α} {o : Nat} {x : α × Nat}
    (h : x ∈ l.zip (List.range' o l.length)) : ∃ j, l[j]? = some x.1 ∧ x.2 = o + j := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨h1, h2⟩ := List.getElem?_zip_eq_some.mp hj
  refine ⟨j, h1, ?_⟩
  have lt : j < l.length := (List.getElem?_eq_some_iff.mp h1).1
  rw [List.getElem?_range' lt] at h2
  simpa using (Option.some.inj h2).symm

/-- Places related to a run zipped with positions are related to the run. -/
private theorem forall₂_zip_fst {α β γ : Type} {R : γ → Prop} {l : List α} {m : List β} {r : List γ}
    (h : List.Forall₂ (fun _ y => R y) (l.zip m) r) (len : l.length ≤ m.length) :
    List.Forall₂ (fun _ y => R y) l r := by
  have h' : List.Forall₂ (fun (_ : α) y => R y) ((l.zip m).map Prod.fst) r := List.forall₂_map_left_iff.mpr h
  rwa [List.map_fst_zip len] at h'

/-- `Placements.group` appends one group to cube `cube` and gives one bounded grouped place for each block of the run,
whose window has `log2Ceil` of the run length bits. It records for any hints where the kappa of the run has
`low ≤ value ≤ high`, a window above that covers `high` and a step that is not the constant 1, and where the blocks lie
at consecutive multiples of `2^value` from an index below `2^top` with `high + log2Ceil` of the run length at most
`top`. A constant power of a block is `x^index`. Its checks hold where the window above reads `[k ≥ value]`, the step
reads `x^(2^value)` and the power of each block reads `x^index`. -/
theorem group_honestly {s : Builder} (hs : Allocated s) {pre : (Word → UInt64) → Prop} {P : Placements}
    (hPb : PlacementsBound P s) {cube : Nat} (hcube : cube < 3) (first : Block) (rest : List Block)
    {top : Nat} {kappa : Kappa} (hk : P.kappas[first.kappa]? = some kappa) {above : List Val}
    (ha : P.aboveWindow[first.kappa]? = some above) (aboveLength : kappa.oneHot.high ≤ above.length)
    (lowValue : kappa.oneHot.low ≤ kappa.oneHot.value) (valueHigh : kappa.oneHot.value ≤ kappa.oneHot.high)
    (stepOne : kappa.step ≠ .constant 1) (fits : kappa.oneHot.high + log2Ceil (rest.length + 1) ≤ top)
    (firstFits : first.index < 2 ^ top) (aligned : 2 ^ kappa.oneHot.value ∣ first.index)
    (indices : ∀ j b, (first :: rest)[j]? = some b → b.index = first.index + j * 2 ^ kappa.oneHot.value)
    (constants : ∀ b ∈ first :: rest, b.power.cells = none → b.power = .constant (gpow b.index))
    (powers : ∀ b ∈ first :: rest, ValBound b.power s)
    (values : ∀ w, Agrees w s → pre w →
      above.map (eval w) = (List.range above.length).map (fun k => if kappa.oneHot.value ≤ k then 1 else 0) ∧
      eval w kappa.step = gpow (2 ^ kappa.oneHot.value) ∧ ∀ b ∈ first :: rest, eval w b.power = gpow b.index) :
    Honestly s ((Placements.group cube (first :: rest) top).run P)
      (fun r t => PlacementsBound r.2 t ∧ (∃ low high : List Val, low.length = top ∧
          (high = [] ∨ high.length = top + 1) ∧ r.2 = { P with groups := (P.groups.set cube
            (P.groups[cube] ++ [⟨first.kappa, log2Ceil (rest.length + 1), #v[low, high]⟩])) }) ∧
        List.Forall₂ (fun _ place => PlaceBound place t ∧ ∃ window carry,
          place = .grouped P.groups[cube].length first.kappa window carry ∧
            window.length = log2Ceil (rest.length + 1)) (first :: rest) r.1)
      (fun _ _ => True) pre := by
  obtain ⟨o, mask, step⟩ := kappa
  dsimp only at aboveLength lowValue valueHigh stepOne fits aligned indices values
  unfold Placements.group
  refine Honestly.stateGet (Honestly.stateOption hk ?_)
  refine Honestly.stateGet (Honestly.stateOption ha ?_)
  dsimp -zeta only
  extract_lets width start candidate carried
  have highDef : o.high = o.low + o.entries.length - 1 := rfl
  have widthDef : width = log2Ceil (rest.length + 1) := rfl
  have habove : ListBound above s := hPb.above _ _ ha
  have hstep : ValBound step s := (hPb.kappas _ _ hk).2.2
  have runWidth : rest.length + 1 ≤ 2 ^ width := (log2Ceil_le _ _).mp le_rfl
  have widthTop : o.high + width ≤ top := fits
  have cand_le (c : Nat) : (start >>> width + c) <<< (o.value + width) ≤ first.index + c * 2 ^ (o.value + width) := by
    rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, add_mul]
    have h1 : start / 2 ^ width * 2 ^ (o.value + width) ≤ start * 2 ^ o.value := by
      rw [pow_add, ← Nat.mul_assoc, Nat.mul_right_comm]
      exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    have h2 : start * 2 ^ o.value ≤ first.index := by
      simp only [start, Nat.shiftRight_eq_div_pow]
      exact Nat.div_mul_le_self _ _
    omega
  have powTop : 2 ^ (o.value + width) ≤ 2 ^ top := Nat.pow_le_pow_right (by decide) (by omega)
  have fits0 : (start >>> width + 0) <<< (o.value + width) < 2 ^ top := by have := cand_le 0; omega
  have fits1 : (start >>> width + 1) <<< (o.value + width) < 2 ^ (top + 1) := by
    have := cand_le 1
    rw [Nat.pow_succ]
    omega
  have hcand : ∀ (c length : Nat) {pre' : (Word → UInt64) → Prop} (t : Builder), Allocated t → Keeps s t →
      (start >>> width + c) <<< (o.value + width) < 2 ^ length → o.high + width ≤ length →
      (∀ w, Agrees w t → pre' w → pre w) →
      Honestly t ((candidate c length).run P)
        (fun r u => r.2 = P ∧ ListBound r.1 u ∧ ∃ ids : List Word,
          r.1 = List.replicate (o.low + width) (.constant 0) ++ ids.map Val.ofWord ∧
            ids.length = length - (o.low + width))
        (fun w r => r.1.map (eval w) = natBits ((start >>> width + c) <<< (o.value + width)) length) pre' := by
    intro c length pre' t ht kt fitsN lengthOK hpre
    have len : o.low + width + (length - (o.low + width)) = length := by
      have : o.low ≤ o.high := by unfold OneHot.high; omega
      omega
    refine (groupCandidate_honestly ht _ _ _ _ _ (listBound_grow habove kt.size) fitsN ?_ ?_ ?_).imp
      (fun _ _ h => h) (fun _ _ _ _ h => h) fun _ _ _ _ h => len ▸ h
    · rw [Nat.shiftLeft_eq]
      exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_left (Nat.pow_dvd_pow 2 (by omega)) _)
    · intro k hk
      obtain ⟨lo, hi⟩ := List.mem_range'_1.mp hk
      omega
    · intro w hw hp k hk tb a hak
      have e := congrArg (·[k - width]?) (values w (kt.agrees hw) (hpre w hw hp)).1
      simp only [List.getElem?_map, hak, Option.map_some,
        List.getElem?_range (List.getElem?_eq_some_iff.mp hak).1] at e
      rw [Nat.testBit_shiftLeft] at tb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at tb
      rw [Option.some.inj e]
      simp only [show o.value ≤ k - width by omega, ite_true]
  refine Honestly.stateSeq (hcand 0 top s hs (.refl s) fits0 widthTop fun _ _ h => h)
    fun r t ht kt ⟨hr, hlow, idsL, hlowE, hlowLen⟩ => ?_
  obtain ⟨low, Q⟩ := r
  dsimp -zeta only at hr hlow hlowE hlowLen ⊢
  subst hr
  extract_lets jp
  have lowLen : low.length = top := by
    rw [hlowE, List.length_append, List.length_replicate, List.length_map, hlowLen]
    unfold OneHot.high at widthTop
    omega
  have lowBits : ∀ b ∈ low, BitVal b := by
    intro b hb
    rw [hlowE] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inl (List.eq_of_mem_replicate hb)
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
      exact .inr ⟨i, rfl⟩
  have hjp : ∀ (high : List Val) {pre' : (Word → UInt64) → Prop} (u : Builder), Allocated u → Keeps t u →
      ListBound high u → (rest = [] → high = []) →
      (rest ≠ [] → ∃ ids : List Word, high = List.replicate (o.low + width) (.constant 0) ++ ids.map Val.ofWord ∧
        ids.length = top + 1 - (o.low + width)) →
      (∀ w, Agrees w u → pre' w → pre w ∧ low.map (eval w) = natBits ((start >>> width + 0) <<< (o.value + width)) top ∧
        (rest ≠ [] → high.map (eval w) = natBits ((start >>> width + 1) <<< (o.value + width)) (top + 1))) →
      Honestly u ((jp high).run Q)
        (fun r t => PlacementsBound r.2 t ∧ (∃ low high : List Val, low.length = top ∧
            (high = [] ∨ high.length = top + 1) ∧ r.2 = { Q with groups := (Q.groups.set cube
              (Q.groups[cube] ++ [⟨first.kappa, log2Ceil (rest.length + 1), #v[low, high]⟩])) }) ∧
          List.Forall₂ (fun _ place => PlaceBound place t ∧ ∃ window carry,
            place = .grouped Q.groups[cube].length first.kappa window carry ∧
              window.length = log2Ceil (rest.length + 1)) (first :: rest) r.1)
        (fun _ _ => True) pre' := by
    intro high pre' u hu ku hhigh highNil highShape reads
    dsimp only [jp]
    have ku' : Keeps s u := kt.trans ku
    have hlowU : ListBound low u := listBound_grow hlow ku.size
    refine Honestly.liftSeq ((Honestly.ofCheckedReplay (powerOf_checked hu hlowU) (powerOf_replay hu hlowU)).withRun
      fun _ _ h => powerOf_newCells lowBits hu.size h) fun lP u₁ hu₁ ku₁ ⟨⟨hlP, _⟩, lPone, lPnew⟩ => ?_
    have hhighU : ListBound high u₁ := listBound_grow hhigh ku₁.size
    have highBits : ∀ b ∈ high, BitVal b := by
      intro b hb
      by_cases nil : rest = []
      · rw [highNil nil] at hb
        cases hb
      obtain ⟨ids, e, -⟩ := highShape nil
      rw [e] at hb
      rcases List.mem_append.mp hb with hb | hb
      · exact .inl (List.eq_of_mem_replicate hb)
      · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hb
        exact .inr ⟨i, rfl⟩
    refine Honestly.liftSeq ((Honestly.ofCheckedReplay (powerOf_checked hu₁ hhighU) (powerOf_replay hu₁ hhighU)).withRun
      fun _ _ h => powerOf_newCells highBits hu₁.size h) fun hP u₂ hu₂ ku₂ ⟨⟨hhP, _⟩, _, hPnew⟩ => ?_
    have hstepU : ValBound step u₂ := valBound_grow hstep (ku'.trans (ku₁.trans ku₂)).size
    refine Honestly.stateSeq (Honestly.stateFold (List.range width) (([] : List Val), step) _
      (fun done r q => ListBound r.1 q ∧ ValBound r.2 q ∧ r.1.length = done.length ∧ (r.1 = [] → r.2 = step) ∧
        ∀ x ∈ r.1.head?, x = step)
      (fun w done r => r.1.map (eval w) = (List.range done.length).map (fun m => eval w step ^ 2 ^ m) ∧
        eval w r.2 = eval w step ^ 2 ^ done.length)
      hu₂ (by refine ⟨fun _ h => by simp at h, hstepU, rfl, fun _ => rfl, fun _ h => by simp at h⟩)
      (fun _ _ _ => by exact ⟨rfl, by simp⟩) ?_)
      fun r u₃ hu₃ ku₃ ⟨hr3, hsteps, _, hslen, _, shead⟩ => ?_
    · intro done m rest' b q _ hq _ hb
      obtain ⟨hb1, hb2, hb3, hb4, hb5⟩ := hb
      refine Honestly.liftSeq (Honestly.ofCheckedReplay (mul_checked hq hb2 hb2) (mul_replay hq _ _ hb2 hb2))
        fun d q₁ hq₁ kq₁ hd => ?_
      refine Honestly.pure hq₁ ?_ ?_
      · refine ⟨rfl, fun v hv => ?_, hd.1, by simp [hb3], fun h => by simp at h, fun x hx => ?_⟩
        · rcases List.mem_append.mp hv with hv | hv
          · exact valBound_grow (hb1 v hv) kq₁.size
          · rw [List.mem_singleton.mp hv]
            exact valBound_grow hb2 kq₁.size
        · cases e' : b.1 with
          | nil =>
            rw [e'] at hx
            simp only [List.nil_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            rw [← hx]
            exact hb4 e'
          | cons y ys =>
            rw [e'] at hx
            simp only [List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hx
            rw [← hx]
            exact hb5 y (by simp [e'])
      · intro w _ h
        obtain ⟨⟨_, e₁, e₂⟩, e⟩ := h
        refine ⟨?_, ?_⟩
        · show (b.1 ++ [b.2]).map (eval w) = _
          rw [List.map_append, e₁, List.length_append, List.length_singleton, List.range_succ, List.map_append,
            List.map_singleton, List.map_singleton, e₂]
        · show eval w d = _
          rw [e, e₂, List.length_append, List.length_singleton, ← pow_two, ← pow_mul, pow_succ]
    obtain ⟨⟨steps, last⟩, Q₃⟩ := r
    dsimp only at hr3 hsteps hslen shead
    subst hr3
    have hg : Q₃.groups[cube]? = some Q₃.groups[cube] := Vector.getElem?_eq_getElem hcube
    refine Honestly.stateGet (Honestly.stateOption hg ?_)
    have stepsLen : steps.length = width := by simpa using hslen
    refine Honestly.stateSeq (Honestly.stateMapM _ _ (fun Q' _ => Q' = Q₃)
      (fun _ place q => PlaceBound place q ∧ ∃ window carry,
        place = .grouped Q₃.groups[cube].length first.kappa window carry ∧ window.length = width)
      (fun h k => ⟨h.1.grow k.size, h.2⟩) hu₃ rfl fun x hx Q' q hq kq hQ => ?_) fun r u₄ hu₄ ku₄ ⟨hr4, hplaces⟩ => ?_
    · subst hQ
      obtain ⟨block, position⟩ := x
      obtain ⟨j, hj, hpos⟩ := mem_zip_range' hx
      dsimp only at hj hpos
      have hblock : block ∈ first :: rest := List.mem_of_getElem? hj
      have jlt : j < rest.length + 1 := (List.getElem?_eq_some_iff.mp hj).1
      have startLt : start % 2 ^ width < 2 ^ width := Nat.mod_lt _ (Nat.two_pow_pos _)
      have widthPos : rest ≠ [] → 1 ≤ width := fun nil => by
        by_contra zero
        have : rest.length + 1 ≤ 2 ^ 0 := (Nat.eq_zero_of_not_pos zero) ▸ runWidth
        exact nil (List.eq_nil_of_length_eq_zero (by simpa using this))
      have carriedOne : rest ≠ [] → carried = 1 := fun nil => by
        have : 0 < rest.length := List.length_pos_of_ne_nil nil
        simp only [carried, List.length_cons]
        split <;> omega
      have nilFacts : rest = [] → width = 0 ∧ carried = 0 ∧ position = 0 := fun nil => by
        subst nil
        have w0 : width = 0 := rfl
        refine ⟨w0, rfl, ?_⟩
        rw [hpos, w0]
        simp only [List.length_nil, Nat.zero_add, Nat.lt_one_iff] at jlt
        rw [jlt, pow_zero, Nat.mod_one]
      have posFits : position < 2 ^ (width + carried) := by
        by_cases nil : rest = []
        · obtain ⟨w0, c0, p0⟩ := nilFacts nil
          rw [w0, c0, p0]
          decide
        · rw [carriedOne nil, pow_succ, hpos]
          omega
      have carriedNil : carried = 1 → rest ≠ [] := fun c1 nil => by
        have := (nilFacts nil).2.1
        omega
      have ks : Keeps u₁ q := ku₂.trans (ku₃.trans kq)
      refine groupBlock_honestly hq Q' _ _ block (A := start >>> width) (v := o.value) (n := u₁.values.size)
        (listBound_grow hsteps kq.size) stepsLen (fun x hx => by rw [shead x hx]; exact stepOne)
        (valBound_grow hlP ks.size) (valBound_grow hhP (ku₃.trans kq).size)
        (valBound_grow (powers block hblock) (ku'.trans (ku₁.trans ks)).size)
        (by simp only [carried]; split <;> omega) posFits lPone ?_ ?_ ks.size ?_ ?_
      · rcases lPone with e | e
        · exact .inl e
        · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp e
          exact .inr ⟨y, hy, hlP.first hy⟩
      · intro c1
        refine hPnew ?_
        obtain ⟨ids, e, len⟩ := highShape (carriedNil c1)
        have pos : 0 < ids.length := by rw [len]; unfold OneHot.high at widthTop; omega
        refine ⟨Val.ofWord ids[0],
          by rw [e]; exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem pos)),
          fun e' => ?_⟩
        simp [Val.ofWord, Val.fromLimbs, Val.constant] at e'
      · intro _ w0 lP1 pc
        have nil : rest = [] := by
          by_contra ne
          have := widthPos ne
          omega
        have idsNil : idsL = [] := by
          refine List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos fun pos => ?_)
          obtain ⟨x, hx, -⟩ := lPnew ⟨Val.ofWord idsL[0],
            by rw [hlowE]; exact List.mem_append_right _ (List.mem_map_of_mem (List.getElem_mem pos)),
            fun e => by simp [Val.ofWord, Val.fromLimbs, Val.constant] at e⟩
          rw [lP1] at hx
          cases hx
        have topLow : top ≤ o.low := by
          rw [idsNil, List.length_nil] at hlowLen
          omega
        have j0 : j = 0 := by subst nil; simpa using jlt
        subst j0
        have bfirst : block = first := (Option.some.inj hj).symm
        subst bfirst
        have idx0 : block.index = 0 := by
          obtain ⟨c, hc⟩ := aligned
          have big : 2 ^ top ≤ 2 ^ o.value := Nat.pow_le_pow_right (by decide) (by omega)
          rcases Nat.eq_zero_or_pos c with c0 | cpos
          · rw [hc, c0, Nat.mul_zero]
          · exfalso
            have := Nat.le_mul_of_pos_right (2 ^ o.value) cpos
            omega
        rw [constants block hblock pc, idx0]
        simp [gpow]
      · intro w hw ⟨⟨⟨hpre', rlP⟩, rhP⟩, rsteps⟩
        have hwu : Agrees w u := (ku₁.trans ks).agrees hw
        obtain ⟨hp, lowRead, highRead⟩ := reads w hwu hpre'
        obtain ⟨-, stepRead, powerRead⟩ := values w (ku'.agrees hwu) hp
        refine ⟨?_, fun c1 => powerOf_eval (highRead (carriedNil c1)) fits1 rhP, ?_, ?_⟩
        · have lPv := powerOf_eval lowRead fits0 rlP
          rwa [Nat.add_zero] at lPv
        · rw [rsteps.1, List.length_range]
          refine List.map_congr_left fun m _ => ?_
          rw [stepRead, gpow, gpow, ← pow_mul, ← pow_add]
        · have startDef : start = first.index >>> o.value := rfl
          rw [powerRead block hblock, indices j block hj, ← group_index (w := width) aligned, hpos, startDef,
            Nat.shiftLeft_eq]
    · obtain ⟨places, Q₄⟩ := r
      dsimp only at hr4 hplaces
      subst hr4
      simp only [StateT.run_bind, StateT.run_modify, pure_bind, StateT.run_pure]
      have setEq : Q₄.groups.setIfInBounds cube (Q₄.groups[cube] ++ [⟨first.kappa, width, #v[low, high]⟩]) =
          Q₄.groups.set cube (Q₄.groups[cube] ++ [⟨first.kappa, width, #v[low, high]⟩]) := by
        ext j hj
        rw [Vector.getElem_setIfInBounds hj, Vector.getElem_set]
      have highLen : high = [] ∨ high.length = top + 1 := by
        by_cases nil : rest = []
        · exact .inl (highNil nil)
        · obtain ⟨ids, e, len⟩ := highShape nil
          right
          rw [e, List.length_append, List.length_replicate, List.length_map, len]
          unfold OneHot.high at widthTop
          omega
      have grow : u.values.size ≤ u₄.values.size := (ku₁.trans (ku₂.trans (ku₃.trans ku₄))).size
      refine Honestly.pure hu₄ ⟨?_, ⟨low, high, lowLen, highLen, by rw [setEq]; rfl⟩, forall₂_zip_fst hplaces (by simp)⟩
        fun _ _ _ => trivial
      rw [setEq]
      refine (hPb.grow (ku'.trans (ku₁.trans (ku₂.trans (ku₃.trans ku₄)))).size).appendGroups hcube ?_
      intro group mem c
      rw [List.mem_singleton.mp mem]
      match c with
      | ⟨0, _⟩ => exact listBound_grow hlowU grow
      | ⟨1, _⟩ => exact listBound_grow hhighU (ku₂.trans (ku₃.trans ku₄)).size
  by_cases big : (first :: rest).length > 1
  · simp only [big, ↓reduceIte]
    refine Honestly.stateSeq (hcand 1 (top + 1) t ht kt fits1 (by omega) fun _ _ h => h.1)
      fun r u hu ku ⟨hr, hhigh, ids, hhighE, hhighLen⟩ => ?_
    obtain ⟨high, Q'⟩ := r
    dsimp only at hr hhigh hhighE hhighLen
    subst hr
    exact hjp high u hu ku hhigh (fun nil => absurd big (by simp [nil])) (fun _ => ⟨ids, hhighE, hhighLen⟩)
      fun w _ hp => ⟨hp.1.1, hp.1.2, fun _ => hp.2⟩
  · have nil : rest = [] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at big; omega)
    simp only [big, ↓reduceIte, pure_bind]
    exact hjp [] t ht (.refl t) (fun _ h => by simp at h) (fun _ => rfl) (fun ne => absurd nil ne)
      fun w _ hp => ⟨hp.1, hp.2, fun ne => absurd nil ne⟩

end VerifierCircuit.Proof
