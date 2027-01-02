module

public import VerifierCircuit.Proof.WhirLevelULadderLevel
public import VerifierCircuit.Proof.WhirLevelULadderTable
public import VerifierCircuit.Proof.WhirOpeningUPoolFits
import Batteries.Control.Lemmas

/-! # The ladder of a grid of configs

`Ladder.new` checks that the configs form a grid of the stack logs and the rates, whose folds are a prefix of the folds
of the largest stack log, and records the tree heights as the products of the one-hots of the stack log and the rate.
Where each config is the stock ladder of its stack log and rate, its recording keeps the facts of `LadderShape`, and a
satisfying assignment reads the ladder as the config that the one-hots select (`Ladder.new_checked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level)

theorem eval_entry {w : Word → UInt64} {o : OneHot} {v k : Nat} {x : Val} (h : OneHotReads w o v)
    (hx : o.entries[k]? = some x) : eval w x = if k = v - o.low then 1 else 0 := by
  have hk : k < o.entries.length := (List.getElem?_eq_some_iff.mp hx).1
  have e := congrArg (·[k]?) h.2.2
  simp only [List.getElem?_map, hx, Option.map_some, indicator, List.getElem?_range hk] at e
  exact Option.some.inj e

/-- The sum of the products of the entries of the one-hots of the stack log at `a` and the rate at `b` after the
products of the stack entries below `k` and of entry `k` with the rate entries below `j`. -/
def heightsAt (n a b k j : Nat) : List E :=
  (List.range n).map fun m => if (a < k ∨ a = k ∧ b < j) ∧ m = a + b then 1 else 0

theorem heightsAt_step {n a b k j : Nat} {v : E} (hv : (heightsAt n a b k j)[k + j]? = some v) :
    (heightsAt n a b k j).set (k + j) (v + (if k = a then 1 else 0) * (if j = b then 1 else 0)) =
      heightsAt n a b k (j + 1) := by
  have hn : k + j < n := by simpa [heightsAt] using (List.getElem?_eq_some_iff.mp hv).1
  have hv' : v = if (a < k ∨ a = k ∧ b < j) ∧ k + j = a + b then 1 else 0 := by
    simp only [heightsAt, List.getElem?_map, List.getElem?_range hn, Option.map_some, Option.some.injEq] at hv
    exact hv.symm
  refine List.ext_getElem (by simp [heightsAt]) fun m h₁ h₂ => ?_
  simp only [heightsAt, List.getElem_set, List.getElem_map, List.getElem_range]
  subst hv'
  by_cases e : k + j = m
  · subst e
    simp only [ite_true]
    by_cases ab : k = a ∧ j = b
    · obtain ⟨rfl, rfl⟩ := ab
      simp
    · rw [show ((if k = a then (1 : E) else 0) * if j = b then 1 else 0) = 0 by
        by_cases ka : k = a
        · simp [ka, show ¬ j = b from fun jb => ab ⟨ka, jb⟩]
        · simp [ka]]
      rw [add_zero]
      congr 1
      apply propext
      omega
  · simp only [e, ↓reduceIte]
    congr 1
    apply propext
    omega

theorem heightsAt_full {n a b k : Nat} (ha : a < k) : heightsAt n a b k 0 = indicator n (a + b) := by
  unfold heightsAt indicator
  exact List.map_congr_left fun m _ => by simp [ha]

private theorem classMu_le {c top : Config} {i : Nat} (hp : c.folds <+: top.folds) (hi : i < c.folds.length)
    (hle : c.logN ≤ top.logN) : classMu c i ≤ classMu top i := by
  have e : c.folds.take (i + 1) = top.folds.take (i + 1) := by
    rw [List.prefix_iff_eq_take.mp hp, List.take_take, Nat.min_eq_left (by omega)]
  unfold classMu
  rw [e]
  omega

theorem heightsAt_next {n a b k j : Nat} (hb : b < j) : heightsAt n a b k j = heightsAt n a b (k + 1) 0 := by
  unfold heightsAt
  congr 1
  funext m
  congr 1
  apply propext
  omega

theorem Ladder.new_checked {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot} (hst : OneHotBound stack s)
    (hra : OneHotBound rate s) (hla : OneHotBound lanes s) {configs : List (List Config)}
    (stock : ∀ c ∈ configs.flatten, ∃ r, c.logInvRates.head? = some r ∧
      LeanVM.Parameters.Whir.ladder c.logN r = some c.levels) :
    Checked s (Ladder.new stack rate lanes configs)
      (fun ladder b => LadderCells ladder b ∧ LadderShape ladder ∧ ladder.stack = stack ∧ ladder.rate = rate ∧
        ladder.lanes = lanes ∧ ladder.configs = configs)
      (fun w ladder => ∀ k r c, OneHotReads w stack k → OneHotReads w rate r → configAt ladder k r = some c →
        LadderReads w ladder c) := by
  unfold Ladder.new
  refine Checked.guard fun hlen => ?_
  refine Checked.seq (Checked.option hs _) fun head t₁ h₁ s₁ hhead => ?_
  let Cell := fun (k : Nat) (row : List Config) (rc : Nat × Config) =>
    rc.2.logN = k ∧ rc.2.logInvRates.head? = some rc.1 ∧ rc.2.folds <+: head.folds ∧
      ∃ h, row.head? = some h ∧ rc.2.folds = h.folds
  let Row := fun (kr : Nat × List Config) => kr.2.length = rate.entries.length ∧
    ∀ rc ∈ (List.range' rate.low kr.2.length).zip kr.2, Cell kr.1 kr.2 rc
  refine Checked.seq (Checked.loop _ PUnit.unit _ (fun pre _ b => s.values.size ≤ b.values.size ∧ ∀ x ∈ pre, Row x)
    (fun _ _ _ => True) h₁ ⟨s₁, by simp⟩ (fun _ _ => trivial) ?_) fun _ t₂ h₂ s₂ ⟨z₂, rows⟩ => ?_
  · rintro pre ⟨k, row⟩ rest _ q - hq ⟨zq, facts⟩
    dsimp only
    refine Checked.guard fun hrow => ?_
    refine Checked.seq (Checked.loop _ PUnit.unit _
      (fun pre' _ b => s.values.size ≤ b.values.size ∧ ∀ y ∈ pre', Cell k row y)
      (fun _ _ _ => True) hq ⟨zq, by simp⟩ (fun _ _ => trivial) ?_) fun _ u hu qu ⟨zu, cells⟩ =>
        Checked.pure hu ⟨_, rfl, zu, fun x hx => ?_⟩ fun _ _ _ _ => ⟨_, rfl, trivial⟩
    · rintro pre' ⟨r, c⟩ rest' _ v - hv ⟨zv, cfacts⟩
      dsimp only
      refine Checked.guard fun g => Checked.seq (Checked.option hv _) fun h v' hv' zv' hh => Checked.guard fun g' =>
        Checked.pure hv' ⟨_, rfl, by omega, fun y hy => ?_⟩ fun _ _ _ _ => ⟨_, rfl, trivial⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact cfacts y hy
      · obtain rfl := List.mem_singleton.mp hy
        exact ⟨g.1, g.2.1, List.isPrefixOf_iff_prefix.mp g.2.2, h, hh, g'⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact facts x hx
      · obtain rfl := List.mem_singleton.mp hx
        exact ⟨hrow, cells⟩
  have place : ∀ j row, configs[j]? = some row → Row (stack.low + j, row) := fun j row h => rows _ (zip_range'_mem h)
  have member : ∀ c ∈ configs.flatten, ∃ j r, j < configs.length ∧ rate.low ≤ r ∧ r < rate.low + rate.entries.length ∧
      c.logN = stack.low + j ∧ c.logInvRates.head? = some r ∧ c.folds <+: head.folds := by
    intro c hc
    obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hrow
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hc
    obtain ⟨len, cells⟩ := place j _ (List.getElem?_eq_getElem hj)
    obtain ⟨e₁, e₂, e₃, -⟩ := cells _ (zip_range'_mem (a := rate.low) (List.getElem?_eq_getElem hj'))
    simp only at len e₁ e₂ e₃
    exact ⟨j, rate.low + j', hj, by omega, by omega, e₁, e₂, e₃⟩
  have grid : ∀ k r c, stack.low ≤ k → rate.low ≤ r →
      (configs[k - stack.low]? >>= (·[r - rate.low]?)) = some c → c.logN = k ∧ c.logInvRates.head? = some r := by
    intro k r c hk hr hc
    obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨-, cells⟩ := place _ _ hrow
    obtain ⟨e₁, e₂, -⟩ := cells _ (zip_range'_mem (a := rate.low) hc)
    simp only at e₁ e₂
    exact ⟨by rw [e₁]; omega, by rw [e₂, Nat.add_sub_cancel' hr]⟩
  obtain ⟨lastRow, hlast, hlastHead⟩ := Option.bind_eq_some_iff.mp hhead
  have lastAt : configs[configs.length - 1]? = some lastRow := List.getLast?_eq_getElem? ▸ hlast
  have configsPos : 0 < configs.length := by have := (List.getElem?_eq_some_iff.mp lastAt).1; omega
  obtain ⟨lastLen, lastCells⟩ := place _ _ lastAt
  simp only at lastLen
  have ratePos : 0 < rate.entries.length := by
    rw [← lastLen]
    exact List.length_pos_of_ne_nil (by rintro rfl; simp at hlastHead)
  have lows : 16 ≤ stack.low ∧ 1 ≤ rate.low := by
    obtain ⟨row₀, hrow₀⟩ : ∃ row₀, configs[0]? = some row₀ := ⟨_, List.getElem?_eq_getElem configsPos⟩
    obtain ⟨len₀, cells₀⟩ := place 0 _ hrow₀
    simp only at len₀
    obtain ⟨c₀, hc₀⟩ : ∃ c₀, row₀[0]? = some c₀ := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨e₁, e₂, -⟩ := cells₀ _ (zip_range'_mem (a := rate.low) hc₀)
    obtain ⟨r₀, hr₀, hl₀⟩ :=
      stock c₀ (List.mem_flatten.mpr ⟨row₀, List.mem_of_getElem? hrow₀, List.mem_of_getElem? hc₀⟩)
    simp only at e₁ e₂
    rw [e₂, Option.some.injEq] at hr₀
    have := admissible_of_ladder hl₀
    unfold LeanVM.Parameters.Whir.Admissible LeanVM.Parameters.Whir.minLogStack at this
    omega
  let n := stack.entries.length + rate.entries.length - 1
  refine Checked.seq (Checked.loop _ _ _
    (fun _ (heights : List Val) b => s.values.size ≤ b.values.size ∧ heights.length = n ∧ ListBound heights b)
    (fun w pre heights => ∀ a b, OneHotReads w stack a → OneHotReads w rate b →
      heights.map (eval w) = heightsAt n (a - stack.low) (b - rate.low) pre.length 0) h₂
    ⟨z₂, by simp [n], fun x hx => (List.eq_of_mem_replicate hx) ▸ constant_bound _ _⟩
    (fun w _ a b _ _ => ?_) ?_) fun heights t₃ h₃ s₃ ⟨z₃, hn, hbh⟩ => ?_
  · simp only [List.map_replicate, eval_constant, heightsAt]
    exact List.ext_getElem (by simp [n]) fun m _ _ => by simp
  · rintro pre ⟨atStack, k⟩ rest heights q split hq ⟨zq, len, hbq⟩
    obtain ⟨rfl, hk⟩ := zipIdx_split split
    dsimp only
    refine Checked.seq (Checked.loop _ heights _
      (fun _ (h' : List Val) b => s.values.size ≤ b.values.size ∧ h'.length = n ∧ ListBound h' b)
      (fun w pre' h' => (∀ a b, OneHotReads w stack a → OneHotReads w rate b →
          heights.map (eval w) = heightsAt n (a - stack.low) (b - rate.low) pre.length 0) →
        ∀ a b, OneHotReads w stack a → OneHotReads w rate b →
          h'.map (eval w) = heightsAt n (a - stack.low) (b - rate.low) pre.length pre'.length)
      hq ⟨zq, len, hbq⟩ (fun _ _ h => h) ?_) fun h' u hu qu ⟨zu, lenu, hbu⟩ =>
        Checked.pure hu ⟨_, rfl, zu, lenu, hbu⟩ fun w _ inner outer => ⟨_, rfl, fun a b ha hb => ?_⟩
    · rintro pre' ⟨atRate, j⟩ rest' h' v split' hv ⟨zv, lenv, hbv⟩
      obtain ⟨rfl, hj⟩ := zipIdx_split split'
      dsimp only
      refine Checked.seq (Checked.option hv _) fun x v₁ hv₁ z₁ hx => ?_
      have hxb : ValBound x v₁ := valBound_grow (hbv x (List.mem_of_getElem? hx)) z₁
      refine Checked.seq (mul_checked hv₁ (valBound_grow (hst _ (List.mem_of_getElem? hk)) (by omega))
        (valBound_grow (hra _ (List.mem_of_getElem? hj)) (by omega))) fun p v₂ hv₂ z₂' hp => ?_
      refine Checked.seq (add_checked hv₂ (valBound_grow hxb z₂') hp) fun y v₃ hv₃ z₃' hy => ?_
      refine Checked.pure hv₃ ⟨_, rfl, by omega, by simp [lenv], fun z hz => ?_⟩
        fun w _ ey ep _ prev => ⟨_, rfl, fun outer a b ha hb => ?_⟩
      · rcases List.mem_or_eq_of_mem_set hz with hz | rfl
        · exact valBound_grow (hbv z hz) (by omega)
        · exact hy
      · have before := prev outer a b ha hb
        have at' : (heightsAt n (a - stack.low) (b - rate.low) pre.length pre'.length)[pre.length + pre'.length]? =
            some (eval w x) := by
          rw [← before, List.getElem?_map, hx]
          rfl
        rw [List.map_set, before, ey, ep, eval_entry ha hk, eval_entry hb hj, List.length_append,
          List.length_singleton]
        exact heightsAt_step at'
    · rw [inner outer a b ha hb, List.length_append, List.length_singleton, List.length_zipIdx]
      exact heightsAt_next (by have := hb.2.1; have := hb.1; omega)
  dsimp only
  refine Checked.seq (Checked.option h₃ _) fun top t₄ h₄ s₄ htop => ?_
  have topLast : lastRow.getLast? = some top := by simpa [Universal.Whir.Ladder.top, hlast] using htop
  have topAt : lastRow[lastRow.length - 1]? = some top := List.getLast?_eq_getElem? ▸ topLast
  obtain ⟨tlogN, thead, -, h₀, hh₀, tfolds⟩ := lastCells _ (zip_range'_mem (a := rate.low) topAt)
  simp only at tlogN thead tfolds hh₀
  rw [hlastHead, Option.some.injEq] at hh₀
  subst hh₀
  have topMem : top ∈ configs.flatten :=
    List.mem_flatten.mpr ⟨lastRow, List.mem_of_getElem? lastAt, List.mem_of_getElem? topAt⟩
  obtain ⟨R, hR, topLadder⟩ := stock top topMem
  have hRhigh : R = rate.low + (lastRow.length - 1) := by
    rw [thead, Option.some.injEq] at hR
    exact hR.symm
  obtain ⟨-, topLen, topFacts⟩ := ladder_stock topLadder
  have topAdm := admissible_of_ladder topLadder
  let base : Ladder := ⟨stack, rate, lanes, configs, [], []⟩
  have lowOk : ∀ i < top.folds.length, ∀ top', base.top = some top' →
      top'.logN + top'.logInvRates[0]! ≤ classHeight top' i + stack.low + rate.low := by
    intro i hi top' htop'
    obtain rfl : top' = top := Option.some.inj (htop'.symm.trans htop)
    have f17 := (topFacts i (by simpa [Config.folds] using hi)).2.2.1
    rw [getElem!_zero_of_head? hR]
    have : classHeight top' i = top'.logN - ((top'.levels.map (·.fold)).take (i + 1)).sum +
      (top'.levels.map (·.logInvRate))[i]! := rfl
    omega
  refine Checked.seq (Checked.mapM₂ (fun level => base.level level heights)
      (fun i slot b => SlotBound slot b ∧ ∀ top, base.top = some top → LevelBuilt base top i heights slot)
      (fun w i slot => ∀ k r c, OneHotReads w stack k → OneHotReads w rate r → configAt base k r = some c →
        heights.map (eval w) = indicator heights.length (k - stack.low + (r - rate.low)) → LevelReads w c i slot)
      (fun _ _ _ _ h g => ⟨SlotBound.grow h.1 g, h.2⟩) _ h₄ fun i hi b hb zb =>
        Ladder.level_checked hb (hst.grow (by omega)) (hra.grow (by omega)) (listBound_grow hbh (by omega)) hn
          (fun k r c hk hr hc => grid k r c hk hr hc) (lowOk i (List.mem_range.mp hi)))
    fun levels t₅ h₅ s₅ hlevels => ?_
  refine Checked.seq (Ladder.masks_checked (ladder := base) h₅ (hst.grow (by omega)) (hra.grow (by omega)) _)
    fun rounds t₆ h₆ s₆ ⟨hrb, hrl, _⟩ => ?_
  have levelsLen : levels.length = top.folds.length := by simpa using hlevels.length_eq.symm
  have built : ∀ i slot, levels[i]? = some slot → SlotBound slot t₅ ∧ LevelBuilt base top i heights slot := by
    intro i slot hslot
    obtain ⟨y, hy, ry⟩ := forall₂_getElem? hlevels.flip hslot
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [List.getElem_range] at e
    subst e
    exact ⟨ry.1, ry.2 top htop⟩
  have levelAt : ∀ slot ∈ levels, ∃ i, levels[i]? = some slot := fun slot h => List.mem_iff_getElem?.mp h
  have stockOf : ∀ c ∈ configs.flatten, ∃ r, LeanVM.Parameters.Whir.ladder c.logN r = some c.levels :=
    fun c hc => (stock c hc).imp fun _ h => h.2
  have topHas : ∀ c ∈ configs.flatten, c.folds <+: top.folds ∧ c.logN ≤ top.logN := by
    intro c hc
    obtain ⟨j, r, hj, -, -, hlogN, -, hp⟩ := member c hc
    exact ⟨tfolds ▸ hp, by omega⟩
  have numbers : levels.length ≤ 2 ^ 31 := by
    rw [levelsLen]
    exact le_trans (le_trans (by simpa [Config.folds] using topLen) topAdm.2.1) (by decide)
  have shape : LadderShape ⟨stack, rate, lanes, configs, levels, rounds⟩ := by
    refine ⟨⟨top, htop, levelsLen, by show top.logN = stack.high; rw [tlogN]; unfold OneHot.high; omega, topHas,
      fun i slot hslot hnext => ?_⟩,
      stock, fun i slot hslot c hc hi => ?_, fun slot hslot => ?_, fun slot hslot => ?_, fun slot hslot => ?_, ?_, ?_,
      ⟨hlen, fun row hrow => ?_⟩, fun slot hslot => ?_, fun slot hslot => ?_, ?_, fun c hc => hrl ▸ le_largest hc rfl⟩
    · obtain ⟨-, b⟩ := built i slot hslot
      obtain ⟨c, hc, hlt⟩ : ∃ c ∈ configs.flatten, i + 1 < c.folds.length :=
        Classical.byContradiction fun hno => hnext (b.next fun c hc hlt => hno ⟨c, hc, hlt⟩)
      have topLevel : i + 1 < top.folds.length := lt_of_lt_of_le hlt (topHas c hc).1.length_le
      have least := (b.classes top topMem (by omega)).2.2.2.2.2.1 topLevel
      rcases b.ood with zero | ⟨c', hc', hlt', e⟩
      · omega
      · have := classMu_le (i := i) (topHas c' hc').1 (by omega) (topHas c' hc').2
        omega
    · obtain ⟨-, b⟩ := built i slot hslot
      obtain ⟨shift, two, count, q, smp, oodc, blk⟩ := b.classes c hc hi
      obtain ⟨j, r, hj, hr₁, hr₂, hlogN, hhead, -⟩ := member c hc
      have hiTop : i < top.folds.length := lt_of_lt_of_le hi (topHas c hc).1.length_le
      have low := lowOk i hiTop top htop
      have hlow := b.low
      have hentries := b.entries
      dsimp only [base] at low hlow
      rw [getElem!_zero_of_head? hhead, hlogN, getElem!_zero_of_head? hR] at shift
      rw [getElem!_zero_of_head? hR] at low hlow
      have hn' : heights.length = stack.entries.length + rate.entries.length - 1 := hn
      have inside : classHeight c i - slot.height.low < heights.length := by omega
      exact ⟨q, smp, by omega, by rw [hentries]; omega, count inside, oodc, fun e => ⟨two e, blk e⟩⟩
    · obtain ⟨i, hslot⟩ := levelAt slot hslot
      obtain ⟨-, b⟩ := built i slot hslot
      rw [b.counts, b.entries]
    · obtain ⟨i, hslot⟩ := levelAt slot hslot
      obtain ⟨-, b⟩ := built i slot hslot
      have hi : i < top.folds.length := levelsLen ▸ (List.getElem?_eq_some_iff.mp hslot).1
      refine ⟨List.ne_nil_of_length_pos ?_, ?_⟩
      · have := (b.classes top topMem hi).2.2.2.1
        have := (topFacts i (by simpa [Config.folds] using hi)).1
        change 0 < top.queries[i]! at this
        omega
      · rcases b.blocks with zero | ⟨c, hc, e, len⟩
        · rw [zero]
          exact Nat.zero_le _
        · have hmu : classMu c i = c.logN - c.folds.sum := by
            unfold classMu
            rw [List.take_of_length_le (by omega)]
          have hround : c.logN - c.folds.sum ≤ rounds.length := hrl ▸ le_largest hc rfl
          rw [len, hmu]
          exact le_trans (Nat.mul_div_le _ 4) (Nat.pow_le_pow_right (by decide) hround)
    · obtain ⟨i, hslot⟩ := levelAt slot hslot
      obtain ⟨-, b⟩ := built i slot hslot
      have hi : i < top.folds.length := levelsLen ▸ (List.getElem?_eq_some_iff.mp hslot).1
      have low := lowOk i hi top htop
      have high : classHeight top i < 64 := (topFacts i (by simpa [Config.folds] using hi)).2.2.2
      have hn' : heights.length = stack.entries.length + rate.entries.length - 1 := hn
      rw [b.low, b.entries, getElem!_zero_of_head? hR]
      dsimp only [base] at low ⊢
      rw [getElem!_zero_of_head? hR] at low
      omega
    · exact numbers
    · show (Universal.Whir.Ladder.pool ⟨stack, rate, lanes, configs, levels, rounds⟩).isSome
      have each : ∀ u ∈ configs.flatten.map classUnits, u < 2 ^ 31 := by
        intro u hu
        obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hu
        obtain ⟨r, hr⟩ := stockOf c hc
        rw [classUnits_poolSize hr]
        exact lt_of_le_of_lt (HashPool.poolSize_le_capacity r (admissible_of_ladder hr).2.1 (le_refl _))
          (by decide +kernel)
      cases hmax : (configs.flatten.map classUnits).max? with
      | none => exact absurd (List.max?_eq_none_iff.mp hmax) (List.ne_nil_of_mem (List.mem_map_of_mem topMem))
      | some units =>
        unfold Universal.Whir.Ladder.pool
        change ((configs.flatten.map classUnits).max? >>= fun units =>
          Universal.Merkle.Sizes.new units levels.length ((levels.map (·.queries.length)).sum)).isSome
        have fits : units < 2147483648 ∧ levels.length ≤ 2147483648 := ⟨each units (List.max?_mem hmax), numbers⟩
        rw [hmax]
        simp [Universal.Merkle.Sizes.new, guard, fits]
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrow
      exact (place j row hj).1
    · obtain ⟨-, b⟩ := built 0 slot (List.head?_eq_getElem? ▸ hslot)
      refine b.active fun c hc => ?_
      obtain ⟨-, r, -, -, -, -, hhead, -⟩ := member c hc
      cases e : c.levels with
      | nil => simp [Config.logInvRates, e] at hhead
      | cons l ls => simp [Config.folds, e]
    · obtain ⟨i, hslot⟩ := levelAt slot hslot
      obtain ⟨-, b⟩ := built i slot hslot
      refine ⟨b.blocksHead, fun x hx => b.oodHead x hx fun c hc hlt => ?_⟩
      obtain ⟨r, hr⟩ := stockOf c hc
      have := (ladder_stock hr).2.2 i (by simpa [Config.folds] using (show i < c.folds.length by omega))
      have : classMu c i = c.logN - ((c.levels.map (·.fold)).take (i + 1)).sum := rfl
      omega
    · intro sl sh rl rh slot hslot
      obtain ⟨i, hslot⟩ := levelAt slot hslot
      obtain ⟨-, b⟩ := built i slot hslot
      have hn' : heights.length = stack.entries.length + rate.entries.length - 1 := hn
      have hvalue := b.value
      have hentries := b.entries
      dsimp only [base, OneHot.high] at sl sh rl rh hvalue ⊢
      rw [hentries]
      omega
  refine Checked.pure h₆ ⟨⟨hst.grow (by omega), hra.grow (by omega), hla.grow (by omega), fun slot hslot => ?_, hrb⟩,
    shape, rfl, rfl, rfl, rfl⟩ fun w _ prounds plevels _ pheights _ _ k r c hk hr hc => ?_
  · obtain ⟨i, hslot⟩ := levelAt slot hslot
    exact SlotBound.grow (built i slot hslot).1 s₆
  obtain ⟨hlogN, -⟩ := grid k r c hk.1 hr.1 hc
  have hheights : heights.map (eval w) = indicator heights.length (k - stack.low + (r - rate.low)) := by
    rw [pheights k r hk hr, hn, List.length_zipIdx]
    exact heightsAt_full (by have := hk.2.1; have := hk.1; omega)
  refine ⟨by rw [hlogN]; exact hk, ⟨r, hr, by rw [hlogN]; exact hc⟩, fun i slot hslot => ?_, ?_⟩
  · obtain ⟨y, hy, ry⟩ := forall₂_getElem? plevels.flip hslot
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.mp hy
    simp only [List.getElem_range] at e
    subst e
    exact ry k r c hk hr hc hheights
  · rw [prounds k r c hk hr hc, Option.getD_some]

end VerifierCircuit.Proof
