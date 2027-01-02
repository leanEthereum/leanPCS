module

public import VerifierCircuit.Proof.WhirLevelULadderLevel
public import VerifierCircuit.Proof.WhirLevelULadderTable
public import VerifierCircuit.Proof.RingSwitchUWindow

/-! # The recording of the ladder for any hints

The ladder records gates only. Where the configs are the grid of the stock ladders of the stack logs and the rates of
two one-hots with entries, the recording of `Ladder.new` succeeds from each allocated builder and keeps its cells
(`Ladder.new_replay`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)

theorem replay_loop {α β : Type} (xs : List α) {s : Builder} (init : β)
    (body : α → β → Build (ForInStep β)) (B : List α → β → Builder → Prop) (hs : Allocated s) (h0 : B [] init s)
    (step : ∀ pre x rest b t, xs = pre ++ x :: rest → Allocated t → B pre b t →
      Replay t (body x b) (fun r u => ∃ b', r = .yield b' ∧ B (pre ++ [x]) b' u)) :
    Replay s (forIn xs init body) (B xs) := by
  suffices h : ∀ ys pre b t, xs = pre ++ ys → Allocated t → B pre b t →
      Replay t (forIn ys b body) (B (pre ++ ys)) by
    simpa using h xs [] init s rfl hs h0
  intro ys
  induction ys with
  | nil => intro pre b t _ ht hb; simpa using Replay.pure ht hb
  | cons x ys ih =>
    intro pre b t hxs ht hb
    rw [List.forIn_cons]
    refine (step pre x ys b t hxs ht hb).bind fun r u hu _ ⟨b', hr, hb'⟩ => ?_
    subst hr
    simpa using ih (pre ++ [x]) b' u (by simp [hxs]) hu hb'

private theorem replay_guard {α : Type} {s : Builder} {p : Prop} [Decidable p] {f : Build α}
    {B : α → Builder → Prop} (hp : p) (h : Replay s f B) : Replay s (do guard p; f) B := by
  simpa [guard, hp] using h

/-- A step after a present option replays where the step at its value replays. -/
theorem Replay.option {α β : Type} {s : Builder} {o : Option β} {x : β} {f : β → Build α}
    {B : α → Builder → Prop} (hx : o = some x) (h : Replay s (f x) B) : Replay s (liftM o >>= f) B := by
  subst hx
  exact h

/-- `mapM` with a bound of each output that depends on its input. -/
theorem Replay.mapM₂ {α β : Type} (xs : List α) {f : α → Build β} {P : α → β → Builder → Prop}
    {s : Builder} (hs : Allocated s) (lift : ∀ {x a b c}, P x a b → Extends b c → P x a c)
    (step : ∀ x ∈ xs, ∀ t, Allocated t → s.values.size ≤ t.values.size → Replay t (f x) (P x)) :
    Replay s (xs.mapM f) (fun ys t => List.Forall₂ (fun x y => P x y t) xs ys) := by
  induction xs generalizing s with
  | nil => exact Replay.pure hs .nil
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply (step x (by simp) s hs (Nat.le_refl _)).bind
    intro y t ht st hy
    apply (ih ht (fun a ha u hu tu => step a (by simp [ha]) u hu (st.size.trans tu))).bind
    intro ys u hu tu hys
    exact Replay.pure hu (.cons (lift hy tu) hys)

private theorem zip_range'_at {α : Type} {l : List α} {a k : Nat} {x : α}
    (h : (k, x) ∈ (List.range' a l.length).zip l) : ∃ j, k = a + j ∧ l[j]? = some x := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨h₁, h₂⟩ := List.getElem?_zip_eq_some.mp hj
  have hj' : j < l.length := (List.getElem?_eq_some_iff.mp h₂).1
  rw [List.getElem?_range' hj', Option.some.injEq] at h₁
  exact ⟨j, by simpa using h₁.symm, h₂⟩

/-- The configs of the ladder form a grid of the one-hots of the stack log and the rate, both with entries. -/
def LadderGrid (ladder : Ladder) : Prop :=
  ladder.configs.length = ladder.stack.entries.length ∧
    (∀ row ∈ ladder.configs, row.length = ladder.rate.entries.length) ∧
    ladder.stack.entries ≠ [] ∧ ladder.rate.entries ≠ []

/-- The value of the class among bounded values of a grid of configs records gates only. -/
theorem Ladder.pick_replay {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (grid : LadderGrid ladder) {value : Config → Val}
    (hv : ∀ c ∈ ladder.configs.flatten, ValBound (value c) s) :
    Replay s (ladder.pick value) ValBound := by
  obtain ⟨hlen, hrows, hne, hre⟩ := grid
  unfold Ladder.pick
  refine (replay_loop ladder.configs (([] : List (List Val × Val)), (#[] : Array Val)) _
    (fun pre st t => s.values.size ≤ t.values.size ∧ (∀ q ∈ st.1, ValBound q.2 t) ∧ ListBound st.2.toList t ∧
      st.2.size = pre.length) hs ⟨Nat.le_refl _, by simp, by simp [ListBound], rfl⟩ ?_).bind
    fun st t ht _ ⟨st', _, hat, size⟩ => ?_
  · rintro pre row rest ⟨rows, atStack⟩ t split ht ⟨st', hq, hat, size⟩
    have inside : row ∈ ladder.configs := by rw [split]; simp
    dsimp only
    split
    · rename_i fst selected found
      have mem := List.mem_of_find?_eq_some found
      refine Replay.pure ht ⟨_, rfl, st', hq, fun x hx => ?_, by simp [size]⟩
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hat x) fun e => e ▸ hq _ mem
    · refine (select_replay ht _ _ (fun x hx => valBound_grow (hra x hx) st') (fun x hx => ?_)
        (by rw [List.length_map, hrows row inside])
        (List.ne_nil_of_length_pos (by
          rw [List.length_map, hrows row inside]; exact List.length_pos_of_ne_nil hre))).bind
        fun sel u hu tu hsel =>
        Replay.pure hu ⟨_, rfl, st'.trans tu.size, fun q hq' => ?_, fun x hx => ?_, by simp [size]⟩
      · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
        exact valBound_grow (hv c (List.mem_flatten.mpr ⟨row, inside, hc⟩)) st'
      · rw [List.mem_append, List.mem_singleton] at hq'
        exact hq'.elim (fun h => (hq _ h).lift tu) fun e => e ▸ hsel
      · rw [Array.toList_push, List.mem_append, List.mem_singleton] at hx
        exact hx.elim (fun h => (hat x h).lift tu) fun e => e ▸ hsel
  · exact select_replay ht _ _ (fun x hx => valBound_grow (hst x hx) st') hat
      (by rw [Array.length_toList, size, hlen])
      (List.ne_nil_of_length_pos (by rw [Array.length_toList, size, hlen]; exact List.length_pos_of_ne_nil hne))

/-- The masks of a grid of configs record gates only. -/
theorem Ladder.masks_replay {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (grid : LadderGrid ladder) (count : Config → Option Nat) :
    Replay s (ladder.masks count) ListBound := by
  unfold Ladder.masks
  exact (Replay.mapM₂ _ hs (P := fun _ y t => ValBound y t) (fun h e => h.lift e) fun j _ t ht st =>
    Ladder.pick_replay ht (hst.grow st) (hra.grow st) grid fun c _ => bit_valBound _ _).imp
    fun _ _ _ _ h y hy => (forall₂_mem h hy).choose_spec.2

/-- A level of a grid of configs records gates only, where each config that has the level passes its guards. -/
theorem Ladder.level_replay {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) (grid : LadderGrid ladder) {i : Nat} {heights : List Val}
    (hh : ListBound heights s) {top : Config} (htop : ladder.top = some top)
    (guards : ∀ c ∈ ladder.configs.flatten, i < c.folds.length →
      classHeight c i + (top.logN + top.logInvRates[0]!) = classHeight top i + (c.logN + c.logInvRates[0]!) ∧
      (i + 1 = c.folds.length → 2 ≤ classMu c i)) :
    Replay s (ladder.level i heights) SlotBound := by
  unfold Ladder.level
  dsimp only
  refine Replay.option htop ?_
  refine (replay_loop _ _ _ (fun _ _ t => s.values.size ≤ t.values.size) hs (Nat.le_refl _) ?_).bind
    fun counts t ht _ z₀ => ?_
  · rintro pre c rest counts t split ht st
    have hc : c ∈ ladder.configs.flatten ∧ i < c.folds.length := by
      have := List.mem_filter.mp (show c ∈ _ from by rw [split]; simp)
      simpa using this
    obtain ⟨shift, two⟩ := guards c hc.1 hc.2
    refine replay_guard shift (replay_guard ?_ (Replay.pure ht ⟨_, rfl, st⟩))
    by_cases e : i + 1 = c.folds.length
    · simpa [classMu, e] using two e
    · simp [e]
  have pick {b : Builder} (hb : Allocated b) (z : s.values.size ≤ b.values.size) (f : Config → Bool) :=
    Ladder.pick_replay hb (hst.grow z) (hra.grow z) grid (value := fun c => bit (f c)) fun _ _ => bit_valBound _ _
  have masks {b : Builder} (hb : Allocated b) (z : s.values.size ≤ b.values.size) (count : Config → Option Nat) :=
    Ladder.masks_replay hb (hst.grow z) (hra.grow z) grid count
  refine (pick ht z₀ _).bind fun active b₁ h₁ e₁ ba => ?_
  refine (pick h₁ (z₀.trans e₁.size) _).bind fun lastBit b₂ h₂ e₂ bl => ?_
  refine (pick h₂ (by have := e₁.size; have := e₂.size; omega) _).bind fun next b₃ h₃ e₃ bn => ?_
  have z₃ : s.values.size ≤ b₃.values.size := by have := e₁.size; have := e₂.size; have := e₃.size; omega
  refine (masks h₃ z₃ _).bind fun samples b₄ h₄ e₄ bs => ?_
  refine (masks h₄ (z₃.trans e₄.size) _).bind fun queries b₅ h₅ e₅ bq => ?_
  refine (masks h₅ (z₃.trans (e₄.size.trans e₅.size)) _).bind fun ood b₆ h₆ e₆ bo => ?_
  refine (masks h₆ (z₃.trans (e₄.size.trans (e₅.size.trans e₆.size))) _).bind fun blocks b₇ h₇ e₇ bb => ?_
  have e : Extends b₁ b₇ := e₂.trans (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇))))
  have z : s.values.size ≤ b₇.values.size := by have := e₁.size; have := e.size; omega
  exact Replay.pure h₇ ⟨ba.lift e, bl.lift (e₃.trans (e₄.trans (e₅.trans (e₆.trans e₇)))),
    bn.lift (e₄.trans (e₅.trans (e₆.trans e₇))), fun x hx => valBound_grow (hh x hx) z,
    fun x hx => (bs x hx).lift (e₅.trans (e₆.trans e₇)), fun x hx => (bq x hx).lift (e₆.trans e₇),
    fun x hx => (bo x hx).lift e₇, bb⟩

/-- Where the configs are the grid of the stock ladders of the stack logs and the rates of two one-hots with entries,
the recording of the ladder succeeds and keeps the cells of the builder. -/
theorem Ladder.new_replay {s : Builder} (hs : Allocated s) {stack rate lanes : OneHot} (hst : OneHotBound stack s)
    (hra : OneHotBound rate s) {configs : List (List Config)}
    (stock : List.Forall₂ (fun k row => List.Forall₂ (fun r (c : Config) =>
        c.logN = k ∧ LeanVM.Parameters.Whir.ladder k r = some c.levels) (List.range' rate.low rate.entries.length) row)
      (List.range' stack.low stack.entries.length) configs)
    (hne : stack.entries ≠ [] ∧ rate.entries ≠ []) :
    Replay s (Ladder.new stack rate lanes configs) (fun _ _ => True) := by
  have hlen : configs.length = stack.entries.length := by simpa using stock.length_eq.symm
  have cell : ∀ j row, configs[j]? = some row → row.length = rate.entries.length ∧ ∀ j' c, row[j']? = some c →
      c.logN = stack.low + j ∧ LeanVM.Parameters.Whir.ladder (stack.low + j) (rate.low + j') = some c.levels := by
    intro j row hrow
    obtain ⟨k, hk, hrowk⟩ := forall₂_getElem? stock.flip hrow
    have hj : j < stack.entries.length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hrow).1
    obtain rfl : k = stack.low + j := by rw [List.getElem?_range' hj] at hk; simpa using hk.symm
    refine ⟨by simpa using hrowk.length_eq.symm, fun j' c hc => ?_⟩
    obtain ⟨r, hr, hcr⟩ := forall₂_getElem? hrowk.flip hc
    have hj' : j' < rate.entries.length := by
      have := (List.getElem?_eq_some_iff.mp hc).1
      have := hrowk.length_eq
      simp at this
      omega
    obtain rfl : r = rate.low + j' := by rw [List.getElem?_range' hj'] at hr; simpa using hr.symm
    exact hcr
  have rows : ∀ row ∈ configs, row.length = rate.entries.length := fun row h =>
    (cell _ row (List.mem_iff_getElem?.mp h).choose_spec).1
  have every : ∀ c ∈ configs.flatten, ∃ j j', j < configs.length ∧ c.logN = stack.low + j ∧
      LeanVM.Parameters.Whir.ladder (stack.low + j) (rate.low + j') = some c.levels := by
    intro c hc
    obtain ⟨row, hrow, hc⟩ := List.mem_flatten.mp hc
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hrow
    obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨hlogN, hl⟩ := (cell j row hj).2 j' c hj'
    exact ⟨j, j', (List.getElem?_eq_some_iff.mp hj).1, hlogN, hl⟩
  have configsPos : 0 < configs.length := by rw [hlen]; exact List.length_pos_of_ne_nil hne.1
  obtain ⟨lastRow, hlast⟩ : ∃ row, configs[configs.length - 1]? = some row :=
    ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨lastLen, lastCells⟩ := cell _ _ hlast
  have lastPos : 0 < lastRow.length := by rw [lastLen]; exact List.length_pos_of_ne_nil hne.2
  obtain ⟨top₀, h₀⟩ : ∃ c, lastRow[0]? = some c := ⟨_, List.getElem?_eq_getElem lastPos⟩
  obtain ⟨top, htop⟩ : ∃ c, lastRow[lastRow.length - 1]? = some c := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨-, s₀⟩ := lastCells 0 top₀ h₀
  obtain ⟨topLogN, topLadder⟩ := lastCells _ top htop
  unfold Ladder.new
  refine replay_guard hlen ?_
  refine Replay.option (x := top₀) (by simp [List.getLast?_eq_getElem?, hlast, List.head?_eq_getElem?, h₀]) ?_
  refine (replay_loop _ PUnit.unit _ (fun _ _ t => s.values.size ≤ t.values.size) hs (Nat.le_refl _) ?_).bind
    fun _ t₁ h₁ _ z₁ => ?_
  · rintro pre ⟨k, row⟩ rest _ t split ht zt
    obtain ⟨j, rfl, hrow⟩ := zip_range'_at (show (k, row) ∈ _ from by rw [split]; simp)
    obtain ⟨rowLen, rowCells⟩ := cell j row hrow
    have hj : j < configs.length := (List.getElem?_eq_some_iff.mp hrow).1
    obtain ⟨head, hh⟩ : ∃ c, row[0]? = some c := ⟨_, List.getElem?_eq_getElem
      (by rw [rowLen]; exact List.length_pos_of_ne_nil hne.2)⟩
    obtain ⟨-, hlh⟩ := rowCells 0 head hh
    dsimp only
    refine replay_guard rowLen ?_
    refine (replay_loop _ PUnit.unit _ (fun _ _ u => t.values.size ≤ u.values.size) ht (Nat.le_refl _) ?_).bind
      fun _ u hu _ zu => Replay.pure hu ⟨_, rfl, zt.trans zu⟩
    rintro pre' ⟨r, c⟩ rest' _ v split' hv zv
    obtain ⟨j', rfl, hc⟩ := zip_range'_at (show (r, c) ∈ _ from by rw [split']; simp)
    obtain ⟨hlogN, hl⟩ := rowCells j' c hc
    dsimp only
    refine replay_guard ⟨hlogN, (ladder_stock hl).1, (ladder_stockBelow (by omega) hl s₀).1⟩ ?_
    refine Replay.option (x := head) (by rw [List.head?_eq_getElem?]; exact hh) ?_
    have p₁ := List.isPrefixOf_iff_prefix.mp (ladder_stockBelow (Nat.le_refl _) hl hlh).1
    have p₂ := List.isPrefixOf_iff_prefix.mp (ladder_stockBelow (Nat.le_refl _) hlh hl).1
    exact replay_guard (p₁.eq_of_length (Nat.le_antisymm p₁.length_le p₂.length_le)) (Replay.pure hv ⟨_, rfl, zv⟩)
  let n := stack.entries.length + rate.entries.length - 1
  refine (replay_loop _ _ _
    (fun _ (heights : List Val) t => s.values.size ≤ t.values.size ∧ heights.length = n ∧ ListBound heights t) h₁
    ⟨z₁, by simp [n], fun x hx => (List.eq_of_mem_replicate hx) ▸ constant_bound _ _⟩ ?_).bind
    fun heights t₂ h₂ _ ⟨z₂, hn, hbh⟩ => ?_
  · rintro pre ⟨atStack, k⟩ rest heights q split hq ⟨zq, len, hbq⟩
    obtain ⟨rfl, hk⟩ := zipIdx_split split
    dsimp only
    refine (replay_loop _ heights _
      (fun _ (h' : List Val) b => s.values.size ≤ b.values.size ∧ h'.length = n ∧ ListBound h' b) hq ⟨zq, len, hbq⟩
      ?_).bind fun h' u hu _ hb' => Replay.pure hu ⟨_, rfl, hb'⟩
    rintro pre' ⟨atRate, j⟩ rest' h' v split' hv ⟨zv, lenv, hbv⟩
    obtain ⟨rfl, hj⟩ := zipIdx_split split'
    dsimp only
    have inside : pre.length + pre'.length < h'.length := by
      have := (List.getElem?_eq_some_iff.mp hk).1
      have := (List.getElem?_eq_some_iff.mp hj).1
      omega
    refine Replay.option (List.getElem?_eq_getElem inside) ?_
    refine (mul_replay hv _ _ (valBound_grow (hst _ (List.mem_of_getElem? hk)) zv)
      (valBound_grow (hra _ (List.mem_of_getElem? hj)) zv)).bind fun p v₁ hv₁ e₁ hp => ?_
    refine (add_replay hv₁ _ _ ((hbv _ (List.getElem_mem inside)).lift e₁) hp).bind fun y v₂ hv₂ e₂ hy => ?_
    refine Replay.pure hv₂ ⟨_, rfl, zv.trans (e₁.size.trans e₂.size), by simp [lenv], fun z hz => ?_⟩
    rcases List.mem_or_eq_of_mem_set hz with hz | rfl
    · exact (hbv z hz).lift (e₁.trans e₂)
    · exact hy
  dsimp only
  have topAt : (configs.getLast? >>= List.getLast?) = some top := by
    simp [List.getLast?_eq_getElem?, hlast, htop]
  refine Replay.option topAt ?_
  let base : Ladder := ⟨stack, rate, lanes, configs, [], []⟩
  have grid : LadderGrid base := ⟨hlen, rows, hne⟩
  refine (Replay.mapM₂ _ h₂ (P := fun _ slot t => SlotBound slot t) (fun h e => h.grow e.size)
    fun i hi b hb zb =>
    Ladder.level_replay (ladder := base) hb (hst.grow (by omega)) (hra.grow (by omega)) grid
      (listBound_grow hbh zb) topAt fun c hc hic => ?_).bind fun levels t₃ h₃ e₃ _ => ?_
  · obtain ⟨j, j', hj, hlogN, hl⟩ := every c hc
    have below := ladder_stockBelow (show stack.low + j ≤ stack.low + (configs.length - 1) by omega) hl topLadder
    have facts := (ladder_stock hl).2.2 i (by simpa [Config.folds] using hic)
    have r₀ := getElem!_zero_of_head? (ladder_stock hl).1
    have R₀ := getElem!_zero_of_head? (ladder_stock topLadder).1
    have eq := below.2 i (by simpa [Config.folds] using hic)
    refine ⟨?_, fun _ => ?_⟩
    · change c.logN - ((c.levels.map (·.fold)).take (i + 1)).sum + (c.levels.map (·.logInvRate))[i]! +
          (top.logN + (top.levels.map (·.logInvRate))[0]!) =
        top.logN - ((top.levels.map (·.fold)).take (i + 1)).sum + (top.levels.map (·.logInvRate))[i]! +
          (c.logN + (c.levels.map (·.logInvRate))[0]!)
      rw [r₀, R₀, hlogN, topLogN]
      exact eq
    · change 2 ≤ c.logN - ((c.levels.map (·.fold)).take (i + 1)).sum
      omega
  exact (Ladder.masks_replay (ladder := base) h₃ (hst.grow (z₂.trans e₃.size)) (hra.grow (z₂.trans e₃.size)) grid
    _).bind
    fun _ t₄ h₄ _ _ => Replay.pure h₄ trivial

end VerifierCircuit.Proof
