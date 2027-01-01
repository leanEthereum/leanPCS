module

public import VerifierCircuit.Proof.WhirLevelULadder
public import VerifierCircuit.Proof.MerkleCap

/-! # A level of the ladder of the largest stack log

The recording of `Ladder.level` keeps the facts of the level for each config of the ladder (`LevelBuilt`). Where the
tree heights read as the indicator of the stack log and the rate, a satisfying assignment reads the selectors of the
level as the level of the config that the one-hots select (`Ladder.level_checked`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Spec.VerifierCircuit.Universal.Whir (Config Ladder Level bit)

/-- The facts of the recording of level `i` of the ladder with the tree heights `heights`, with `top` the config of the
largest stack log and rate. The tree height of a config that has the level is the height of `top` shifted by the stack
log and the rate. The counts, the masks and the selectors of the level have room for each config that has the level. -/
structure LevelBuilt (ladder : Ladder) (top : Config) (i : Nat) (heights : List Val) (slot : Level) : Prop where
  low : slot.height.low = classHeight top i + ladder.stack.low + ladder.rate.low - (top.logN + top.logInvRates[0]!)
  entries : slot.height.entries = heights
  value : slot.height.value =
    slot.height.low + ladder.stack.value - ladder.stack.low + ladder.rate.value - ladder.rate.low
  counts : slot.counts.length = heights.length
  classes : ∀ c ∈ ladder.configs.flatten, i < c.folds.length →
    classHeight c i + (top.logN + top.logInvRates[0]!) = classHeight top i + (c.logN + c.logInvRates[0]!) ∧
    (i + 1 = c.folds.length → 2 ≤ classMu c i) ∧
    (classHeight c i - slot.height.low < heights.length →
      c.queries[i]! ≤ slot.counts.getD (classHeight c i - slot.height.low) 0) ∧
    c.queries[i]! ≤ slot.queries.length ∧ sampleCount (classHeight c i) c.queries[i]! ≤ slot.samples.length ∧
    (i + 1 < c.folds.length → classMu c i ≤ slot.ood.length) ∧
    (i + 1 = c.folds.length → 2 ^ classMu c i / 4 ≤ slot.blocks.length)
  ood : slot.ood.length = 0 ∨ ∃ c ∈ ladder.configs.flatten, i + 1 < c.folds.length ∧ slot.ood.length = classMu c i
  blocks : slot.blocks.length = 0 ∨
    ∃ c ∈ ladder.configs.flatten, i + 1 = c.folds.length ∧ slot.blocks.length = 2 ^ classMu c i / 4
  next : (∀ c ∈ ladder.configs.flatten, ¬ i + 1 < c.folds.length) → slot.next = .constant 0
  active : (∀ c ∈ ladder.configs.flatten, i < c.folds.length) → slot.active = .constant 1
  oodHead : ∀ x ∈ slot.ood.head?, (∀ c ∈ ladder.configs.flatten, i + 1 < c.folds.length → 1 ≤ classMu c i) →
    x = .constant 1
  blocksHead : ∀ x ∈ slot.blocks.head?, x = .constant 1

/-- The config at a stack log and a rate is a config of the ladder. -/
theorem configAt_mem {ladder : Ladder} {k r : Nat} {c : Config} (h : configAt ladder k r = some c) :
    c ∈ ladder.configs.flatten := by
  obtain ⟨row, hrow, hc⟩ := Option.bind_eq_some_iff.mp h
  exact List.mem_flatten.mpr ⟨row, List.mem_of_getElem? hrow, List.mem_of_getElem? hc⟩

/-- An element of a list with its place counted from `a`. -/
theorem zip_range'_mem {α : Type} {l : List α} {a j : Nat} {x : α} (h : l[j]? = some x) :
    (a + j, x) ∈ (List.range' a l.length).zip l := by
  have hj : j < l.length := (List.getElem?_eq_some_iff.mp h).1
  exact List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨by rw [List.getElem?_range' hj]; simp, h⟩)

theorem getElem!_zero_of_head? {xs : List Nat} {r : Nat} (h : xs.head? = some r) : xs[0]! = r := by
  cases xs with
  | nil => simp at h
  | cons x xs =>
    rw [List.head?_cons, Option.some.injEq] at h
    subst h
    simp

theorem le_largest {α : Type} {xs : List α} {count : α → Option Nat} {c : α} {n : Nat} (hc : c ∈ xs)
    (h : count c = some n) : n ≤ (xs.filterMap count).max?.getD 0 :=
  List.le_max?_getD_of_mem (List.mem_filterMap.mpr ⟨c, hc, h⟩)

theorem largest_cases {α : Type} (xs : List α) (count : α → Option Nat) :
    (xs.filterMap count).max?.getD 0 = 0 ∨ ∃ c ∈ xs, count c = some ((xs.filterMap count).max?.getD 0) := by
  cases h : (xs.filterMap count).max? with
  | none => exact .inl rfl
  | some m =>
    obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp (List.max?_mem h)
    exact .inr ⟨c, hc, by simpa using e⟩

private theorem getD_modify_max (xs : List Nat) (j m q : Nat) :
    xs.getD m 0 ≤ (xs.modify j (max q)).getD m 0 ∧ (j = m → m < xs.length → q ≤ (xs.modify j (max q)).getD m 0) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hm : m < xs.length
  · rw [List.getElem?_eq_getElem hm]
    by_cases e : j = m <;> simp [e]
  · rw [List.getElem?_eq_none (by omega)]
    simp only [Option.map_eq_map, Option.map_none, Option.getD_none, Nat.le_refl, true_and]
    omega

/-- A satisfying assignment reads the selectors of level `i` as the level of the config that the one-hots select,
where the tree heights read as the indicator of the place of its stack log and rate. -/
theorem Ladder.level_checked {s : Builder} (hs : Allocated s) {ladder : Ladder} (hst : OneHotBound ladder.stack s)
    (hra : OneHotBound ladder.rate s) {i : Nat} {heights : List Val} (hh : ListBound heights s)
    (hlen : heights.length = ladder.stack.entries.length + ladder.rate.entries.length - 1)
    (grid : ∀ k r c, ladder.stack.low ≤ k → ladder.rate.low ≤ r → configAt ladder k r = some c →
      c.logN = k ∧ c.logInvRates.head? = some r)
    (low : ∀ top, ladder.top = some top →
      top.logN + top.logInvRates[0]! ≤ classHeight top i + ladder.stack.low + ladder.rate.low) :
    Checked s (ladder.level i heights)
      (fun slot b => SlotBound slot b ∧ ∀ top, ladder.top = some top → LevelBuilt ladder top i heights slot)
      (fun w slot => ∀ k r c, OneHotReads w ladder.stack k → OneHotReads w ladder.rate r →
        configAt ladder k r = some c →
        heights.map (eval w) = indicator heights.length (k - ladder.stack.low + (r - ladder.rate.low)) →
        LevelReads w c i slot) := by
  unfold Ladder.level
  dsimp only
  refine Checked.seq (Checked.option hs ladder.top) fun top t ht st htop => ?_
  have has (c : Config) : c ∈ ladder.configs.flatten.filter (fun c => decide (i < c.folds.length)) ↔
      c ∈ ladder.configs.flatten ∧ i < c.folds.length := by rw [List.mem_filter, decide_eq_true_eq]
  let lowValue := classHeight top i + ladder.stack.low + ladder.rate.low - (top.logN + top.logInvRates[0]!)
  let Facts := fun (c : Config) (counts : List Nat) =>
    classHeight c i + (top.logN + top.logInvRates[0]!) = classHeight top i + (c.logN + c.logInvRates[0]!) ∧
    (i + 1 = c.folds.length → 2 ≤ classMu c i) ∧
    (classHeight c i - lowValue < heights.length → c.queries[i]! ≤ counts.getD (classHeight c i - lowValue) 0)
  refine Checked.seq (Checked.loop _ (List.replicate heights.length 0) _
    (fun pre counts b => s.values.size ≤ b.values.size ∧ counts.length = heights.length ∧ ∀ c ∈ pre, Facts c counts)
    (fun _ _ _ => True) ht ⟨st, by simp, by simp⟩ (fun _ _ => trivial) ?_) fun counts u hu tu ⟨su, clen, facts⟩ => ?_
  · rintro pre c rest counts q - hq ⟨sq, len, hfacts⟩
    refine Checked.guard fun g₁ => Checked.guard fun g₂ =>
      Checked.pure hq ⟨_, rfl, sq, by simp [len], ?_⟩ fun _ _ _ => ⟨_, rfl, trivial⟩
    intro c' hc'
    rcases List.mem_append.mp hc' with h | h
    · obtain ⟨a, b, d⟩ := hfacts c' h
      exact ⟨a, b, fun hl => (d hl).trans (getD_modify_max _ _ _ _).1⟩
    · cases List.mem_singleton.mp h
      refine ⟨g₁, fun e => ?_, fun hl => (getD_modify_max _ _ _ _).2 rfl (by rw [len]; exact hl)⟩
      simpa [classMu, e] using g₂
  have pick {b : Builder} (hb : Allocated b) (z : s.values.size ≤ b.values.size) (f : Config → Bool) :=
    Ladder.pick_checked hb (hst.grow z) (hra.grow z) (value := fun c => bit (f c)) fun _ _ => bit_valBound _ _
  have masks {b : Builder} (hb : Allocated b) (z : s.values.size ≤ b.values.size) (count : Config → Option Nat) :=
    Ladder.masks_checked hb (hst.grow z) (hra.grow z) count
  refine Checked.seq (pick hu su _) fun active b₁ h₁ s₁ ⟨ba, ca⟩ => ?_
  refine Checked.seq (pick h₁ (by omega) _) fun lastBit b₂ h₂ s₂ ⟨bl, _⟩ => ?_
  refine Checked.seq (pick h₂ (by omega) _) fun next b₃ h₃ s₃ ⟨bn, cn⟩ => ?_
  refine Checked.seq (masks h₃ (by omega) _) fun samples b₄ h₄ s₄ ⟨bs, ls, _⟩ => ?_
  refine Checked.seq (masks h₄ (by omega) _) fun queries b₅ h₅ s₅ ⟨bq, lq, _⟩ => ?_
  refine Checked.seq (masks h₅ (by omega) _) fun ood b₆ h₆ s₆ ⟨bo, lo, co⟩ => ?_
  refine Checked.seq (masks h₆ (by omega) _) fun blocks b₇ h₇ s₇ ⟨bb, lb, cb⟩ => ?_
  refine Checked.pure h₇ ⟨⟨valBound_grow ba (by omega), valBound_grow bl (by omega), valBound_grow bn (by omega),
    fun x hx => valBound_grow (hh x hx) (by omega), listBound_grow bs (by omega), listBound_grow bq (by omega),
    listBound_grow bo (by omega), bb⟩, fun top' htop' => ?_⟩
    fun w _ pb po pq ps pn pl pa _ _ k r c hk hr hc hheights => ?_
  · obtain rfl : top' = top := Option.some.inj (htop'.symm.trans htop)
    refine ⟨rfl, rfl, rfl, clen, fun c hc hi => ?_, ?_, ?_, fun none => cn _ fun c hc => ?_,
      fun all => ca _ fun c hc => by simp [all c hc, bit], fun x hx mu => co 0 x (List.head?_eq_getElem? ▸ hx) ?_,
      fun x hx => cb 0 x (List.head?_eq_getElem? ▸ hx) ?_⟩
    · obtain ⟨shift, last, count⟩ := facts c ((has c).mpr ⟨hc, hi⟩)
      refine ⟨shift, last, count, ?_, ?_, fun hn => ?_, fun he => ?_⟩
      · exact lq ▸ le_largest hc (by simp [hi])
      · exact ls ▸ le_largest hc (by simp only [hi, decide_true, ↓reduceIte]; rfl)
      · exact lo ▸ le_largest hc (by
          simp only [decide_eq_true hi, decide_eq_false (show ¬ i + 1 = c.folds.length by omega), Bool.not_false,
            Bool.and_self, ↓reduceIte]
          rfl)
      · exact lb ▸ le_largest hc (by simp only [decide_eq_true he, ↓reduceIte]; rfl)
    · dsimp only
      rcases largest_cases ladder.configs.flatten _ with zero | ⟨c, hc, e⟩
      · exact .inl (lo.trans zero)
      · refine .inr ⟨c, hc, ?_⟩
        rw [← lo] at e
        by_cases hn : i + 1 < c.folds.length
        · simp only [decide_eq_true (show i < c.folds.length by omega),
            decide_eq_false (show ¬ i + 1 = c.folds.length by omega), Bool.not_false, Bool.and_self,
            ↓reduceIte] at e
          exact ⟨hn, (Option.some.inj e).symm⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
            show ¬ (i < c.folds.length ∧ ¬ i + 1 = c.folds.length) by omega, ↓reduceIte] at e
          cases e
    · dsimp only
      rcases largest_cases ladder.configs.flatten _ with zero | ⟨c, hc, e⟩
      · exact .inl (lb.trans zero)
      · refine .inr ⟨c, hc, ?_⟩
        rw [← lb] at e
        by_cases hl : i + 1 = c.folds.length
        · simp only [decide_eq_true hl, ↓reduceIte] at e
          exact ⟨hl, (Option.some.inj e).symm⟩
        · simp only [decide_eq_false hl, Bool.false_eq_true, ↓reduceIte] at e
          cases e
    · have := none c hc
      unfold bit
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
        show ¬ (i < c.folds.length ∧ ¬ i + 1 = c.folds.length) by omega, ↓reduceIte]
    · intro c hc
      have := (List.getElem?_eq_some_iff.mp (List.head?_eq_getElem? ▸ hx)).1
      by_cases hn : i + 1 < c.folds.length
      · simp only [decide_eq_true (show i < c.folds.length by omega),
          decide_eq_false (show ¬ i + 1 = c.folds.length by omega), Bool.not_false, Bool.and_self, ↓reduceIte,
          Option.getD_some]
        exact mu c hc hn
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          show ¬ (i < c.folds.length ∧ ¬ i + 1 = c.folds.length) by omega, ↓reduceIte, Option.getD_none]
        exact this
    · intro c hc
      have := (List.getElem?_eq_some_iff.mp (List.head?_eq_getElem? ▸ hx)).1
      by_cases hl : i + 1 = c.folds.length
      · simp only [decide_eq_true hl, ↓reduceIte, Option.getD_some]
        obtain ⟨-, two, -⟩ := facts c ((has c).mpr ⟨hc, by omega⟩)
        change 0 < 2 ^ classMu c i / 4
        exact Nat.div_pos (le_trans (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) (two hl))) (by decide)
      · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
        exact this
  · obtain ⟨hlogN, hrate⟩ := grid k r c hk.1 hr.1 hc
    have hr0 : c.logInvRates[0]! = r := by
      cases e : c.logInvRates with
      | nil => simp [e] at hrate
      | cons x xs =>
        rw [e, List.head?_cons, Option.some.injEq] at hrate
        subst hrate
        simp
    have hmem := configAt_mem hc
    refine ⟨?_, ?_, ?_, fun hi => ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [pa k r c hk hr hc, eval_bit]
      simp only [decide_eq_true_eq]
    · rw [pl k r c hk hr hc, eval_bit]
      simp only [decide_eq_true_eq]
    · rw [pn k r c hk hr hc, eval_bit]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      split_ifs <;> first | rfl | omega
    · obtain ⟨shift, -, -⟩ := facts c ((has c).mpr ⟨hmem, hi⟩)
      have lowTop := low top htop
      have := hk.1
      have := hk.2.1
      have := hr.1
      have := hr.2.1
      rw [hlogN, hr0] at shift
      refine ⟨show lowValue ≤ classHeight c i by omega, show classHeight c i < lowValue + heights.length by omega, ?_⟩
      change heights.map (eval w) = indicator heights.length (classHeight c i - lowValue)
      rw [hheights]
      congr 1
      omega
    · have := hk.1
      have := hk.2.1
      have := hr.1
      have := hr.2.1
      refine ⟨lowValue + (k - ladder.stack.low + (r - ladder.rate.low)), Nat.le_add_right _ _,
        show _ < lowValue + heights.length by omega, ?_⟩
      change heights.map (eval w) = indicator heights.length (lowValue + _ - lowValue)
      rw [Nat.add_sub_cancel_left]
      exact hheights
    · rw [ps k r c hk hr hc, Option.getD_some]
      simp only [decide_eq_true_eq]
      rfl
    · rw [pq k r c hk hr hc]
      by_cases hi : i < c.folds.length
      · simp only [hi, decide_true, ↓reduceIte, Option.getD_some]
      · simp only [hi, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]
    · rw [po k r c hk hr hc]
      by_cases hn : i + 1 < c.folds.length
      · simp only [decide_eq_true (show i < c.folds.length by omega),
          decide_eq_false (show ¬ i + 1 = c.folds.length by omega), Bool.not_false, Bool.and_self, ↓reduceIte,
          Option.getD_some, hn]
        rfl
      · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
          show ¬ (i < c.folds.length ∧ ¬ i + 1 = c.folds.length) by omega, ↓reduceIte, Option.getD_none, hn]
    · rw [pb k r c hk hr hc]
      by_cases hl : i + 1 = c.folds.length
      · simp only [↓reduceIte, eq_true hl]
        rfl
      · simp only [hl, decide_false, Bool.false_eq_true, ↓reduceIte, Option.getD_none]

end VerifierCircuit.Proof
