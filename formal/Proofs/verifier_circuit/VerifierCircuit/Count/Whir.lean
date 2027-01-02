module

public import VerifierCircuit.Count.Library
public import Spec.VerifierCircuit.Universal.Whir

/-!
# The sizes of the WHIR verification

The ladder of the range and its levels, the query slots of a level, a level of the folds, the checks after the levels
and `verifyWhir`. `WhirSizes` holds upper bounds of the list lengths of a ladder, and `ladderSizes` computes them from
the configurations. The Merkle openings and the pool are arguments of `verifyWhir`, so their bounds are hypotheses.
-/

@[expose] public section

namespace VerifierCircuit.Count

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit Spec.VerifierCircuit.Universal
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)
open Spec.VerifierCircuit.Universal.Whir

/-- Upper bounds of the list lengths of a level. They are its fold rounds, its query samples, query slots, OOD
samples and residual blocks, the least height of its tree and the number of its heights. -/
structure LevelSizes where
  count : Nat
  samples : Nat
  queries : Nat
  ood : Nat
  blocks : Nat
  low : Nat
  heights : Nat
deriving Inhabited

/-- Upper bounds of the list lengths of a ladder. They are its levels, the stack log of its top configuration, its
final rounds, the query slots of a level, the largest stack log, the stack logs, the rates, the rows of configurations
and the lanes. -/
structure WhirSizes where
  levels : List LevelSizes
  logN : Nat
  rounds : Nat
  slots : Nat
  high : Nat
  stack : Nat
  rate : Nat
  rows : Nat
  lanes : Nat

/-- The largest count of the configurations, as `Ladder.masks` takes it. -/
def largest (configs : List (List Config)) (count : Config → Option Nat) : Nat :=
  (configs.flatten.filterMap count).max?.getD 0

/-- The list lengths of level `level` of a ladder with top configuration `top` and `heights` tree heights, as
`Ladder.level` makes them. -/
def levelSizes (configs : List (List Config)) (stackLow rateLow : Nat) (top : Config) (level heights : Nat) :
    LevelSizes :=
  let has : Config → Bool := fun c => level < c.folds.length
  let last : Config → Bool := fun c => level + 1 = c.folds.length
  let mu := fun (c : Config) => c.logN - (c.folds.take (level + 1)).sum
  let height := fun (c : Config) => mu c + c.logInvRates[level]!
  let shift := fun (c : Config) => c.logN + c.logInvRates[0]!
  let samples := fun (c : Config) => (c.queries[level]! + 192 / height c - 1) / (192 / height c)
  { count := top.folds[level]!
    samples := largest configs fun c => some (if has c then samples c else 0)
    queries := largest configs fun c => if has c then some c.queries[level]! else none
    ood := largest configs fun c => if has c && !last c then some (mu c) else none
    blocks := largest configs fun c => if last c then some (2 ^ mu c / 4) else none
    low := height top + stackLow + rateLow - shift top
    heights }

/-- The list lengths of the ladder that `Ladder.new` makes from `configs`, with `lanes` lanes at level 0. -/
def ladderSizes (stackLow rateLow lanes : Nat) (configs : List (List Config)) : Option WhirSizes := do
  let top ← configs.getLast? >>= List.getLast?
  let stack := configs.length
  let rate := (configs.head?.map List.length).getD 0
  let levels := (List.range top.folds.length).map fun level =>
    levelSizes configs stackLow rateLow top level (stack + rate - 1)
  return { levels
           logN := top.logN
           rounds := largest configs fun c => some (c.logN - c.folds.sum)
           slots := (levels.map (·.queries)).foldr max 0
           high := stackLow + stack - 1
           stack, rate
           rows := stack
           lanes }

/-- A level has at most the list lengths of `s`, and its tree has the heights of `s`. -/
def LevelFits (level : Level) (s : LevelSizes) : Prop :=
  level.samples.length ≤ s.samples ∧ level.queries.length ≤ s.queries ∧ level.ood.length ≤ s.ood ∧
    level.blocks.length ≤ s.blocks ∧ level.height.low = s.low ∧ level.counts.length = s.heights ∧
    level.height.entries.length = s.heights

/-- A ladder has at most the list lengths of `s`, and level `i` has at most `s.levels[i].count` fold rounds. -/
def LadderFits (ladder : Ladder) (s : WhirSizes) : Prop :=
  ladder.levels.length = s.levels.length ∧
    (∀ (i : Nat) level (l : LevelSizes), ladder.levels[i]? = some level → s.levels[i]? = some l → LevelFits level l) ∧
    (∀ top, ladder.top = some top → top.logN ≤ s.logN ∧
      ∀ (i : Nat) (l : LevelSizes), s.levels[i]? = some l → top.folds[i]?.getD 0 ≤ l.count) ∧
    ladder.rounds.length ≤ s.rounds ∧ (∀ level ∈ ladder.levels, level.queries.length ≤ s.slots) ∧
    ladder.stack.high ≤ s.high ∧ ladder.stack.entries.length ≤ s.stack ∧ ladder.rate.entries.length ≤ s.rate ∧
    ladder.configs.length ≤ s.rows ∧ ladder.lanes.entries.length ≤ s.lanes ∧ ladder.lanes.high ≤ s.lanes

/-! ## The ladder -/

theorem smul_le_smul {k l : Nat} {a b : Sizes} (hk : k ≤ l) (hab : a ≤ b) : k • a ≤ l • b :=
  ⟨Nat.mul_le_mul hk hab.1, Nat.mul_le_mul hk hab.2.1, Nat.mul_le_mul hk hab.2.2⟩

theorem option_eq {α : Type} (o : Option α) : costs (liftM o : Build α) 0 fun x ↦ o = some x := by
  refine build_quiet fun s x t run ↦ ?_
  cases o <;> simp [liftM, monadLift, MonadLift.monadLift] at run
  obtain ⟨rfl, rfl⟩ := run; exact ⟨rfl, rfl, rfl, rfl⟩

/-- The sizes of a selection among `rows` rows of `rate` configurations and then among `stack` rows. -/
def pickCost (rows rate stack : Nat) : Sizes := rows • (rate • ⟨5, 0, 0⟩) + stack • ⟨5, 0, 0⟩

/-- The sizes of a selection among the configurations of a ladder. -/
abbrev ladderPick (ladder : Ladder) : Sizes :=
  pickCost ladder.configs.length ladder.rate.entries.length ladder.stack.entries.length

theorem pick_costs (ladder : Ladder) (value : Config → Val) : Costs (ladder.pick value) (ladderPick ladder) := by
  unfold Ladder.pick
  refine costs_le (costs_bind (costs_forIn_le (n := ladder.rate.entries.length • ⟨5, 0, 0⟩) _ _ (Nat.le_refl _)
    fun row _ b ↦ ?_) fun r ↦ oneHot_select_costs _ _) (by simp only [ladderPick, pickCost]; sizes_le)
  dsimp only
  split
  · exact costs_le (costs_pure _) (by sizes_le)
  · exact costs_le (costs_bind (oneHot_select_costs _ _) fun _ ↦ costs_pure _) (by sizes_le)

theorem masks_costs (ladder : Ladder) (count : Config → Option Nat) :
    costs (ladder.masks count) (largest ladder.configs count • ladderPick ladder)
      fun ms ↦ ms.length = largest ladder.configs count := by
  unfold Ladder.masks
  exact Counted.mono (costs_mapM_length (Q := fun _ ↦ True) _ List.length_range fun _ _ ↦ pick_costs _ _)
    (Sizes.le_refl _) fun _ h ↦ h.1

/-- The sizes of `Ladder.level` with the list lengths `l`. -/
def ladderLevelCost (pick : Sizes) (l : LevelSizes) : Sizes := (3 + l.samples + l.queries + l.ood + l.blocks) • pick

theorem ladderLevel_costs (ladder : Ladder) (top : Config) (htop : ladder.top = some top) (level : Nat)
    (heights : List Val) :
    costs (ladder.level level heights)
      (ladderLevelCost (ladderPick ladder)
        (levelSizes ladder.configs ladder.stack.low ladder.rate.low top level heights.length))
      fun l ↦ LevelFits l (levelSizes ladder.configs ladder.stack.low ladder.rate.low top level heights.length) := by
  unfold Ladder.level; dsimp only
  refine costs_le (n := 0 + ladderLevelCost (ladderPick ladder)
    (levelSizes ladder.configs ladder.stack.low ladder.rate.low top level heights.length))
    (Counted.bind (option_eq _) fun top' htop' ↦ ?_) (by sizes_le)
  obtain rfl : top' = top := Option.some.inj (htop'.symm.trans htop)
  refine costs_le (Counted.bind (costs_forIn (I := fun counts : List Nat ↦ counts.length = heights.length) (n := 0) _
    (fun c _ counts hc ↦ costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (guard_costs _) fun _ ↦
      Counted.pure (by simp [hc])) (by sizes_le)) (by simp)) fun counts hcounts ↦
    costs_bind (pick_costs _ _) fun _ ↦ costs_bind (pick_costs _ _) fun _ ↦ costs_bind (pick_costs _ _) fun _ ↦
    Counted.bind (masks_costs _ _) fun samples hs ↦ Counted.bind (masks_costs _ _) fun queries hq ↦
    Counted.bind (masks_costs _ _) fun ood ho ↦ Counted.bind (masks_costs _ _) fun blocks hb ↦
    Counted.pure ⟨Nat.le_of_eq hs, Nat.le_of_eq hq, Nat.le_of_eq ho, Nat.le_of_eq hb, rfl, hcounts, rfl⟩) ?_
  simp only [ladderLevelCost, levelSizes]; sizes_le

/-- A loop whose body checks `p x` for each element. -/
theorem costs_forIn_all {α β : Type} {f : α → β → Build (ForInStep β)} {p : α → Prop} :
    ∀ (xs : List α) (init : β), (∀ x ∈ xs, ∀ b, costs (f x b) 0 fun r ↦ p x ∧ ∃ c, r = .yield c) →
      costs (forIn xs init f) 0 fun _ ↦ ∀ x ∈ xs, p x
  | [], _, _ => by rw [List.forIn_nil]; exact Counted.pure (by simp)
  | a :: xs, init, h => by
    rw [List.forIn_cons]
    refine costs_le (n := 0 + 0) (Counted.bind (h a (by simp) init) fun r hr ↦ ?_) (by sizes_le)
    obtain ⟨ha, c, rfl⟩ := hr
    exact Counted.mono (costs_forIn_all xs c fun x hx ↦ h x (List.mem_cons_of_mem a hx)) (Sizes.le_refl _)
      fun _ hall x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact ha
        · exact hall x hx

/-- `mapM` over `j ..< j + n` adds the bound of each index, and result `i` has the fact of index `j + i`. -/
theorem costs_mapM_range {m : Type → Type} [Monad m] [LawfulMonad m] [Counted m] {β : Type} {f : Nat → m β}
    {c : Nat → Sizes} {Q : Nat → β → Prop} : ∀ (n j : Nat), (∀ i, j ≤ i → i < j + n → costs (f i) (c i) (Q i)) →
      costs ((List.range' j n).mapM f) ((List.range' j n).map c).sum
        fun ys ↦ ys.length = n ∧ ∀ i (h : i < ys.length), Q (j + i) ys[i]
  | 0, _, _ => costs_le (Counted.pure ⟨rfl, fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩)
    (by simp only [List.range'_zero, List.map_nil, List.sum_nil]; sizes_le)
  | n + 1, j, h => by
    rw [List.range'_succ, List.mapM_cons, List.map_cons, List.sum_cons]
    refine costs_le (Counted.bind (h j (Nat.le_refl _) (by omega)) fun y hy ↦ Counted.bind (costs_mapM_range n (j + 1)
      fun i h₁ h₂ ↦ h i (by omega) (by omega)) fun ys hys ↦ Counted.pure ⟨by simp [hys.1], fun i hi ↦ ?_⟩)
      (by sizes_le)
    cases i with
    | zero => simpa using hy
    | succ i => simpa [show j + (i + 1) = j + 1 + i by omega] using hys.2 i (by simpa using hi)

theorem le_foldr_max {xs : List Nat} {x : Nat} (h : x ∈ xs) : x ≤ xs.foldr max 0 := by
  induction xs with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · omega
    · have := ih h; omega

/-- The sizes of `Ladder.new` with the list lengths `s`. -/
def newCost (s : WhirSizes) : Sizes :=
  s.stack • (s.rate • ⟨4, 0, 0⟩) + (s.levels.map (ladderLevelCost (pickCost s.rows s.rate s.stack))).sum +
    s.rounds • pickCost s.rows s.rate s.stack

theorem new_costs (stack rate lanes : OneHot) (configs : List (List Config)) {n : Nat} {s : WhirSizes}
    (hlanes : lanes.entries.length ≤ n) (hvalue : lanes.high ≤ n)
    (hs : ladderSizes stack.low rate.low n configs = some s) :
    costs (Ladder.new stack rate lanes configs) (newCost s)
      fun ladder ↦ LadderFits ladder s ∧ ladder.configs = configs := by
  cases htop : configs.getLast? >>= List.getLast? with
  | none => simp [ladderSizes, htop] at hs
  | some top =>
  simp only [ladderSizes, htop, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hs
  have hS : s.stack = configs.length := by rw [← hs]
  have hR : s.rate = (configs.head?.map List.length).getD 0 := by rw [← hs]
  have hrows : s.rows = configs.length := by rw [← hs]
  have hL : s.levels = (List.range top.folds.length).map fun level ↦
      levelSizes configs stack.low rate.low top level (s.stack + s.rate - 1) := by rw [← hs]
  have hlogN : s.logN = top.logN := by rw [← hs]
  have hrounds : s.rounds = largest configs fun c ↦ some (c.logN - c.folds.sum) := by rw [← hs]
  have hslots : s.slots = (s.levels.map (·.queries)).foldr max 0 := by rw [← hs]
  have hhigh : s.high = stack.low + configs.length - 1 := by rw [← hs]
  have hn : s.lanes = n := by rw [← hs]
  unfold Ladder.new; dsimp only
  simp only [List.range_eq_range']
  refine costs_le (n := 0 + (0 + (0 + (s.stack • (s.rate • ⟨4, 0, 0⟩) + (0 +
    ((s.levels.map (ladderLevelCost (pickCost s.rows s.rate s.stack))).sum +
    (s.rounds • pickCost s.rows s.rate s.stack + 0)))))))
    (Counted.bind (guard_costs _) fun _ hstack ↦ Counted.bind (option_eq _) fun first hfirst ↦
    Counted.bind (costs_forIn_all (p := fun x ↦ x.2.length = rate.entries.length) _ _ fun x _ b ↦
      costs_le (Counted.bind (guard_costs _) fun _ hg ↦ costs_bind (costs_le (costs_forIn_le (n := 0) _ _
        (Nat.le_refl _) fun _ _ _ ↦ costs_le (costs_bind (guard_costs _) fun _ ↦ costs_bind (option_costs _) fun _ ↦
          costs_bind (guard_costs _) fun _ ↦ costs_pure _) (by sizes_le)) (k := 0) (by sizes_le)) fun _ ↦
        Counted.pure ⟨hg, _, rfl⟩) (by sizes_le)) fun _ hall ↦ ?_) (by simp only [newCost]; sizes_le)
  have hRate : rate.entries.length = s.rate := by
    rw [hR]
    cases hc : configs with
    | nil => simp [hc] at hfirst
    | cons r rest =>
      have := hall (stack.low, r) (by rw [hc]; simp [List.range'_succ])
      simpa using this.symm
  refine Counted.bind (Counted.mono (k := s.stack • (s.rate • ⟨4, 0, 0⟩)) (costs_forIn
    (I := fun hs : List Val ↦ hs.length = stack.entries.length + rate.entries.length - 1)
    (n := rate.entries.length • ⟨4, 0, 0⟩) _ (fun x _ hs hhs ↦ costs_le (Counted.bind (costs_forIn
      (I := fun hs : List Val ↦ hs.length = stack.entries.length + rate.entries.length - 1) (n := ⟨4, 0, 0⟩) _
      (fun y _ hs' hhs' ↦ costs_le (costs_bind (option_costs _) fun _ ↦ costs_bind (mul_costs _ _) fun _ ↦
        Counted.bind (add_costs _ _) fun _ _ ↦ Counted.pure (by simp [hhs'])) (by sizes_le)) hhs)
      fun hs'' h'' ↦ Counted.pure (x := ForInStep.yield hs'') h'') (by sizes_le)) (by simp))
    (by rw [List.length_zipIdx, ← hstack, ← hS, hRate]; exact Sizes.le_refl _) fun _ h ↦ h)
    fun heights hheights ↦ Counted.bind (option_eq _) fun top' htop' ↦ ?_
  obtain rfl : top' = top := Option.some.inj (htop'.symm.trans htop)
  refine Counted.bind (Counted.mono (k := (s.levels.map (ladderLevelCost (pickCost s.rows s.rate s.stack))).sum)
    (costs_mapM_range _ 0 fun i _ _ ↦ ladderLevel_costs _ top' htop' i heights)
    (by simp only [hL, List.map_map, Function.comp_def, List.range_eq_range', ladderPick, hheights, ← hstack,
      hRate, hrows, ← hS]; exact Sizes.le_refl _) fun _ h ↦ h) fun levels hlevels ↦ ?_
  refine Counted.bind (Counted.mono (k := s.rounds • pickCost s.rows s.rate s.stack) (masks_costs _ _)
    (by simp only [ladderPick, ← hstack, hRate, hrows, ← hS, ← hrounds]; exact Sizes.le_refl _) fun _ h ↦ h)
    fun rounds hrounds' ↦ Counted.pure ⟨?_, rfl⟩
  have hlen : levels.length = top'.folds.length := by simpa using hlevels.1
  have fits (i : Nat) (hi : i < levels.length) : LevelFits levels[i]
      (levelSizes configs stack.low rate.low top' i (s.stack + s.rate - 1)) := by
    have h := hlevels.2 i hi
    rwa [Nat.zero_add, hheights, ← hstack, ← hS, hRate] at h
  have sizes (i : Nat) (l : LevelSizes) (hl : s.levels[i]? = some l) :
      i < top'.folds.length ∧ levelSizes configs stack.low rate.low top' i (s.stack + s.rate - 1) = l := by
    rw [hL] at hl; simp only [List.getElem?_map, Option.map_eq_some_iff] at hl
    obtain ⟨a, ha, rfl⟩ := hl
    obtain ⟨h, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    exact ⟨by simpa using h, by simp⟩
  refine ⟨by rw [hL]; simpa using hlen, fun i level l hlevel hl ↦ ?_, fun top'' h'' ↦ ?_, ?_, fun level hmem ↦ ?_,
    by dsimp only [OneHot.high]; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega,
    by dsimp only; omega, by dsimp only; omega⟩
  · obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hlevel
    obtain ⟨-, rfl⟩ := sizes i l hl
    exact fits i hi
  · obtain rfl : top'' = top' := Option.some.inj (h''.symm.trans htop')
    refine ⟨by omega, fun i l hl ↦ ?_⟩
    obtain ⟨-, rfl⟩ := sizes i l hl
    simp [levelSizes]
  · have := hrounds'; dsimp only at this ⊢; omega
  · dsimp only at hmem
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hmem
    rw [hslots]
    refine Nat.le_trans (fits i hi).2.1 (le_foldr_max (List.mem_map.mpr ⟨_, ?_, rfl⟩))
    rw [hL]
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩

/-! ## The query slots -/

/-- The sizes of one window of `low` bits at `heights` tree heights. It is a pack at one height, else a sum of two
prefix packs and a product. -/
def windowCost (heights low : Nat) : Nat := if heights = 1 then (low + 2) / 3 * 7 + 9 else 4

/-- The sizes of one query sample with its bits, its prefix packs and its windows. -/
def sampleCost (l : LevelSizes) : Sizes :=
  ⟨89 + 1 + 3 * 274 + 192 * 4, 1, 0⟩ + l.heights • ((192 / l.low) • ⟨windowCost l.heights l.low, 0, 0⟩)

/-- The sizes of `Whir.queries`, the samples and then a selection by the tree height for each slot. -/
def queriesCost (l : LevelSizes) : Sizes :=
  l.samples • sampleCost l + l.queries • ⟨5 * l.heights + 5, 0, 0⟩ + ⟨5 * l.heights, 0, 0⟩

theorem length_flatten_le {α : Type} {a : Nat} :
    ∀ {ys : List (List α)}, (∀ y ∈ ys, y.length ≤ a) → ys.flatten.length ≤ ys.length * a
  | [], _ => by simp
  | y :: ys, h => by
    have := h y (by simp)
    have := length_flatten_le fun z hz ↦ h z (List.mem_cons_of_mem y hz)
    simp only [List.flatten_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

theorem mem_zip_map_self {α β : Type} {g : α → β} :
    ∀ {l : List α} {p : α × β}, p ∈ l.zip (l.map g) → p.1 ∈ l ∧ p.2 = g p.1
  | [], _, h => by simp at h
  | a :: l, p, h => by
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · exact ⟨List.mem_cons_of_mem a (mem_zip_map_self h).1, (mem_zip_map_self h).2⟩

/-- The windows of sample `i` at the heights `low ..< low + n` are at most `192 / low` at each height. -/
theorem windows_costs (low n i : Nat) (counts : List Nat) (ws : List (List Val))
    (W : ((Nat × Nat) × (Nat × Nat)) × List Val → Nat → Walk Val) {w : Sizes} (hlow : 0 < low)
    (hW : ∀ x c, low ≤ x.1.1.1 → x.1.1.1 < low + n → Costs (W x c) w) :
    Costs ((((List.range' low n).zip counts).zip (((List.range' low n).zip counts).map fun p ↦
      (min (i * (192 / p.1)) p.2, min ((i + 1) * (192 / p.1)) p.2))).zip ws |>.mapM fun x ↦ do
        let r ← (List.range (x.1.2.2 - x.1.2.1)).mapM fun c ↦ W x c
        pure (x.2 ++ r)) (n • ((192 / low) • w)) := by
  refine costs_mapM_le _ (by simp only [List.length_zip, List.length_map, List.length_range']; omega) fun x hx ↦ ?_
  obtain ⟨hp, -⟩ := List.of_mem_zip hx
  obtain ⟨hd, hslot⟩ := mem_zip_map_self hp
  obtain ⟨hd₁, hd₂⟩ := List.mem_range'_1.mp (List.of_mem_zip hd).1
  have hw : 192 / x.1.1.1 ≤ 192 / low := Nat.div_le_div_left hd₁ hlow
  have step : (i + 1) * (192 / x.1.1.1) = i * (192 / x.1.1.1) + 192 / x.1.1.1 := Nat.succ_mul ..
  refine costs_le (costs_bind (costs_mapM_le (k := 192 / low) _ ?_ fun c _ ↦ hW x c hd₁ hd₂) fun _ ↦ costs_pure _)
    (by sizes_le)
  rw [List.length_range, hslot]; dsimp only
  generalize 192 / x.1.1.1 = w at step hw ⊢
  generalize 192 / low = v at hw ⊢
  omega

theorem queries_costs (first : Val) (level : Level) (l : LevelSizes) (fits : LevelFits level l) (hlow : 0 < l.low) :
    costs (Whir.queries first level) (queriesCost l) fun ps ↦ ps.length = max 1 level.queries.length := by
  obtain ⟨hs, hq, -, -, hlowEq, hc, he⟩ := fits
  unfold Universal.Whir.queries; dsimp only
  have hn : ((List.range' level.height.low level.counts.length).zip level.counts).length = l.heights := by
    simp [hc]
  let W : Sizes := l.heights • ((192 / l.low) • ⟨windowCost l.heights l.low, 0, 0⟩)
  let R : Sizes := ⟨1 + 3 * 274 + 192 * 4, 0, 0⟩ + W
  refine costs_le
    (n := l.samples • sampleCost l + (⟨5 * l.heights, 0, 0⟩ + (l.queries • ⟨5 * l.heights + 5, 0, 0⟩ + 0)))
    (Counted.bind (costs_forIn_le (n := sampleCost l) _ _ (by simpa using hs) fun x _ ws ↦ ?_) fun windows _ ↦ ?_)
    (by simp only [queriesCost]; sizes_le)
  rotate_left
  · have select (j : Nat) : Costs (liftM (level.height.select (windows.map fun w ↦ w.getD j (.constant 0))) : Walk Val)
        ⟨5 * l.heights, 0, 0⟩ := costs_le (lift_costs (oneHot_select_costs _ _)) (by rw [he]; sizes_le)
    exact Counted.bind (select 0) fun first _ ↦ Counted.bind (Counted.mono (costs_mapM (n := ⟨5 * l.heights + 5, 0, 0⟩)
      (Q := fun _ ↦ True) (level.queries.zipIdx.drop 1) fun y _ ↦ costs_le (costs_bind (select _) fun _ ↦
        lift_costs (mux_costs _ _ _)) (by sizes_le)) (Sizes.smul_le_smul_right _ (l := l.queries)
          (by simp only [List.length_drop, List.length_zipIdx]; omega)) fun _ h ↦ h) fun rest hrest ↦
      Counted.pure (by simp only [List.length_cons, hrest.1, List.length_drop, List.length_zipIdx]; omega)
  split
  all_goals refine costs_le (n := ⟨89, 1, 0⟩ + R) (costs_bind (m := Walk) (P := fun _ ↦ True) ?_ fun sample ↦ ?_) ?_
  all_goals first | (simp only [sampleCost, R, W]; sizes_le) | skip
  all_goals first
    | exact costs_le (costs_pure _) (by sizes_le)
    | exact costs_le (switched_costs sample_costs trivial fun _ ↦ muxVal_costs _ _ _) (by sizes_le)
    | skip
  all_goals (refine costs_le (costs_bind (lift_costs (limbs_costs sample)) fun limbs ↦
    Counted.bind (Counted.mono (costs_mapM (Q := fun bs : List Val ↦ bs.length = 64) (n := ⟨274, 0, 0⟩) _
      fun y _ ↦ Counted.mono (lift_costs (bits_costs y 0)) (Sizes.le_refl _) fun _ h ↦ by simpa using h)
      (Sizes.smul_le_smul_right _ (l := 3) (by simp only [List.length_take, Vector.length_toList]; omega))
      fun _ h ↦ h) fun bs hbs ↦ (?_ : Costs _ (⟨192 * 4, 0, 0⟩ + W))) (by simp only [R, W]; sizes_le))
  all_goals
    have hflat : bs.flatten.length ≤ 192 := by
      have := length_flatten_le (a := 64) fun y hy ↦ Nat.le_of_eq (hbs.2 y hy)
      have := hbs.1; simp only [List.length_take, Vector.length_toList] at this; omega
    have windows := windows_costs level.height.low level.counts.length x.2 level.counts ws
      (w := ⟨windowCost l.heights l.low, 0, 0⟩) (hlow := hlowEq ▸ hlow)
    split
  all_goals first
    | refine costs_le (costs_bind (costs_forIn_le (n := ⟨4, 0, 0⟩) (k := 192) _ _ ?_ fun _ _ _ ↦ by count_auto)
        fun pre ↦ costs_bind (windows _ ?_) fun _ ↦ costs_pure _) ?_
    | refine costs_le (costs_bind (windows _ ?_) fun _ ↦ costs_pure _) ?_
  all_goals first
    | (simp only [List.length_zipIdx, List.length_take]; omega)
    | (simp only [hc, hlowEq, W]; sizes_le)
    | (intro ⟨⟨⟨d, _⟩, _⟩, _⟩ c h₁ h₂; dsimp only at h₁ h₂ ⊢; split)
  all_goals first
    | exact costs_le (lift_costs (pack_costs _ 0 (k := l.low) (by simp only [List.length_take]; omega)))
        (by simp only [windowCost, show l.heights = 1 by omega, ↓reduceIte]; sizes_le)
    | (rename_i hne; exact costs_le (costs_bind (lift_costs (add_costs _ _)) fun _ ↦ lift_costs (mul_costs _ _))
        (by simp only [windowCost, show ¬l.heights = 1 from fun h ↦ hne (hn.trans h), ↓reduceIte]; sizes_le))

/-! ## A level of the folds -/

private theorem option_walk {α : Type} (o : Option α) : costs (liftM o : Walk α) 0 fun x ↦ o = some x :=
  lift_costs (option_eq o)

/-- A run of a Build action satisfies the facts of two graded lemmas at once. -/
theorem costs_and {α : Type} {f : Build α} {n : Sizes} {P Q : α → Prop} (h₁ : costs f n P)
    (h₂ : ∃ k, costs f k Q) : costs f n fun x ↦ P x ∧ Q x := by
  intro s x t hs run
  obtain ⟨le, ht, hp⟩ := h₁ hs run
  obtain ⟨k, h⟩ := h₂
  exact ⟨le, ht, hp, (h hs run).2.2⟩

theorem oneHot_value (low high value : Nat) :
    costs (OneHot.new low high value) (2 ^ log2Ceil (high - low + 1) • ⟨10, 0, 0⟩)
      fun o ↦ (o.low = low ∧ o.entries.length ≤ high - low + 1) ∧ o.value = value := by
  refine costs_and (oneHot_new_costs low high value) ?_
  apply Exists.intro
  unfold OneHot.new
  have := Nat.lt_two_pow_self (n := log2Ceil (high - low + 1))
  exact costs_bind (guard_costs _) fun _ ↦ costs_bind (guard_costs _) fun _ ↦
    Counted.bind (booleans_costs _ (k := log2Ceil (high - low + 1)) (by simp)) fun bits hbits ↦
    Counted.bind (eqKernel_costs bits (k := log2Ceil (high - low + 1)) (by simpa using Nat.le_of_eq hbits))
    fun entries he ↦ costs_bind (costs_forIn_le (n := ⟨1, 0, 0⟩) (k := 2 ^ log2Ceil (high - low + 1)) _ _
      (by simp only [List.length_drop, he, hbits, List.length_map, List.length_range]; omega)
      fun x _ _ ↦ costs_bind (assertEq_costs x _) fun _ ↦ costs_pure _) fun _ ↦ Counted.pure rfl

/-- A switched step keeps a fact of its output when the selection keeps the fact of each output of the step. -/
theorem switched_keeps {α : Type} [Mux α] {sel : Val} {keep : α} {step : Walk α} {n k : Sizes} {Q : α → Prop}
    (hstep : costs step n Q) (hkeep : Q keep) (hmux : ∀ x, Q x → costs (Mux.mux x sel keep) k Q) :
    costs (Transcript.switched sel keep step) (n + ⟨79, 0, 0⟩ + k) Q := by
  have readIf : costs (Transcript.readIf sel step) n Q := by
    unfold Transcript.readIf; dsimp only
    exact get_bind fun t ready ↦ costs_le (costs_bind (lift_costs (val_value_costs _)) fun _ ↦
      costs_ite (Counted.bind hstep fun o ho ↦ costs_le (costs_bind (modify_costs fun _ ↦ rfl) fun _ ↦
        Counted.pure ho) (k := 0) (by sizes_le)) (costs_bind (set_costs ready) fun _ ↦ Counted.bind hstep fun o ho ↦
        costs_bind (modify_costs fun _ ↦ rfl) fun _ ↦ Counted.bind (Counted.pure (P := (· = o)) rfl) fun o' h' ↦
        costs_le (costs_bind (modify_costs fun _ ↦ rfl) fun _ ↦ Counted.pure (h' ▸ ho)) (k := 0) (by sizes_le)))
      (by sizes_le)
  unfold Transcript.switched
  split
  · exact costs_le hstep (by sizes_le)
  · split
    · exact costs_le (Counted.pure hkeep) (by sizes_le)
    · exact costs_le (get_bind fun t₀ _ ↦ Counted.bind readIf fun output ho ↦ get_bind fun t ready ↦
        Counted.bind (lift_costs (muxSponge_costs sel t.sponge t₀.sponge ready)) fun _ h ↦
        costs_bind (set_costs h) fun _ ↦ lift_costs (hmux output ho)) (by sizes_le)

theorem coordinates_costs (mu : Nat) (qs : List Val) {k logN : Nat} (hk : qs.length ≤ k) (hmu : mu ≤ logN) :
    costs (Whir.coordinates mu qs) (k • (logN • ⟨7, 0, 0⟩)) fun r ↦ r.length = qs.length := by
  unfold Whir.coordinates
  refine Counted.mono (costs_mapM qs fun q _ ↦ costs_bind (costs_forIn_le (n := ⟨7, 0, 0⟩) (k := logN) _ _ ?_
    fun _ _ _ ↦ by count_auto) fun _ ↦ costs_pure _) (smul_le_smul hk (by sizes_le)) fun _ h ↦ h.1
  simp only [List.length_zipIdx, List.length_take]; omega

theorem take_succ_sum (levels : List LevelSizes) (f : LevelSizes → Nat) {i : Nat} {l : LevelSizes}
    (hl : levels[i]? = some l) : ((levels.take (i + 1)).map f).sum = ((levels.take i).map f).sum + f l := by
  rw [List.take_add_one, hl]; simp

/-- The sizes of the sums of the residual and of the query values and coordinates at the end of a level. -/
def foldTailCost (s : WhirSizes) : Sizes := 2 ^ s.rounds • ⟨1, 0, 0⟩ + s.slots • (⟨4, 0, 0⟩ + s.rounds • ⟨4, 0, 0⟩)

/-- One suffix sum per entry and at most one multiplication per equality coefficient. -/
def levelWeightsCost (m n : Nat) : Sizes := m • (⟨1, 0, 0⟩ : Sizes) + n • (⟨3, 0, 0⟩ : Sizes)

theorem levelWeights_costs (i : Nat) (o : OneHot) (eq : List Val) {m n : Nat}
    (hm : o.entries.length ≤ m) (hn : eq.length ≤ n) :
    costs (Universal.Whir.levelWeights i o eq) (levelWeightsCost m n) fun ys ↦ ys.length ≤ n := by
  unfold Universal.Whir.levelWeights
  split
  · exact Counted.mono (costs_bind (costs_le (oneHot_mask_costs o) (Sizes.smul_le_smul_right _ hm)) fun mask ↦
      Counted.mono (costs_mapM (n := ⟨3, 0, 0⟩) (Q := fun _ ↦ True) (eq.zip mask)
        fun x _ ↦ mul_costs x.1 x.2) (Sizes.smul_le_smul_right _ (show (eq.zip mask).length ≤ n by simp; omega))
        fun ys h ↦ show ys.length ≤ n by rw [h.1, List.length_zip]; omega) (Sizes.le_refl _) fun _ h ↦ h
  · exact costs_le (Counted.pure hn) (by unfold levelWeightsCost; sizes_le)

/-- Cost of a WHIR level, including the shared weights and its opening. -/
def foldLevelCost (s : WhirSizes) (l : LevelSizes) (opening : Sizes) : Sizes :=
  l.count • (roundCost 3 + ⟨89, 0, 0⟩) +
    (l.blocks • ⟨4 * 4 + 79 + 4 * 5, 4, 0⟩ + ⟨603 + 5 + 79 + 4 * l.blocks * 5 + 5, 3, 0⟩ +
    (⟨8, 2, 0⟩ + l.ood • ⟨89, 1, 0⟩ + ⟨4 + 603 + 5 + 79 + 12 + l.ood * 5 + 10, 4, 0⟩ +
    (queriesCost l + (⟨10, 0, 0⟩ + (2 ^ l.count • ⟨4, 0, 0⟩ + (⟨89, 1, 0⟩ +
    (levelWeightsCost (max s.lanes 1) (2 ^ l.count) + (opening + ⟨79 + l.queries * 5, 0, 0⟩ +
    (l.queries • (s.logN • ⟨7, 0, 0⟩) + (⟨l.queries * 10 + 8, 0, 0⟩ +
    foldTailCost s))))))))))

/-- The fold state after `i` levels bounds its residual, its query values and coordinates, and the glued levels with
at most the query slots and the OOD samples of the first `i` levels. -/
def StateFits (s : WhirSizes) (i : Nat) (state : FoldState) : Prop :=
  state.residual.length ≤ 2 ^ s.rounds ∧ state.values.length ≤ s.slots ∧ (∀ c ∈ state.normalized, c.length ≤ s.rounds) ∧
    state.glued.length ≤ i ∧ (state.glued.map (·.what.length)).sum ≤ ((s.levels.take i).map (·.queries)).sum ∧
    (state.glued.map (·.ood.length)).sum ≤ ((s.levels.take i).map (·.ood)).sum

theorem foldLevel_costs (merkle : Openings) (opening : Universal.Opening) (s : WhirSizes)
    (sized : LadderFits opening.ladder s)
    (lows : ∀ l ∈ s.levels, 0 < l.low ∧ 1 ≤ l.queries) (inv : Nat → merkle.Pool → Prop)
    (hmono : ∀ n pool, inv n pool → inv (n + 1) pool) (openCost : LevelSizes → Sizes)
    (hopen : ∀ (i : Nat) (l : LevelSizes) pool tree (positions : List Val) (rowWords : OneHot) fold,
      s.levels[i]? = some l → inv i pool → tree.number = i →
      positions.length ≤ l.queries → tree.height.entries.length = l.heights → tree.height.low = l.low →
      rowWords.entries.length ≤ max s.lanes 1 →
      rowWords.high ≤ max s.lanes (3 * 2 ^ l.count) →
      (∀ row, Costs (fold row) (2 ^ l.count • ⟨4, 0, 0⟩)) →
      costs (merkle.open pool tree positions rowWords fold) (openCost l) fun r ↦ inv (i + 1) r.2)
    (state : FoldState) (pool : merkle.Pool) (i : Nat) (l : LevelSizes) (hl : s.levels[i]? = some l)
    (hstate : StateFits s i state) (hpool : inv i pool) :
    costs (state.level merkle pool opening.ladder i) (foldLevelCost s l (openCost l))
      fun r ↦ StateFits s (i + 1) r.1 ∧ inv (i + 1) r.2 := by
  obtain ⟨-, hfits, htops, -, -, -, -, -, -, hlanes, hlanesValue⟩ := sized
  obtain ⟨hres, hvalues, hcoords, hglued, hwhat, hood⟩ := hstate
  have hpositive := lows l (List.mem_of_getElem? hl)
  unfold FoldState.level Universal.Whir.rows; dsimp only
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size]
  refine costs_le (n := 0 + (0 + (0 + foldLevelCost s l (openCost l)))) (Counted.bind (option_walk _) fun top htop ↦
    Counted.bind (option_walk _) fun slot hslot ↦ Counted.bind (option_walk _) fun count hcount ↦ ?_) (by sizes_le)
  have fits := hfits i slot l hslot hl
  obtain ⟨hsamples, hqueries, hoodLength, hblocks, hlowEq, hcounts, hentries⟩ := fits
  have hcount' : count ≤ l.count := by have := (htops top htop).2 i l hl; rw [hcount] at this; simpa using this
  have hlogN := (htops top htop).1
  have step (claim : Val) : Costs (do
      let message ← Transcript.sumcheckRoundPoly 3 claim none
      let alpha ← Transcript.sample
      return (alpha, ← polyEval message alpha) : Walk (Val × Val)) (roundCost 3) :=
    costs_le (Counted.bind (roundPoly_costs 3 claim none) fun cs hcs ↦ costs_bind sample_costs fun _ ↦
      costs_bind (lift_costs (polyEval_costs cs _ hcs)) fun _ ↦ costs_pure _) (by simp only [roundCost]; sizes_le)
  have block (sel : Val) : Costs (Transcript.switched sel (List.replicate 4 (Val.constant 0))
      (Transcript.nextScalars 4)) ⟨4 * 4 + 79 + 4 * 5, 4, 0⟩ :=
    costs_le (switched_costs (costs_forget (nextScalars_costs 4)) trivial fun x ↦
      costs_forget (muxList_costs (fun _ _ ↦ muxVal_costs _ _ _) x)) (by simp only [List.length_replicate]; sizes_le)
  refine Counted.bind (Counted.mono (k := l.count • (roundCost 3 + ⟨89, 0, 0⟩)) (costs_forIn_index _
    (I := fun j (b : Val × List Val) ↦ b.2.length = state.folds.length + j) (n := roundCost 3 + ⟨89, 0, 0⟩)
    (fun j _ b _ _ hb ↦ costs_le (Counted.bind (switched_costs (step b.1) trivial fun _ ↦
      costs_forget (muxPair_costs (fun _ ↦ muxVal_costs _ _ _) (fun _ ↦ muxVal_costs _ _ _) _)) fun _ _ ↦
        Counted.pure ⟨_, rfl, by simp only [List.length_append, List.length_cons, List.length_nil, hb]; omega⟩)
      (by sizes_le)) rfl) (Sizes.smul_le_smul_right _ (by simp only [List.length_range']; omega)) fun _ h ↦ h)
    fun rounds hrounds ↦ ?_
  simp only [List.length_range'] at hrounds
  refine Counted.bind (P := fun _ ↦ True) (Counted.mono (k := l.blocks • ⟨4 * 4 + 79 + 4 * 5, 4, 0⟩ +
    ⟨603 + 5 + 79 + 4 * l.blocks * 5 + 5, 3, 0⟩) (switched_costs (costs_bind (costs_mapM_le (k := l.blocks) _ hblocks
      fun b _ ↦ block b) fun _ ↦ costs_bind (grindCheckIf_costs _ _) fun _ ↦ costs_bind sample_costs fun _ ↦
      costs_pure _) trivial fun x ↦ costs_forget (muxPair_costs (fun _ ↦ muxList_costs
        (fun _ _ ↦ muxVal_costs _ _ _) _) (fun _ ↦ muxVal_costs _ _ _) x))
    (by simp only [List.length_replicate]; sizes_le) fun _ _ ↦ trivial) fun residual _ ↦ ?_
  refine Counted.bind (Counted.mono (k := ⟨8, 2, 0⟩ + l.ood • ⟨89, 1, 0⟩ +
    ⟨4 + 603 + 5 + 79 + 12 + l.ood * 5 + 10, 4, 0⟩) (switched_costs (Q := fun r ↦ r.1.2.length = slot.ood.length)
    (Counted.bind nextDigest_costs fun _ _ ↦ Counted.bind (Counted.mono (costs_mapM (Q := fun _ ↦ True) slot.ood
      fun x _ ↦ switched_costs sample_costs trivial fun _ ↦ muxVal_costs _ _ _)
      (Sizes.smul_le_smul_right _ hoodLength) fun _ h ↦ h) fun ood hood ↦ costs_bind nextScalar_costs fun _ ↦
      costs_bind (grindCheckIf_costs _ _) fun _ ↦ costs_bind sample_costs fun _ ↦ Counted.pure hood.1)
    (by simp) fun x ↦ Counted.mono (muxPair_costs (fun y ↦ muxPair_costs (fun _ ↦ muxWords_costs _ _ _)
      (fun _ ↦ muxList_costs (fun _ _ ↦ muxVal_costs _ _ _) _) y)
      (fun y ↦ muxPair_costs (fun _ ↦ muxVal_costs _ _ _) (fun _ ↦ muxVal_costs _ _ _) y) x) (Sizes.le_refl _)
      fun _ h ↦ by simpa using h.1.2) (by simp only [List.length_replicate]; sizes_le) fun _ h ↦ h)
    fun next hnext ↦ ?_
  refine Counted.bind (queries_costs _ slot l (hfits i slot l hslot hl) hpositive.1) fun positions hpositions ↦ ?_
  have hpos : positions.length ≤ l.queries := by omega
  have hdrop : (List.drop state.folds.length rounds.2).length ≤ l.count := by simp only [List.length_drop]; omega
  have hlog : 2 ^ log2Ceil 1 = 1 := by first | rfl | decide | simp [log2Ceil]
  have hpow : 2 ^ count ≤ 2 ^ l.count := Nat.pow_le_pow_right (by omega) hcount'
  split
  all_goals first
  | refine Counted.bind (Counted.mono (k := ⟨10, 0, 0⟩) (P := fun rowWords : OneHot ↦
      rowWords.entries.length ≤ max s.lanes 1 ∧ rowWords.high ≤ max s.lanes (2 ^ count))
      (Counted.pure ⟨by omega, by omega⟩) (by sizes_le) fun _ h ↦ h) fun rowWords hrow ↦ ?_
  | refine Counted.bind (Counted.mono (k := ⟨10, 0, 0⟩) (Q := fun rowWords : OneHot ↦
      rowWords.entries.length ≤ max s.lanes 1 ∧ rowWords.high ≤ max s.lanes (3 * 2 ^ count))
      (lift_costs (oneHot_value _ _ _)) (by simp only [Nat.sub_self, Nat.zero_add, hlog]; sizes_le)
      fun _ h ↦ ⟨by omega, by unfold OneHot.high; omega⟩) fun rowWords hrow ↦ ?_
  all_goals refine Counted.bind (lift_costs (eqKernel_costs _ hdrop)) fun eq heq ↦ ?_
  all_goals have heq' : eq.length ≤ 2 ^ l.count := heq ▸ Nat.pow_le_pow_right (by omega) hdrop
  all_goals (refine Counted.bind (P := fun _ ↦ True) (costs_le (k := ⟨89, 1, 0⟩)
    (switched_costs sample_costs trivial fun _ ↦ muxVal_costs _ _ _) (by sizes_le)) fun lambda _ ↦ ?_)
  all_goals refine Counted.bind (lift_costs (levelWeights_costs i rowWords eq hrow.1 heq')) fun factors hlen ↦ ?_
  all_goals (refine Counted.bind (Counted.mono (k := openCost l + ⟨79 + l.queries * 5, 0, 0⟩)
    (switched_keeps (Q := fun r ↦ inv (i + 1) r.2) (k := (positions.map fun _ ↦ Val.constant 0).length • ⟨5, 0, 0⟩)
      (hopen i l pool _ positions rowWords _ hl hpool rfl hpos
      hentries hlowEq hrow.1 (by have := hrow.2; omega) ?_) (hmono i pool hpool) fun x hx ↦ ?_)
    (by sizes_le) fun _ h ↦ h) fun opened hopened ↦ ?_)
  all_goals first
    | (intro row; try dsimp only
       first
       | exact costs_le (costs_bind (costs_pure _) fun lanes ↦ dot_costs factors lanes hlen) (by sizes_le)
       | exact costs_le (costs_bind (costs_mapM_le (n := 0) _ (Nat.le_refl _) fun g _ ↦ by
          split <;> first | exact costs_pure _ | exact failure_costs (n := 0)) fun lanes ↦ dot_costs factors lanes hlen)
          (by sizes_le))
    | (dsimp only [Mux.mux]
       exact costs_le (costs_bind (muxList_costs (fun _ _ ↦ muxVal_costs _ _ _) _) fun _ ↦
        Counted.bind (Counted.pure (P := fun b ↦ b = x.2) rfl) fun b hb ↦ Counted.pure (hb ▸ hx)) (by sizes_le))
    | skip
  all_goals (refine Counted.bind (lift_costs (coordinates_costs _ positions hpos (logN := s.logN) (by omega))) fun
    normalized hnorm ↦ ?_)
  all_goals split
  all_goals first
    | (refine costs_le (n := ⟨l.queries * 3, 0, 0⟩ + (⟨l.queries * 3, 0, 0⟩ + (l.queries • ⟨4, 0, 0⟩ +
          (⟨3, 0, 0⟩ + (⟨1, 0, 0⟩ + (⟨3, 0, 0⟩ + (⟨1, 0, 0⟩ + foldTailCost s))))))) ?_ (by sizes_le)
       refine Counted.bind (Counted.mono (k := ⟨l.queries * 3, 0, 0⟩) (lift_costs (powers_costs _ _))
         (by sizes_le) fun _ h ↦ h) fun pows _ ↦ ?_
       refine Counted.bind (Counted.mono (k := ⟨l.queries * 3, 0, 0⟩) (costs_mapM (Q := fun _ ↦ True)
         (pows.zip slot.queries) fun _ _ ↦ lift_costs (mul_costs _ _)) (by sizes_le) fun _ h ↦ h)
         fun weights hweights ↦ ?_
       refine costs_bind (lift_costs (dot_costs weights opened.1 (k := l.queries)
         (by simp only [hweights.1, List.length_zip]; omega))) fun _ ↦ ?_
       refine costs_bind (lift_costs (mul_costs _ _)) fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦
         costs_bind (lift_costs (mul_costs _ _)) fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦ ?_)
    | refine costs_le (n := foldTailCost s) ?_ (by sizes_le)
  all_goals (refine Counted.bind (Counted.mono (k := 2 ^ s.rounds • ⟨1, 0, 0⟩) (costs_mapM (Q := fun _ ↦ True)
    (state.residual.zip residual.1) fun _ _ ↦ lift_costs (add_costs _ _))
    (Sizes.smul_le_smul_right _ (by simp only [List.length_zip]; omega))
    fun _ h ↦ h) fun summed hsummed ↦ ?_)
  all_goals (refine costs_le (n := s.slots • (⟨4, 0, 0⟩ + s.rounds • ⟨4, 0, 0⟩) + 0) (Counted.bind
    (Counted.mono (k := s.slots • (⟨4, 0, 0⟩ + s.rounds • ⟨4, 0, 0⟩)) (costs_forIn_index _
      (I := fun j (sums : Array (Val × List Val)) ↦ sums.size = j ∧ ∀ p ∈ sums.toList, p.2.length ≤ s.rounds)
      (n := ⟨4, 0, 0⟩ + s.rounds • ⟨4, 0, 0⟩) (fun j x sums _ hx hsums ↦ ?_) ⟨rfl, by simp⟩)
    (Sizes.smul_le_smul_right _ (by simp only [List.length_zipIdx, List.length_zip]; omega)) fun _ h ↦ h)
    fun sums hsums ↦ ?_) (by sizes_le))
  all_goals first
    | (have hc := hcoords _ (List.of_mem_zip (List.fst_mem_of_mem_zipIdx hx)).2
       exact costs_le (costs_bind (lift_costs (option_costs _)) fun _ ↦ costs_bind (lift_costs (mul_costs _ _)) fun _ ↦
        costs_bind (lift_costs (add_costs _ _)) fun sum ↦ costs_bind (lift_costs (option_costs _)) fun xs ↦
        Counted.bind (Counted.mono (costs_mapM (Q := fun _ ↦ True) _ fun _ _ ↦
          costs_bind (lift_costs (mul_costs _ _)) fun _ ↦ lift_costs (add_costs _ _))
          (Sizes.smul_le_smul_right _ (l := s.rounds) (by simp only [List.length_zip]; omega)) fun _ h ↦ h)
        fun mapped hmapped ↦ Counted.pure ⟨_, rfl, by simp [hsums.1], fun p hp ↦ by
          simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hp
          rcases hp with hp | rfl
          · exact hsums.2 p hp
          · simp only [List.length_append, List.length_drop, hmapped.1, List.length_zip]; omega⟩) (by sizes_le))
    | skip
  all_goals (refine Counted.pure ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, hopened⟩)
  all_goals first
    | (simp only [List.length_append, List.length_drop, hsummed.1, List.length_zip]; omega)
    | (simp only [List.length_map, Array.length_toList, hsums.1, List.length_zipIdx, List.length_zip]; omega)
    | (intro c hc; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hc; exact hsums.2 p hp)
    | (rw [take_succ_sum _ _ hl]; simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil]; (try simp only [hnorm]); (try simp only [hnext]); omega)
    | (rw [take_succ_sum _ _ hl]; omega)
    | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)

/-! ## The checks after the levels -/

theorem pickCost_le {rows rate stack rows' rate' stack' : Nat} (h₁ : rows ≤ rows') (h₂ : rate ≤ rate')
    (h₃ : stack ≤ stack') : pickCost rows rate stack ≤ pickCost rows' rate' stack' := by
  have := smul_le_smul h₁ (smul_le_smul (a := ⟨5, 0, 0⟩) h₂ (Sizes.le_refl _))
  have := Sizes.smul_le_smul_right ⟨5, 0, 0⟩ h₃
  simp only [pickCost]; sizes_le

theorem ladderSelect_costs (ladder : Ladder) (candidate : Config → List Val) :
    costs (ladder.select candidate) (ladder.stack.high • ladderPick ladder) fun p ↦ p.length = ladder.stack.high := by
  unfold Ladder.select
  exact Counted.mono (costs_mapM_length (Q := fun _ ↦ True) _ List.length_range fun _ _ ↦ pick_costs _ _)
    (Sizes.le_refl _) fun _ h ↦ h.1

/-- The folds of `coefficients` by the coordinates halve the values, so they add at most one step for each value. -/
theorem halving_costs {k : Sizes} {g : Val → Val → Val → Build Val} (hg : ∀ w a b, Costs (g w a b) k) :
    ∀ (ws xs : List Val), Costs (ws.foldlM (fun xs w ↦ foldPairs (g w) xs) xs) (xs.length • k)
  | [], xs => costs_le (costs_pure _) (by sizes_le)
  | w :: ws, xs => by
    rw [List.foldlM_cons]
    have := Sizes.smul_le_smul_right k (show xs.length / 2 + xs.length / 2 ≤ xs.length by omega)
    exact costs_le (Counted.bind (foldPairs_costs (hg w) xs) fun ys hys ↦ hys ▸ halving_costs hg ws ys)
      (by sizes_le)

theorem novelEval_costs (coefficients what : List Val) {k : Nat} (hk : coefficients.length ≤ k) :
    Costs (Whir.novelEval coefficients what) (k • ⟨4, 0, 0⟩) := by
  unfold Whir.novelEval
  exact costs_le (costs_bind (halving_costs (k := ⟨4, 0, 0⟩) (fun _ _ _ ↦ by count_auto) what coefficients)
    fun _ ↦ option_costs _) (by have := Sizes.smul_le_smul_right ⟨4, 0, 0⟩ hk; sizes_le)

/-- The sizes of the weight of one glued level with `what` query coordinates and `ood` samples at a point of at most
`high` coordinates. -/
def atPointCost (high what ood : Nat) : Sizes := what • (high • ⟨8, 0, 0⟩ + ⟨1, 0, 0⟩) + ood • ⟨5, 0, 0⟩ + ⟨7, 0, 0⟩

private theorem atPoint_costs (g : Spec.VerifierCircuit.Whir.Glued) (point : List Val)
    {high : Nat} (hp : point.length ≤ high) :
    Costs (g.atPoint point) (atPointCost high g.what.length g.ood.length) := by
  unfold Spec.VerifierCircuit.Whir.Glued.atPoint
  refine costs_le (costs_bind (costs_forIn_le (n := high • ⟨8, 0, 0⟩ + ⟨1, 0, 0⟩) (k := g.what.length) _ _
    (by simp only [List.length_zip]; omega) fun _ _ _ ↦ costs_bind (costs_forIn_le (n := ⟨8, 0, 0⟩) (k := high) _ _
      ?_ fun _ _ _ ↦ (by count_auto : Costs _ ⟨8, 0, 0⟩)) fun _ ↦ (by count_auto : Costs _ ⟨1, 0, 0⟩)) fun _ ↦
    costs_bind (eqEval_costs _ _ (Nat.le_refl _)) fun _ ↦ (by count_auto : Costs _ ⟨7, 0, 0⟩))
    (by simp only [atPointCost]; sizes_le)
  simp only [List.length_zip, List.length_drop]; omega

/-- The sizes of the weights of the glued levels with `what` query coordinates and `ood` samples in all. -/
def gluedCost (high what ood levels : Nat) : Sizes :=
  what • (high • ⟨8, 0, 0⟩ + ⟨1, 0, 0⟩) + ood • ⟨5, 0, 0⟩ + levels • ⟨8, 0, 0⟩

theorem glued_costs (point : List Val) {high : Nat} (hp : point.length ≤ high) :
    ∀ (gs : List Spec.VerifierCircuit.Whir.Glued) (acc : Val),
    Costs (gs.foldlM (fun acc g ↦ do acc.add (← g.atPoint point)) acc)
      (gluedCost high (gs.map (·.what.length)).sum (gs.map (·.ood.length)).sum gs.length)
  | [], _ => costs_le (costs_pure _) (by simp only [gluedCost]; sizes_le)
  | g :: gs, acc => by
    rw [List.foldlM_cons]
    exact costs_le (costs_bind (costs_bind (atPoint_costs g point hp) fun _ ↦ add_costs _ _) fun _ ↦
      glued_costs point hp gs _) (by simp only [gluedCost, atPointCost, List.map_cons, List.sum_cons]; sizes_le)

/-- The sizes of `FoldState.last` with the list lengths `s`, `basis` the sizes of the weight of the stacked opening. -/
def lastCost (s : WhirSizes) (basis : Sizes) : Sizes :=
  s.slots • (2 ^ s.rounds • ⟨4, 0, 0⟩ + ⟨1, 0, 0⟩) + s.rounds • (roundCost 3 + ⟨89, 0, 0⟩) +
    (s.high • pickCost s.rows s.rate s.stack + s.high • pickCost s.rows s.rate s.stack) + basis +
    gluedCost s.high (s.levels.map (·.queries)).sum (s.levels.map (·.ood)).sum s.levels.length + ⟨1, 0, 0⟩ +
    s.rounds • ((2 ^ s.rounds / 2) • ⟨5, 0, 0⟩) + ⟨4, 0, 0⟩

theorem foldLast_costs (opening : Universal.Opening) (s : WhirSizes) (sized : LadderFits opening.ladder s)
    (basis : Sizes)
    (hbasis : ∀ point, point.length ≤ s.high → Costs (opening.basis point) basis) (state : FoldState)
    (hstate : StateFits s s.levels.length state) :
    Costs (state.last opening) (lastCost s basis) := by
  obtain ⟨hlevels, -, -, hrounds, -, hhigh, hstack, hrate, hrows, -, -⟩ := sized
  obtain ⟨hres, hvalues, hcoords, hglued, hwhat, hood⟩ := hstate
  rw [List.take_of_length_le (Nat.le_refl _)] at hwhat hood
  have pick := pickCost_le hrows hrate hstack
  unfold FoldState.last; dsimp only
  refine costs_le (costs_bind (costs_forIn_le (n := 2 ^ s.rounds • ⟨4, 0, 0⟩ + ⟨1, 0, 0⟩) (k := s.slots) _ _
    (by simp only [List.length_zip]; omega) fun _ _ _ ↦ costs_bind (lift_costs (novelEval_costs _ _ hres)) fun _ ↦
      costs_bind (lift_costs (assertEq_costs _ _)) fun _ ↦ costs_pure _) fun _ ↦
    Counted.bind (Counted.mono (switchedSumcheck_costs _ 3 _) (Sizes.smul_le_smul_right _ (l := s.rounds)
      (by simpa using hrounds)) fun _ h ↦ h) fun r hr ↦
    Counted.bind (lift_costs (costs_le (ladderSelect_costs _ _) (smul_le_smul hhigh pick))) fun point hpoint ↦
    Counted.bind (lift_costs (costs_le (ladderSelect_costs _ _) (smul_le_smul hhigh pick))) fun rotated hrotated ↦
    costs_bind (lift_costs (hbasis rotated (by omega))) fun _ ↦
    costs_bind (lift_costs (glued_costs point (high := s.high) (by omega) _ _))
    fun _ ↦ costs_bind (lift_costs (add_costs _ _)) fun _ ↦ costs_bind (lift_costs (multilinearEval_costs _ _ hres
      (by simpa [hr] using hrounds))) fun _ ↦ costs_bind (lift_costs (mul_costs _ _)) fun _ ↦
    lift_costs (assertEq_costs _ _)) ?_
  · have := Sizes.smul_le_smul_right (s.high • ⟨8, 0, 0⟩ + ⟨1, 0, 0⟩) hwhat
    have := Sizes.smul_le_smul_right ⟨5, 0, 0⟩ hood
    have := Sizes.smul_le_smul_right ⟨1, 0, 0⟩ (Nat.le_trans hglued (Nat.le_of_eq hlevels.symm))
    simp only [lastCost, gluedCost]; sizes_le

/-! ## The WHIR verification -/

/-- A fold over `j ..< j + n` whose step at `i` moves an invariant from `i` to `i + 1` adds the bound of each step. -/
theorem costs_foldlM_range {m : Type → Type} [Monad m] [Counted m] {β : Type} {f : β → Nat → m β} {c : Nat → Sizes}
    {I : Nat → β → Prop} : ∀ (n j : Nat) (init : β), I j init →
      (∀ i b, j ≤ i → i < j + n → I i b → costs (f b i) (c i) (I (i + 1))) →
      costs ((List.range' j n).foldlM f init) ((List.range' j n).map c).sum (I (j + n))
  | 0, j, init, hi, _ =>
    costs_le (Counted.pure hi) (by simp only [List.range'_zero, List.map_nil, List.sum_nil]; sizes_le)
  | n + 1, j, init, hi, h => by
    rw [List.range'_succ, List.foldlM_cons, List.map_cons, List.sum_cons, show j + (n + 1) = j + 1 + n by omega]
    exact Counted.bind (h j init (Nat.le_refl _) (by omega) hi) fun b hb ↦
      costs_foldlM_range n (j + 1) b hb fun i b h₁ h₂ hb ↦ h i b (by omega) (by omega) hb

theorem max_getD_le {xs : List Nat} {b : Nat} (h : ∀ x ∈ xs, x ≤ b) : xs.max?.getD 0 ≤ b := by
  cases hm : xs.max? with
  | none => simp
  | some a => exact h a (List.max?_mem hm)

/-- The sizes of `verifyWhir` are those of each level with its Merkle opening, the checks after the levels and the
close of the pool. -/
def whirCost (s : WhirSizes) (opening : LevelSizes → Sizes) (basis close : Sizes) : Sizes :=
  ((List.range s.levels.length).map fun i ↦ foldLevelCost s s.levels[i]! (opening s.levels[i]!)).sum +
    lastCost s basis + close

theorem verifyWhir_costs (merkle : Openings) (opening : Universal.Opening) (s : WhirSizes)
    (sized : LadderFits opening.ladder s)
    (lows : ∀ l ∈ s.levels, 0 < l.low ∧ 1 ≤ l.queries) (inv : Nat → merkle.Pool → Prop)
    (hdefault : inv 0 merkle.default) (hmono : ∀ n pool, inv n pool → inv (n + 1) pool)
    (openCost : LevelSizes → Sizes)
    (hopen : ∀ (i : Nat) (l : LevelSizes) pool tree (positions : List Val) (rowWords : OneHot) fold,
      s.levels[i]? = some l → inv i pool → tree.number = i →
      positions.length ≤ l.queries → tree.height.entries.length = l.heights → tree.height.low = l.low →
      rowWords.entries.length ≤ max s.lanes 1 →
      rowWords.high ≤ max s.lanes (3 * 2 ^ l.count) →
      (∀ row, Costs (fold row) (2 ^ l.count • ⟨4, 0, 0⟩)) →
      costs (merkle.open pool tree positions rowWords fold) (openCost l) fun r ↦ inv (i + 1) r.2)
    (closeCost : Sizes)
    (hclose : ∀ pool sizes, inv s.levels.length pool → opening.ladder.pool = some sizes →
      Costs (merkle.close pool sizes) closeCost)
    (basis : Sizes) (hbasis : ∀ point, point.length ≤ s.high → Costs (opening.basis point) basis) :
    Costs (verifyWhir merkle opening) (whirCost s openCost basis closeCost) := by
  obtain ⟨hlevels, -, -, hrounds, hslots, -⟩ := id sized
  have init : StateFits s 0 (FoldState.new opening) := by
    refine ⟨?_, ?_, ?_, by simp [FoldState.new], by simp [FoldState.new], by simp [FoldState.new]⟩
    · simp only [FoldState.new, List.length_replicate]; exact Nat.pow_le_pow_right (by omega) hrounds
    · simp only [FoldState.new, List.length_replicate]
      exact max_getD_le fun x hx ↦ by
        obtain ⟨level, hlevel, rfl⟩ := List.mem_map.mp hx
        exact hslots level (List.mem_filter.mp hlevel).1
    · intro c hc
      simp only [FoldState.new, List.mem_replicate] at hc
      rw [hc.2, List.length_replicate]; exact hrounds
  unfold Universal.Whir.verifyWhir; dsimp only
  rw [List.range_eq_range']
  refine costs_le (costs_bind (guard_walk _) fun _ ↦ Counted.bind (costs_foldlM_range
    (I := fun i (r : FoldState × merkle.Pool) ↦ StateFits s i r.1 ∧ inv i r.2)
    (c := fun i ↦ foldLevelCost s s.levels[i]! (openCost s.levels[i]!)) _ 0 _ ⟨init, hdefault⟩
    fun i ⟨state, pool⟩ _ hi hb ↦ ?_) fun r hr ↦
    costs_bind (foldLast_costs opening s sized basis hbasis r.1 (by simpa [hlevels] using hr.1)) fun _ ↦
    Counted.bind (option_walk _) fun sizes hsizes ↦
    costs_bind (lift_costs (hclose r.2 sizes (by simpa [hlevels] using hr.2) hsizes)) fun _ ↦ costs_pure _)
    (by simp only [whirCost, List.range_eq_range', hlevels]; sizes_le)
  obtain ⟨l, hl⟩ : ∃ l, s.levels[i]? = some l := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have hi : s.levels[i]! = l := by simp [getElem!_def, hl]
  rw [hi]
  exact foldLevel_costs merkle opening s sized lows inv hmono openCost hopen state pool i l hl hb.1 hb.2

end VerifierCircuit.Count

end
