module

public import Pi1.Proof.HonestSpecTablesTrace
public import Pi1.Proof.HonestSpecWeights
public import Pi1.Proof.KnowledgePure

/-!
# Compatibility within the original table capacity

The cutoff is local to the selected log. Below it each table has one view.
The comparison uses the equations on ordinary packs and the same physical columns.
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters Spec.Pi1.Keccak Pi1.Statement Finset
open LeanVM.Semantics (KeccakState keccakF1600)
open Spec.Pi1 (bits)

def required (n : ℕ) : ℕ := (n + pack - 1) / pack

/-- The layout with at most five pages and no nested packs. -/
def oldPacks (n : ℕ) : Packs :=
  let l := max (bits (required n)) 4
  ⟨l, decide (7 ≤ l ∧ required n ≤ 5 <<< (l - 3)), false⟩

def oldRoom (n : ℕ) : ℕ := 5 <<< ((oldPacks n).log - 3)
def extraRoom (n : ℕ) : ℕ := 1 <<< ((oldPacks n).log - 7)

/-- A count outside the four changed bands (or a log below the vector cutoff). -/
def Unchanged (n : ℕ) : Prop :=
  (oldPacks n).log < 7 ∨ required n ≤ oldRoom n ∨ oldRoom n + extraRoom n < required n

/-- The two thresholds at the selected log. -/
private def selected (m l : ℕ) : Packs :=
  let room := 5 <<< (l - 3)
  let overflow := decide (7 ≤ l ∧ m ≤ room + (1 <<< (l - 7)))
  ⟨l, overflow, overflow && decide (m > room)⟩

private theorem forCalls_form (n : ℕ) :
    Packs.forCalls n = selected (required n) (oldPacks n).log := by
  have hlog : (oldPacks n).log = (Packs.forCalls n).log := (forCalls_log_eq n).symm
  rw [hlog]
  let m := required n
  let l := Nat.log2 (max m 16)
  let s : Packs := if m - 2 ^ l = 0 then ⟨l, false, false⟩
    else if l ≥ 6 ∧ m - 2 ^ l ≤ 2 ^ l / 4 + 2 ^ l / 64 then
      ⟨l + 1, true, decide (m - 2 ^ l > 2 ^ l / 4)⟩ else ⟨l + 1, false, false⟩
  change s = selected m s.log
  unfold s
  split_ifs with hzero hfit
  · by_cases hl : 7 ≤ l
    · have hmain : 2 ^ l ≤ max m 16 := (Nat.le_log2 (show max m 16 ≠ 0 by omega)).mp le_rfl
      have hpow : 2 ^ l = 2 ^ (l - 7) * 128 := by
        rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, Nat.sub_add_cancel hl]
      have hp : 2 ^ (l - 3) = 2 ^ (l - 7) * 16 := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, show l - 7 + 4 = l - 3 by omega]
      have hsmall : ¬m ≤ 5 * 2 ^ (l - 3) + 2 ^ (l - 7) := by
        have := Nat.two_pow_pos (l - 7)
        omega
      simp [selected, Nat.shiftLeft_eq, hsmall]
    · simp [selected, hl]
  · have hl := hfit.1
    have hp : 2 ^ l = 2 ^ (l + 1 - 7) * 64 := by
      rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, show l + 1 - 7 + 6 = l by omega]
    have hq : 2 ^ (l + 1 - 3) = 2 ^ (l + 1 - 7) * 16 := by
      rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, show l + 1 - 7 + 4 = l + 1 - 3 by omega]
    have hroom : m ≤ 5 * 2 ^ (l + 1 - 3) + 2 ^ (l + 1 - 7) := by omega
    have he : (m - 2 ^ l > 2 ^ l / 4) ↔ m > 5 * 2 ^ (l + 1 - 3) := by omega
    simp [selected, Nat.shiftLeft_eq, show 7 ≤ l + 1 by omega, hroom, he]
  · by_cases hl : 6 ≤ l
    · have hp : 2 ^ l = 2 ^ (l + 1 - 7) * 64 := by
        rw [show (64 : ℕ) = 2 ^ 6 by decide, ← pow_add, show l + 1 - 7 + 6 = l by omega]
      have hq : 2 ^ (l + 1 - 3) = 2 ^ (l + 1 - 7) * 16 := by
        rw [show (16 : ℕ) = 2 ^ 4 by decide, ← pow_add, show l + 1 - 7 + 4 = l + 1 - 3 by omega]
      have hroom : ¬m ≤ 5 * 2 ^ (l + 1 - 3) + 2 ^ (l + 1 - 7) := by omega
      simp [selected, Nat.shiftLeft_eq, hroom]
    · simp [selected, show ¬7 ≤ l + 1 by omega]

theorem forCalls_unchanged {n : ℕ} (h : Unchanged n) :
    Packs.forCalls n = oldPacks n := by
  let l := (oldPacks n).log
  have hiff : (l ≥ 7 ∧ required n ≤ oldRoom n + extraRoom n) ↔
      (l ≥ 7 ∧ required n ≤ oldRoom n) := by
    change l < 7 ∨ _ at h
    omega
  rw [forCalls_form]
  change (⟨l, decide (l ≥ 7 ∧ required n ≤ oldRoom n + extraRoom n),
    decide (l ≥ 7 ∧ required n ≤ oldRoom n + extraRoom n) && decide (required n > oldRoom n)⟩ : Packs) =
    ⟨l, decide (l ≥ 7 ∧ required n ≤ oldRoom n), false⟩
  simp only [hiff]
  by_cases hfit : required n ≤ oldRoom n
  · simp [not_lt_of_ge hfit]
  · simp [hfit]

theorem forCalls_old_room {n : ℕ} (hn : n ≤ pack * oldRoom n) :
    Packs.forCalls n = oldPacks n := by
  apply forCalls_unchanged
  refine Or.inr (Or.inl ?_)
  unfold required
  unfold pack at hn ⊢
  omega

theorem smaller_layout_changes :
    (Packs.forCalls 1281).overflow = true ∧ (oldPacks 1281).overflow = false ∧
    (Packs.forCalls 2561).overflow = true ∧ (oldPacks 2561).overflow = false ∧
    (Packs.forCalls 5121).overflow = true ∧ (oldPacks 5121).overflow = false := by decide

/-! ## The equations with one view per table -/

namespace Ordinary

def tableCalls (s : Packs) : ℕ := pack * (s.tables.map Table.count).sum

def residualAt (s : Packs) (c : Trace) (p j l z : ℕ) : K :=
  let inputs := packInputs s c p
  let outputs := packOutputs s c p
  match s.tables.find? fun t ↦ t.first ≤ p ∧ p < t.first + t.count with
  | some t => residual inputs outputs (packWord t c (p - t.first)) j l z
  | none => rawResidual inputs outputs j l z

def transition (s : Packs) (c : Trace) (u v : E) : E :=
  ∑ p ∈ range s.count, ∑ j ∈ range 25, ∑ l ∈ range 25, ∑ z ∈ range 64,
    wt u v p j l z * ofK (residualAt s c p j l z)

def rowSum (s : Packs) (u v : E) (f : List E) (c : Trace) : E :=
  (s.tables.map fun t ↦ ownTableSum t c u v f).sum +
    pair (64 * s.calls) (rawWord s c) (rawWeight s u v f)

def bundle (s : Packs) (c : Trace) (u v : E) (k : ℕ) := rowSum s u v (unitFactors k) c

def roundConstants (packs : Packs) (u v : E) : E :=
  let bit := v ^ 25
  let column := Spec.Pi1.Keccak.sum 5 fun y ↦ (v ^ 5) ^ y
  let here := 1 + v * column
  let next := v ^ 4 * column
  let weight (j z : Nat) : E := if j = 23 then bit ^ z else here * bit ^ z + next * bit ^ ((z + 1) % 64)
  let rounds := Spec.Pi1.Keccak.sum 24 fun j ↦
    (bit ^ 64) ^ (j + 1) * Spec.Pi1.Keccak.sum 64 fun z ↦ if (keccakRC.getD j 0).toNat.testBit z then weight j z else 0
  let packsSum := (packs.tables.map fun t ↦ packRun u t.first t.log).sum
  rounds * packsSum * ofK (embed fun _ ↦ true)

def honestTrace (s : Packs) (inputs : ℕ → KeccakState) : Trace := fun i ↦
  match s.tables.find? fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars with
  | some t =>
    let x := (i - t.start) / 2 ^ t.rowVars
    let w := (i - t.start) % 2 ^ t.rowVars
    let p := w % 2 ^ t.pageLog + w / 2 ^ (t.pageLog + 13) * 2 ^ t.pageLog
    let q := w / 2 ^ t.pageLog % 2 ^ 13
    let j := q / 64 % 8 + 8 * (q / 64 / 8 / 5)
    if j < 24 then honestB (states inputs (t.first + p)) j (x + 5 * (q / 64 / 8 % 5)) (q % 64) else 0
  | none =>
    let row := i - s.bWords
    let l := row / s.calls
    let c := row % s.calls
    if i < s.bWords + 64 * s.calls then
      if c < tableCalls s then
        K.ofLane (if l < 25 then LeanVM.Semantics.Keccak.lane (inputs c) l
          else LeanVM.Semantics.Keccak.lane (keccakF1600 (inputs c)) (l - 25))
      else 0
    else 0

end Ordinary

variable {s : Packs} {t : Table}

theorem no_nested (hs : s.nested = false) (ht : t ∈ s.tables) : t.nestedPacks = 0 := by
  unfold Packs.tables at ht
  split at ht
  · simp [List.mem_singleton.mp ht, Table.nestedPacks]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> simp [Table.nestedPacks, hs]

theorem tableCalls_base (hs : s.nested = false) : s.tableCalls = Ordinary.tableCalls s := by
  have h : ∀ t ∈ s.tables, t.capacity = t.count := by
    intro t ht
    rw [Table.capacity, no_nested hs ht, add_zero]
  rw [Packs.tableCalls, Ordinary.tableCalls, List.map_congr_left h]

theorem roundConstants_base (hs : s.nested = false) (u v : E) :
    roundConstants s u v = Ordinary.roundConstants s u v := by
  have h : ∀ t ∈ s.tables, packSum u t = packRun u t.first t.log := by
    intro t ht
    simp [packSum, no_nested hs ht]
  unfold roundConstants
  change _ * (s.tables.map (packSum u)).sum * _ = _
  rw [List.map_congr_left h]
  rfl

theorem terminal_base_of_empty (hs : s.nested = false) (ht : t ∈ s.tables) (u v : E) (f r : List E) :
    terminal t u v f r = ownTerminal t u v f r ∧
    linearWeight t u v = ownLinearWeight t u v ∧
    productWeight t u v f = ownProductWeight t u v f := by
  have h := no_nested hs ht
  refine ⟨by simp [terminal, h], ?_, ?_⟩ <;> funext x <;>
    simp [linearWeight, productWeight, dense, h]

theorem views_base (hs : s.nested = false) (c : Trace) :
    s.views c = s.tables.map fun a ↦ (a, c) := by
  cases ho : s.overflow <;>
    simp [Packs.views, Packs.tables, Table.views,
      Table.nestedPacks, ho, hs]

theorem residualAt_base (hs : s.nested = false) (c : Trace) (p j l z : ℕ) :
    residualAt s c p j l z = Ordinary.residualAt s c p j l z := by
  unfold residualAt Ordinary.residualAt
  rw [views_base hs, List.find?_map]
  dsimp only [Function.comp_def, holds, packInputs, packOutputs]
  cases s.tables.find? (fun t ↦ decide (t.first ≤ p ∧ p < t.first + t.count)) <;> rfl

theorem transition_base (hs : s.nested = false) (c : Trace) (u v : E) :
    transition s c u v = Ordinary.transition s c u v := by
  simp only [transition, residualAt_base hs]
  rfl

theorem rowSum_base (hs : s.nested = false) (c : Trace) (u v : E) (f : List E) :
    rowSum s u v f c = Ordinary.rowSum s u v f c := by
  rw [rowSum_eq, views_base hs, List.map_map, Ordinary.rowSum]
  rfl

theorem bundle_base (hs : s.nested = false) (c : Trace) (u v : E) :
    bundle s c u v = Ordinary.bundle s c u v := by
  funext k
  exact rowSum_base hs c u v (unitFactors k)

theorem honestTrace_base (hs : s.nested = false) (inputs : ℕ → KeccakState) :
    honestTrace s inputs = Ordinary.honestTrace s inputs := by
  funext i
  unfold honestTrace Ordinary.honestTrace
  cases hf : s.tables.find? (fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars) with
  | none => simp only [laneAt, tableCalls_base hs]
  | some t =>
    have ht := List.mem_of_find?_eq_some hf
    simp only [wordAt, writeB, decodeWord, no_nested hs ht, or_true, ↓reduceIte]

theorem trace_base (hs : s.nested = false) (inputs : ℕ → KeccakState) (i : ℕ) :
    (Spec.Pi1.Prover.trace s inputs).getD i 0 = Ordinary.honestTrace s inputs i := by
  rw [Honest.trace_getD, honestTrace_base hs]

/-- The aligned lane runs give the same raw terminal on every sufficiently long point. -/
def runTerminal (s : Packs) (u v : E) (f r : List E) : E :=
  (List.range f.length).foldl (fun acc k ↦
    acc + f.getD k 0 * Generic.runConjugate s r (phi u k) (phi v k) fun i ↦ K.powTwoPow (unit i) k) 0

theorem runTerminal_eq (s : Packs) (u v : E) (f r : List E) (hr : s.callVars + 6 ≤ r.length) :
    runTerminal s u v f r = rawTerminal s u v f r := by
  simp only [runTerminal, rawTerminal, Generic.runConjugate_eq s hr]

/-- The physical layout and all the equations used to reuse the trace and the checks. -/
def Transfers (a b : Packs) : Prop :=
  (⟨a.log, a.overflow, false⟩ : Packs) = b ∧ a.tableCalls = Ordinary.tableCalls b ∧ a.bWords = b.bWords ∧
  roundConstants a = Ordinary.roundConstants b ∧ transition a = Ordinary.transition b ∧
  bundle a = Ordinary.bundle b ∧ rowSum a = Ordinary.rowSum b ∧
  honestTrace a = Ordinary.honestTrace b ∧
  (∀ t ∈ a.tables, terminal t = ownTerminal t) ∧
  (∀ u v f r, a.callVars + 6 ≤ r.length → runTerminal a u v f r = rawTerminal b u v f r)

theorem transfers {n : ℕ} (h : Unchanged n) : Transfers (Packs.forCalls n) (oldPacks n) := by
  rw [forCalls_unchanged h]
  have hs : (oldPacks n).nested = false := rfl
  refine ⟨rfl, tableCalls_base hs, rfl, funext fun u ↦ funext (roundConstants_base hs u),
    funext fun c ↦ funext fun u ↦ funext (transition_base hs c u),
    funext fun c ↦ funext fun u ↦ funext (bundle_base hs c u),
    funext fun u ↦ funext fun v ↦ funext fun f ↦ funext fun c ↦ rowSum_base hs c u v f,
    funext (honestTrace_base hs), ?_, runTerminal_eq _⟩
  intro t ht
  funext u v f r
  exact (terminal_base_of_empty hs ht u v f r).1

theorem transfers_old_room {n : ℕ} (hn : n ≤ pack * oldRoom n) :
    Transfers (Packs.forCalls n) (oldPacks n) := by
  apply transfers
  unfold pack at hn
  unfold Unchanged required pack
  omega

def changedBand (n : ℕ) : Prop :=
  (1281 ≤ n ∧ n ≤ 1296) ∨ (2561 ≤ n ∧ n ≤ 2592) ∨
  (5121 ≤ n ∧ n ≤ 5184) ∨ (10241 ≤ n ∧ n ≤ 10368)

theorem selected_log_le {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    (oldPacks n).log ≤ k ↔ n ≤ 16 * 2 ^ k := by
  change max (Spec.Scalar.log2Ceil (required n)) 4 ≤ k ↔ _
  rw [max_le_iff, and_iff_left hk]
  have hr : required n ≤ 2 ^ k ↔ n ≤ 16 * 2 ^ k := by unfold required pack; omega
  rw [← hr]
  refine ⟨fun h ↦ (le_two_pow_bits _).trans (Nat.pow_le_pow_right two_pos h), fun h ↦ ?_⟩
  unfold Spec.Scalar.log2Ceil
  split_ifs with hsmall
  · omega
  · have hlt : Nat.log2 (required n - 1) < k := (Nat.log2_lt (by omega)).mpr (by omega)
    exact hlt

theorem unchanged_iff {n : ℕ} (hn : n ≤ 10368) : Unchanged n ↔ ¬changedBand n := by
  have h6 := selected_log_le (k := 6) (by decide) n
  have h7 := selected_log_le (k := 7) (by decide) n
  have h8 := selected_log_le (k := 8) (by decide) n
  have h9 := selected_log_le (k := 9) (by decide) n
  have h10 := selected_log_le (k := 10) (by decide) n
  norm_num at h6 h7 h8 h9 h10
  unfold Unchanged required oldRoom extraRoom pack changedBand
  have casesLog : (oldPacks n).log ≤ 6 ∨ (oldPacks n).log = 7 ∨
      (oldPacks n).log = 8 ∨ (oldPacks n).log = 9 ∨
      (oldPacks n).log = 10 := by omega
  rcases casesLog with h | h | h | h | h
  · omega
  all_goals rw [h]; norm_num [Nat.shiftLeft_eq]; omega

theorem changed_iff {n : ℕ} (hn : n ≤ 10368) :
    (Packs.forCalls n).overflow ≠ (oldPacks n).overflow ↔ changedBand n := by
  have h := unchanged_iff hn
  rw [← not_iff_not, not_not, ← h]
  refine ⟨fun he ↦ ?_, fun hu ↦ by rw [forCalls_unchanged hu]⟩
  let l := (oldPacks n).log
  rw [forCalls_form] at he
  change decide (7 ≤ l ∧ required n ≤ oldRoom n + extraRoom n) =
    decide (7 ≤ l ∧ required n ≤ oldRoom n) at he
  have heq : (7 ≤ l ∧ required n ≤ oldRoom n + extraRoom n) ↔ (7 ≤ l ∧ required n ≤ oldRoom n) := by
    constructor
    · intro hfit
      apply of_decide_eq_true
      rw [← he]
      exact decide_eq_true hfit
    · intro hold
      omega
  change l < 7 ∨ required n ≤ oldRoom n ∨ oldRoom n + extraRoom n < required n
  omega

theorem transfers_outside_bands {n : ℕ} (hn : n ≤ 10368) (hb : ¬changedBand n) :
    Transfers (Packs.forCalls n) (oldPacks n) :=
  transfers ((unchanged_iff hn).mpr hb)

namespace Direct

open Spec.Pi1

theorem weights_base (hs : s.nested = false) (ht : t ∈ s.tables) (hv : s.overflow → 3 ≤ s.log)
    (u v : E) (f : List E) {x row : ℕ} (hx : x < 5) (hr : row < 2 ^ t.rowVars) :
    ((Prover.linearTables s u (Prover.Weights.new v) t).getD x #[]).getD row 0 = ownLinearWeight t u v x row ∧
    ((Prover.productTables s u (Prover.Weights.new v) t f).getD x #[]).getD row 0 = ownProductWeight t u v f x row := by
  obtain ⟨_, hl, hp⟩ := terminal_base_of_empty hs ht u v f []
  rw [Honest.linearTables_eq s u v ht hv hx hr, Honest.productTables_eq s u v ht hv f hx hr, hl, hp]
  exact ⟨rfl, rfl⟩

theorem terms_base (hs : s.nested = false) (hv : s.overflow → 3 ≤ s.log) (u v : E)
    (W1 : Array K) {k : ℕ} (hk : k < 64) :
    (Prover.terms s u (Prover.Weights.new v) W1
      (s.tables.map (Prover.linearTables s u (Prover.Weights.new v)))).getD k 0 =
      Ordinary.bundle s (fun i ↦ W1.getD i 0) u v k := by
  rw [Honest.terms_eq s u v hv W1 hk, bundle_base hs]

end Direct

namespace Generic

open Spec.Transcript (ChannelM)
variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem roundConstants_base (hs : s.nested = false) (u v : E) :
    (Spec.Pi1.Generic.roundConstants s u v : ChannelM m E) = pure (Ordinary.roundConstants s u v) := by
  rw [roundConstants_eq, Pi1.Proof.roundConstants_base hs]

theorem terminal_base (hs : s.nested = false) (ht : t ∈ s.tables) (u v : E) (f r : List E) :
    (Spec.Pi1.Generic.terminal t u v f r : ChannelM m (Spec.Pi1.Generic.Terminal E)) =
      Spec.Pi1.Generic.ownTerminal t u v f r := by
  simp [Spec.Pi1.Generic.terminal, no_nested hs ht]

theorem rawTerminal_base (s : Packs) (u v : E) (f r : List E) (hr : 10 + s.log ≤ r.length) :
    (Spec.Pi1.Generic.rawTerminal s u v f r : ChannelM m E) = pure (runTerminal s u v f r) := by
  have hl : s.callVars + 6 ≤ r.length := by unfold Packs.callVars; omega
  rw [rawTerminal_eq s u v f r hr, runTerminal_eq s u v f r hl]

end Generic

end Pi1.Proof

end
