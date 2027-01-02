module

public import Pi1.Proof.Transition
public import Pi1.Proof.TerminalEq
public import Pi1.Proof.PagesLayout

/-!
# The honest trace of the packed χ argument

The honest words `B_j` are `ρπθ` of the states after `j` rounds (`honestB`), so every residual is zero
(`residual_honest`). The honest trace (`honestTrace`) puts these words in the columns `B(x)` of each table and the
calls' lanes in the raw lanes, zero past the tables' calls. So the calls of the tables have their inputs and outputs
(`input_honest`, `output_honest`), and the weighted sum is zero at every `(u, v)` (**`polyV_honest`**).
-/

@[expose] public section

namespace Pi1.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.Pi1.Keccak Pi1.Statement Finset Polynomial LeanPcs.Field
open Base.Keccak
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-! ## The honest words -/

/-- The honest word of round `j`, lane `l`, bit `z` of sixteen states is `ρπθ` of the states after `j` rounds. -/
def honestB (states : ℕ → KeccakState) (j l z : ℕ) : K :=
  wordOf (fun i ↦ KeccakBits.rhoPi (KeccakBits.theta (stAfter (inputBits states i) j))) l z

theorem piInv_keccakPi : ∀ l < 25, piInv (keccakPi l) = l := by decide

theorem wordOf_rhoPi (s : ℕ → Bits) {l z : ℕ} (hl : l < 25) (hz : z < 64) :
    wordOf (fun i ↦ KeccakBits.rhoPi (s i)) (keccakPi l) ((z + keccakRho.getD l 0) % 64) = wordOf s l z := by
  have hr64 : rho l < 64 := by
    have : ∀ j < 25, rho j < 64 := by decide
    exact this l hl
  simp only [wordOf, KeccakBits.rhoPi, piInv_keccakPi l hl, rho_eq l hl]
  rw [show ((z + rho l) % 64 + 64 - rho l) % 64 = z by omega]

theorem honestB_word (states : ℕ → KeccakState) (j : ℕ) :
    ∀ l < 25, ∀ z < 64, honestB states j l z =
      wordOf (fun i ↦ KeccakBits.rhoPi (KeccakBits.theta (stAfter (inputBits states i) j))) l z :=
  fun _ _ _ _ ↦ rfl

private theorem add_self (a : K) : a + a = 0 := CharTwo.add_self_eq_zero a

/-- **The honest words leave every residual zero.** -/
theorem residual_honest (states : ℕ → KeccakState) {j l z : ℕ} (hj : j < 25) (hl : l < 25) (hz : z < 64) :
    residual states (fun i ↦ keccakF1600 (states i)) (honestB states) j l z = 0 := by
  rcases Nat.lt_or_ge j 24 with hj24 | hj24
  · rcases j with _ | k
    · simp only [Spec.Pi1.Keccak.residual, ↓reduceIte, honestB, wordOf_rhoPi _ hl hz, laneWord_eq,
        thetaWord_embed]
      exact add_self _
    · simp only [Spec.Pi1.Keccak.residual, Nat.add_one_ne_zero, hj24, ↓reduceIte, Nat.add_sub_cancel, honestB,
        wordOf_rhoPi _ hl hz]
      rw [thetaWord_congr (fun l' hl' z' hz' ↦ chiWord_after (by omega) (honestB_word states _) hl' hz') hl hz,
        thetaWord_embed]
      exact add_self _
  · obtain rfl : j = 24 := by omega
    simp only [Spec.Pi1.Keccak.residual, Nat.reduceEqDiff, lt_self_iff_false, ↓reduceIte]
    rw [chiWord_after (by omega) (honestB_word states _) hl hz, laneWord_eq, wordOf, wordOf]
    rw [embed_congr fun i _ ↦ show laneBits (keccakF1600 (states i)) l z = stAfter (inputBits states i) 24 l z by
      rw [stAfter_24]; exact keccakF_bits (states i) l hl z hz]
    exact add_self _

theorem laneWord_congr {ins ins' : ℕ → KeccakState} (h : ∀ i < 16, ins i = ins' i) (l z : ℕ) :
    laneWord ins l z = laneWord ins' l z :=
  embed_congr fun i hi ↦ by rw [h i hi]

/-- A residual reads the states below `16` and the words in range only. -/
theorem residual_congr {ins ins' outs outs' : ℕ → KeccakState} {B B' : ℕ → ℕ → ℕ → K}
    (hi : ∀ i < 16, ins i = ins' i) (ho : ∀ i < 16, outs i = outs' i)
    (hB : ∀ j < 24, ∀ l < 25, ∀ z < 64, B j l z = B' j l z) {j l z : ℕ} (hj : j < 25) (hl : l < 25) (hz : z < 64) :
    residual ins outs B j l z = residual ins' outs' B' j l z := by
  have hp := keccakPi_lt l hl
  have hm : (z + keccakRho.getD l 0) % 64 < 64 := Nat.mod_lt _ (by norm_num)
  simp only [Spec.Pi1.Keccak.residual]
  split_ifs with h0 h24
  · rw [hB 0 (by omega) _ hp _ hm, thetaWord_congr (fun l hl z hz ↦ laneWord_congr hi l z) hl hz]
  · rw [hB j h24 _ hp _ hm, thetaWord_congr (fun l hl z hz ↦ chiWord_congr (hB (j - 1) (by omega)) _ hl hz) hl hz]
  · rw [laneWord_congr ho, chiWord_congr (hB 23 (by omega)) _ hl hz]

/-! ## The honest trace -/

variable (packs : Packs) (inputs : ℕ → KeccakState)

variable {s : Packs} {t : Table}

/-- Decode a physical column offset into a global pack and a logical row. -/
def decodeWord (t : Table) (w : ℕ) : ℕ × ℕ :=
  let p := w % 2 ^ t.pageLog + w / 2 ^ (t.pageLog + 13) * 2 ^ t.pageLog
  let q := w / 2 ^ t.pageLog % 2 ^ 13
  if q < 7680 ∨ t.nestedPacks = 0 then (t.first + p, q)
  else (t.first + t.count + p % t.nestedPacks, p / t.nestedPacks * 512 + q % 512)

theorem decode_word {q : ℕ} (p : ℕ) (hq : q < 8192) :
    decodeWord t (t.word p q) =
      if q < 7680 ∨ t.nestedPacks = 0 then (t.first + p, q)
      else (t.first + t.count + p % t.nestedPacks, p / t.nestedPacks * 512 + q % 512) := by
  have hlt : q < 2 ^ 13 := hq
  have hp : t.word p q % 2 ^ t.pageLog + t.word p q / 2 ^ (t.pageLog + 13) * 2 ^ t.pageLog = p := by
    rw [word_mod, pow_add, ← Nat.div_div_eq_div_mul, word_div, Nat.add_mul_div_left _ _ (by positivity),
      Nat.div_eq_of_lt hlt, zero_add, Nat.mod_add_div']
  have hr : t.word p q / 2 ^ t.pageLog % 2 ^ 13 = q := by
    rw [word_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
  simp only [decodeWord, hp, hr]

theorem decode_ordinary (t : Table) (p : ℕ) {q : ℕ} (hq : q < 7680) :
    decodeWord t (t.word p q) = (t.first + p, q) := by
  rw [decode_word (q := q) p (by omega), ite_eq_left (Or.inl hq)]

theorem decode_nested {e q : ℕ} (he : e < t.nestedPacks) :
    decodeWord t (t.nestedWord e q) = (t.first + t.count + e, q) := by
  rw [Table.nestedWord, decode_word (q := 7680 + q % 512) _ (by omega), ite_eq_right (by omega), mul_comm (q / 512),
    (split_address he (q / 512)).1, (split_address he (q / 512)).2]
  congr 1
  omega

theorem address_lt (ht : t ∈ s.tables) {p q : ℕ} (hp : p < t.capacity) (hq : q < 7680) :
    t.address p q < 2 ^ t.rowVars := by
  let j := q / 64 % 8 + 8 * (q / 64 / 8 / 5)
  let y := q / 64 / 8 % 5
  have hj : j < 24 := by unfold j; omega
  have hy : y < 5 := Nat.mod_lt _ (by decide)
  have hq' : q % 64 + 64 * plane j y = q := by unfold plane j y; omega
  have h := placed_lt ht hp hj hy (Nat.mod_lt q (by decide))
  rwa [Table.placed, hq'] at h

theorem decode_address (_ht : t ∈ s.tables) {p q : ℕ} (hp : p < t.capacity) (hq : q < 7680) :
    decodeWord t (t.address p q) = (t.first + p, q) := by
  rw [Table.address]
  split
  · exact decode_ordinary t p hq
  · unfold Table.capacity at hp
    have he : p - t.count < t.nestedPacks := by omega
    rw [decode_nested he]
    congr 1
    omega

/-- The global B word determines table, column, logical pack and pack row.
No physical word used here can also be a raw lane. -/
theorem physical_injective {a b : Table} (ha : a ∈ s.tables) (hb : b ∈ s.tables)
    {x y p p' q q' : ℕ} (hx : x < 5) (hy : y < 5) (hp : p < a.capacity) (hp' : p' < b.capacity)
    (hq : q < 7680) (hq' : q' < 7680)
    (h : a.column x + a.address p q = b.column y + b.address p' q') :
    a = b ∧ x = y ∧ p = p' ∧ q = q' ∧ a.column x + a.address p q < s.bWords := by
  have hw := address_lt ha hp hq
  obtain ⟨rfl, hxy, he⟩ := columns_injective ha hb hx hy hw (address_lt hb hp' hq') h
  have hd := congrArg (decodeWord a) he
  rw [decode_address ha hp hq, decode_address hb hp' hq', Prod.mk.injEq, Nat.add_left_cancel_iff] at hd
  exact ⟨rfl, hxy, hd.1, hd.2, before_raw ha hx hw⟩

/-- The first packs retain their ordinary addresses. -/
theorem address_base {p : ℕ} (hp : p < t.count) (q : ℕ) : t.address p q = t.word p q := by
  rw [Table.address, ite_eq_left hp]

def writeB (B : ℕ → ℕ → ℕ → ℕ → K) (t : Table) (x w : ℕ) : K :=
  let (p, q) := decodeWord t w
  let j := q / 64 % 8 + 8 * (q / 64 / 8 / 5)
  if j < 24 then B p j (x + 5 * (q / 64 / 8 % 5)) (q % 64) else 0

def states (inputs : ℕ → KeccakState) (p k : ℕ) := inputs (16 * p + k)

def laneAt (s : Packs) (inputs outputs : ℕ → KeccakState) (row : ℕ) : K :=
  let (l, i) := (row / s.calls, row % s.calls)
  if i < s.tableCalls then
    K.ofLane (if l < 25 then LeanVM.Semantics.Keccak.lane (inputs i) l
      else LeanVM.Semantics.Keccak.lane (outputs i) (l - 25))
  else 0

/-- The honest column word at a physical address. -/
def wordAt (t : Table) (x w : ℕ) : K := writeB (fun p ↦ honestB (states inputs p)) t x w

/-- **The honest trace** of the calls `inputs`. -/
def honestTrace : Trace := fun i ↦
  match packs.tables.find? fun t ↦ t.start ≤ i ∧ i < t.start + 5 * 2 ^ t.rowVars with
  | some t => wordAt inputs t ((i - t.start) / 2 ^ t.rowVars) ((i - t.start) % 2 ^ t.rowVars)
  | none =>
    if i < packs.bWords + 64 * packs.calls then
      laneAt packs inputs (fun k ↦ keccakF1600 (inputs k)) (i - packs.bWords)
    else 0

theorem read_honest (ht : t ∈ s.tables) {x w : ℕ} (hx : x < 5) (hw : w < 2 ^ t.rowVars) :
    honestTrace s inputs (t.column x + w) = writeB (fun p ↦ honestB (states inputs p)) t x w := by
  obtain ⟨h₁, h₂⟩ := column_bounds (t := t) hx hw
  rw [honestTrace, find?_column s ht h₁ h₂]
  simp only [wordAt, Table.column, add_assoc, Nat.add_sub_cancel_left]
  rw [add_comm _ w, mul_comm x, (split_address hw x).1, (split_address hw x).2]

theorem writeB_eq {w p j l z : ℕ} (hj : j < 24) (hl : l < 25) (hz : z < 64)
    (hw : decodeWord t w = (p, z + 64 * plane j (l / 5))) :
    writeB (fun p ↦ honestB (states inputs p)) t (l % 5) w = honestB (states inputs p) j l z := by
  let q := z + 64 * plane j (l / 5)
  have hj' : q / 64 % 8 + 8 * (q / 64 / 8 / 5) = j := by unfold q plane; omega
  have hl' : l % 5 + 5 * (q / 64 / 8 % 5) = l := by unfold q plane; omega
  have hz' : q % 64 = z := by unfold q; omega
  change decodeWord t w = (p, q) at hw
  simp only [writeB, hw, hj', hl', hz', hj, ↓reduceIte]

theorem packWord_honest {a : Table} {b : Trace} (ht : (a, b) ∈ packs.views (honestTrace packs inputs))
    {p j l z : ℕ} (hp : p < a.count) (hj : j < 24) (hl : l < 25) (hz : z < 64) :
    packWord a b p j l z = honestB (states inputs (a.first + p)) j l z := by
  have hq := used_row hj (show l / 5 < 5 by omega) hz
  have hrow := row_lt a (view_pageLog ht) hp hj (show l / 5 < 5 by omega) hz
  obtain ⟨t, htm, hmem⟩ := List.mem_flatMap.mp ht
  have hcases : (a = t ∧ b = honestTrace packs inputs) ∨
      (0 < t.nestedPacks ∧ a = t.nestedTable ∧ b = t.pull (honestTrace packs inputs)) := by
    unfold Table.views at hmem
    split at hmem
    · rename_i hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
      exact hmem.imp_right (fun h ↦ ⟨hs, h⟩)
    · exact Or.inl (Prod.mk.inj (List.mem_singleton.mp hmem))
  rcases hcases with ⟨ha, rfl⟩ | ⟨hs, ha, rfl⟩ <;> subst a
  · change honestTrace packs inputs (t.column (l % 5) + t.word p (z + 64 * plane j (l / 5))) = _
    change t.word p (z + 64 * plane j (l / 5)) < 2 ^ t.rowVars at hrow
    rw [read_honest inputs htm (Nat.mod_lt l (by decide)) hrow]
    exact writeB_eq inputs hj hl hz (decode_ordinary t p hq)
  · rw [virtual_count hs] at hp
    have hpage := nested_page htm hs
    have hq' : z + 64 * plane j (l / 5) < 8192 := by omega
    rw [pull_packWord _ hp hj hl hz, read_honest inputs htm (Nat.mod_lt _ (by decide)) (nested_bounds hpage hp hq').2]
    exact writeB_eq inputs hj hl hz (decode_nested hp)

theorem laneAt_eq {l c : ℕ} (hc : c < packs.calls) :
    (l * packs.calls + c) / packs.calls = l ∧ (l * packs.calls + c) % packs.calls = c := by
  have hpos : 0 < packs.calls := by omega
  refine ⟨?_, ?_⟩
  · rw [add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hc, zero_add]
  · rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc]

theorem rawLane_honest {l c : ℕ} (hl : l < 50) (hc : c < packs.calls) :
    rawLane packs (honestTrace packs inputs) l c =
      laneAt packs inputs (fun i ↦ keccakF1600 (inputs i)) (l * packs.calls + c) := by
  have hle : l * packs.calls + c < 64 * packs.calls := by
    have : l * packs.calls ≤ 49 * packs.calls := Nat.mul_le_mul_right _ (by omega)
    omega
  rw [rawLane, honestTrace, find?_column_none packs (by omega)]
  dsimp only
  simp only [show packs.bWords + l * packs.calls + c < packs.bWords + 64 * packs.calls by omega, ↓reduceIte]
  rw [add_assoc, Nat.add_sub_cancel_left]

theorem input_honest (hv : packs.overflow → 3 ≤ packs.log) {c : ℕ} (hc : c < packs.tableCalls) :
    input packs (honestTrace packs inputs) c = inputs c := by
  have hc' := hc.trans_le (tableCalls_le_calls packs hv)
  apply Vector.ext
  intro l hl
  obtain ⟨h1, h2⟩ := laneAt_eq packs (l := l) hc'
  simp [input, rawLane_honest packs inputs (show l < 50 by omega) hc', laneAt, h1, h2, hl, hc,
    LeanVM.Semantics.Keccak.lane]

theorem output_honest (hv : packs.overflow → 3 ≤ packs.log) {c : ℕ} (hc : c < packs.tableCalls) :
    output packs (honestTrace packs inputs) c = keccakF1600 (inputs c) := by
  have hc' := hc.trans_le (tableCalls_le_calls packs hv)
  apply Vector.ext
  intro l hl
  obtain ⟨h1, h2⟩ := laneAt_eq packs (l := 25 + l) hc'
  simp [output, rawLane_honest packs inputs (show 25 + l < 50 by omega) hc', laneAt, h1, h2, hl, hc,
    LeanVM.Semantics.Keccak.lane]

/-- The raw lanes of a call past the tables are zero. -/
theorem rawLane_past {l c : ℕ} (hl : l < 50) (h1 : packs.tableCalls ≤ c) (h2 : c < packs.calls) :
    rawLane packs (honestTrace packs inputs) l c = 0 := by
  obtain ⟨e1, e2⟩ := laneAt_eq packs (l := l) h2
  rw [rawLane_honest packs inputs hl h2, laneAt]
  simp only [e2, show ¬ c < packs.tableCalls by omega, ↓reduceIte]

theorem laneWord_zero {states : ℕ → KeccakState}
    (h : ∀ i < 16, ∀ l < 25, LeanVM.Semantics.Keccak.lane (states i) l = 0) {l : ℕ} (hl : l < 25) (z : ℕ) :
    laneWord states l z = 0 :=
  (embed_congr (b := fun _ ↦ false) fun i hi ↦ by simp [h i hi l hl]).trans embed_false

theorem res_honest (hv : packs.overflow → 3 ≤ packs.log) {p j l z : ℕ} (hp : p < packs.count) (hj : j < 25)
    (hl : l < 25) (hz : z < 64) : res packs (honestTrace packs inputs) p j l z = 0 := by
  rw [res, residualAt]
  cases hf : (packs.views (honestTrace packs inputs)).find? (holds p) with
  | some a =>
    obtain ⟨t, b⟩ := a
    have hsome := List.find?_some hf
    simp only [holds, decide_eq_true_eq] at hsome
    obtain ⟨ht1, ht2⟩ := hsome
    have ht := List.mem_of_find?_eq_some hf
    have hc : ∀ i < 16, 16 * p + i < packs.tableCalls := fun i hi ↦ by
      have : t.first + t.count ≤ tablePacks packs := (views_consecutive _ _).end_le ht
      rw [tableCalls_eq, pack]
      omega
    dsimp only
    unfold packInputs packOutputs
    rw [residual_congr (fun i hi ↦ input_honest packs inputs hv (hc i hi))
      (fun i hi ↦ output_honest packs inputs hv (hc i hi))
      (fun j hj l hl z hz ↦ packWord_honest packs inputs ht (show p - t.first < t.count by omega) hj hl hz) hj hl hz,
      show t.first + (p - t.first) = p by omega]
    exact residual_honest _ hj hl hz
  | none =>
    have hpast : tablePacks packs ≤ p := by
      by_contra! h
      obtain ⟨a, ha, h₁, h₂⟩ := (views_consecutive packs (honestTrace packs inputs)).exists_view (Nat.zero_le _) h
      exact absurd (List.find?_eq_none.mp hf a ha) (by simp [holds, h₁, h₂])
    have h1 : packs.tableCalls ≤ 16 * p := by rw [tableCalls_eq, pack]; omega
    rw [Packs.count] at hp
    have h2 : 16 * p + 16 ≤ packs.calls := by rw [Packs.calls, pack]; omega
    have hin : ∀ i < 16, ∀ l < 25,
        LeanVM.Semantics.Keccak.lane (input packs (honestTrace packs inputs) (16 * p + i)) l = 0 :=
      fun i hi l hl ↦ by
        have := rawLane_past packs inputs (show l < 50 by omega) (show packs.tableCalls ≤ 16 * p + i by omega)
          (show 16 * p + i < packs.calls by omega)
        simp [input, LeanVM.Semantics.Keccak.lane, hl, this]
    have hout : ∀ i < 16, ∀ l < 25,
        LeanVM.Semantics.Keccak.lane (output packs (honestTrace packs inputs) (16 * p + i)) l = 0 :=
      fun i hi l hl ↦ by
        have := rawLane_past packs inputs (show 25 + l < 50 by omega) (show packs.tableCalls ≤ 16 * p + i by omega)
          (show 16 * p + i < packs.calls by omega)
        simp [output, LeanVM.Semantics.Keccak.lane, hl, this]
    simp only [rawResidual]
    unfold packInputs packOutputs
    split_ifs
    · rw [thetaWord_congr (a' := fun _ _ ↦ 0) (fun l hl z _ ↦ laneWord_zero hin hl z) hl hz]
      simp [thetaWord, columnWord]
    · exact laneWord_zero hout hl z
    · rfl

theorem take_succ_getD {l : List E} {n : ℕ} (h : n < l.length) : l.take (n + 1) = l.take n ++ [l.getD n 0] := by
  rw [List.take_add_one, List.getElem?_eq_getElem h, List.getD_eq_getElem _ _ h]
  rfl

/-- **The honest trace leaves the weighted sum zero.** -/
theorem polyV_honest (hv : packs.overflow → 3 ≤ packs.log) (u : E) :
    polyV packs (honestTrace packs inputs) u = 0 :=
  sum_eq_zero fun j hj ↦ sum_eq_zero fun l hl ↦ sum_eq_zero fun z hz ↦ by
    rw [sum_eq_zero fun p hp ↦ by
      rw [res_honest packs inputs hv (mem_range.mp hp) (mem_range.mp hj) (mem_range.mp hl) (mem_range.mp hz),
        ofK_zero, mul_zero], map_zero, zero_mul]

end Pi1.Proof

end
