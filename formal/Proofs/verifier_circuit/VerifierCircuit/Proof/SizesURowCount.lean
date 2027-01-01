module

public import VerifierCircuit.Proof.SizesUBase
public import VerifierCircuit.Proof.FinishRows
public import VerifierCircuit.Proof.BusLayoutRows
public import VerifierCircuit.Proof.SwitchChecked
public import Spec.VerifierCircuit.Universal.Shape
import LeanPcs.Field
public import VerifierCircuit.Proof.MerkleCap

/-! # The row count at a height that is data

A satisfying assignment of `Universal.rowCount` reads the count as a number `n` whose stock height
`max (log2Ceil n) floor` is the height `h` that the one-hot reads, and the returned bits as the bits of `n`
(`rowCountU_checked`). The bits above `h` are zero by the mask loop. Then the selections at `h` give the equations of
`rowCount_equations` at the height `h`.
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem value_checked {s : Builder} (hs : Allocated s) (v : Val) :
    Checked s v.value (fun _ _ => True) (fun _ _ => True) := by
  constructor
  intro a t he
  simp [Val.value] at he
  obtain ⟨-, rfl⟩ := he
  exact ⟨hs, Nat.le_refl _, trivial, fun _ _ h => ⟨h, trivial⟩⟩

/-- `select` over the heights `low..=high` reads as the value at the height `h` that the one-hot reads. -/
theorem selectHeights_checked {s : Builder} (hs : Allocated s) {height : OneHot} (hh : OneHotBound height s)
    {f : Nat → Val} (hf : ∀ k ≤ height.high, ValBound (f k) s) :
    Checked s (height.select ((List.range' height.low (height.high + 1 - height.low)).map f)) ValBound
      (fun w x => ∀ h, OneHotReads w height h → eval w x = eval w (f h)) := by
  have bound : ListBound ((List.range' height.low (height.high + 1 - height.low)).map f) s := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [List.mem_range'_1] at hk
    exact hf k (by omega)
  refine (oneHot_select_reads hs hh bound).imp (fun _ _ _ _ b => b) fun w x _ r h hr => ?_
  have lo := hr.1
  have hi := hr.high
  rw [r h hr, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range' (by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 2
  omega

/-- The bit `k` of the words `ids` under `w`. -/
def wordBit (w : Word → UInt64) (ids : List Word) (k : Nat) : Bool := (ids.map (w · == 1)).getD k false

private theorem bitE_eq_zero {b : Bool} : bitE b = 0 ↔ b = false := by cases b <;> simp [bitE]

theorem wordBit_eval {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {k : Nat} (hk : k < ids.length) : eval w (Val.ofWord ids[k]) = bitE (wordBit w ids k) := by
  rw [ofWord_eval w base.1]
  have hb : wordBit w ids k = (w ids[k] == 1) := by simp [wordBit, List.getD_eq_getElem?_getD, hk]
  rw [hb]
  rcases ok _ (List.getElem_mem hk) with e | e <;> have l := congrArg K.lane e
  · change w ids[k] = 0 at l
    simp [bitE, l]
    rfl
  · change w ids[k] = 1 at l
    simp [bitE, l]
    rfl

private theorem ofWord_injective : Function.Injective Val.ofWord := fun a b h => by
  simpa [Val.ofWord, Val.fromLimbs] using congrArg (fun v : Val => v.cells.elim 0 (·[0])) h

theorem packedLimbs_rowPrefix (w : Word → UInt64) (ids : List Word) (m : Nat) :
    ofK (packedLimbs w ((ids.map Val.ofWord).take m) 0) = eOfNat (rowPrefix w ids m) := by
  rw [rowPrefix, ← List.map_take]
  exact congrArg ofK (congrArg K.ofLane UInt64.ofNat_toNat.symm)

theorem rowPrefix_wordBit {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {k : Nat} (hk : k < ids.length) (fits : k < 64) :
    rowPrefix w ids (k + 1) = (if wordBit w ids k then 2 ^ k else 0) + rowPrefix w ids k := by
  rw [rowPrefix_succ base ok hk fits]
  simp [wordBit, List.getD_eq_getElem?_getD, hk]

private theorem prefix_bit {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {m : Nat} (fits : m ≤ 64) (j : Nat) :
    (rowPrefix w ids m).testBit j = (decide (j < m) && wordBit w ids j) := by
  rw [rowPrefix, packed_word_bit w base (ids.take m) 0 j (by simp; omega)
    (fun i hi => ok i (List.mem_of_mem_take hi))]
  by_cases h : j < m <;> simp [h, wordBit, List.getD_eq_getElem?_getD]

/-- A prefix does not grow over bits that are zero. -/
theorem rowPrefix_stable {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {a m : Nat} (am : a ≤ m) (hm : m ≤ ids.length) (fits : m ≤ 64)
    (zero : ∀ k, a ≤ k → k < m → wordBit w ids k = false) : rowPrefix w ids m = rowPrefix w ids a := by
  induction m with
  | zero =>
    obtain rfl : a = 0 := by omega
    rfl
  | succ m ih =>
    by_cases e : a = m + 1
    · rw [e]
    · rw [rowPrefix_wordBit base ok (by omega) (by omega), zero m (by omega) (by omega),
        ih (by omega) (by omega) (by omega) fun k h₁ h₂ => zero k h₁ (by omega)]
      simp

/-- Adding `x^k` to a prefix whose bits above `k` are zero removes the bit `k`. -/
theorem rowPrefix_cut {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {k m : Nat} (km : k < m) (hm : m ≤ ids.length) (fits : m ≤ 64)
    (zero : ∀ j, k < j → j < m → wordBit w ids j = false) :
    eOfNat (rowPrefix w ids m) + bitE (wordBit w ids k) * eOfNat (2 ^ k) = eOfNat (rowPrefix w ids k) := by
  rw [rowPrefix_stable base ok km hm fits fun j h₁ h₂ => zero j h₁ h₂, rowPrefix_wordBit base ok (by omega) (by omega)]
  have small := rowPrefix_lt base ok (n := k) (by omega) (by omega)
  cases wordBit w ids k
  · simp [bitE]
  · simp only [bitE, ite_true, one_mul, eOfNat, K.ofBits_two_pow_add small, LeanVM.Parameters.ofK_add]
    rw [add_comm (ofK _) (ofK _), add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- The low part `pack(bits[..H]) + top x^h [h < H]` reads as the bits below `h`. -/
theorem rowCountU_low {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {H h : Nat} (len : ids.length = H + 1) (fits : H < 64) (hH : h ≤ H)
    (zero : ∀ k, h < k → k ≤ H → wordBit w ids k = false) :
    eOfNat (rowPrefix w ids H) + bitE (wordBit w ids h) * (if h < H then eOfNat (2 ^ h) else 0) =
      eOfNat (rowPrefix w ids h) := by
  by_cases lt : h < H
  · rw [ite_eq_left lt, rowPrefix_cut base ok lt (by omega) (by omega) fun j h₁ h₂ => zero j h₁ (by omega)]
  · obtain rfl : h = H := by omega
    simp

/-- Where the top bit is zero, `pack(bits[..H - 1]) + next x^(h - 1) [h < H]` reads as the bits below `h - 1`. -/
theorem rowCountU_below {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {H h : Nat} (len : ids.length = H + 1) (fits : H < 64) (hH : h ≤ H) (pos : 0 < h)
    (zero : ∀ k, h < k → k ≤ H → wordBit w ids k = false) (top : wordBit w ids h = false) :
    eOfNat (rowPrefix w ids (H - 1)) + bitE (wordBit w ids (h - 1)) * (if h < H then eOfNat (2 ^ (h - 1)) else 0) =
      eOfNat (rowPrefix w ids (h - 1)) := by
  by_cases lt : h < H
  · rw [ite_eq_left lt, rowPrefix_cut base ok (by omega) (by omega) (by omega) fun j h₁ h₂ => ?_]
    rcases Nat.lt_or_ge h j with g | g
    · exact zero j g (by omega)
    · obtain rfl : j = h := by omega
      exact top
  · obtain rfl : h = H := by omega
    rw [ite_eq_right lt, mul_zero, add_zero]

/-- The check `below * inverse = next` has an inverse for the bits below `h - 1`. The term `c` of `top` in `below` is
free, since `next` is zero where `top` is one. -/
private theorem lower_value {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {H h : Nat} (len : ids.length = H + 1) (fits : H < 64) (hH : h ≤ H) (pos : 0 < h)
    (zero : ∀ k, h < k → k ≤ H → wordBit w ids k = false) {c inv : E}
    (sum : bitE (wordBit w ids h) + bitE (wordBit w ids (h - 1)) = 1)
    (check : (eOfNat (rowPrefix w ids (H - 1)) + bitE (wordBit w ids h) * c +
      bitE (wordBit w ids (h - 1)) * (if h < H then eOfNat (2 ^ (h - 1)) else 0)) * inv =
        bitE (wordBit w ids (h - 1))) :
    ∃ inv, eOfNat (rowPrefix w ids (h - 1)) * inv = bitE (wordBit w ids (h - 1)) := by
  cases top : wordBit w ids h
  · rw [top, show bitE false = 0 from rfl, zero_mul, add_zero,
      rowCountU_below base ok len fits hH pos zero top] at check
    exact ⟨inv, check⟩
  · rw [top, show bitE true = 1 from rfl] at sum
    refine ⟨0, ?_⟩
    rw [mul_zero, add_left_cancel (sum.trans (add_zero 1).symm)]

/-- The equations of the stock row count at the height `h` give the count and its bits. -/
private theorem rowCount_final {w : Word → UInt64} (base : Base w) {ids : List Word} (ok : ∀ i ∈ ids, IsBit ⟨w i⟩)
    {H h floor : Nat} {c : E} (len : ids.length = H + 1) (fits : H < 64) (hH : h ≤ H) (admitted : floor ≤ h)
    (zero : ∀ k, h < k → k ≤ H → wordBit w ids k = false)
    (upper : c = eOfNat (rowPrefix w ids h) + bitE (wordBit w ids h) * eOfNat (2 ^ h))
    (empty : bitE (wordBit w ids h) * eOfNat (rowPrefix w ids h) = 0)
    (lower : floor < h → bitE (wordBit w ids h) + bitE (wordBit w ids (h - 1)) = 1 ∧
      ∃ inv, eOfNat (rowPrefix w ids (h - 1)) * inv = bitE (wordBit w ids (h - 1))) :
    ∃ n, c = eOfNat n ∧ max (log2Ceil n) floor = h ∧ (ids.map Val.ofWord).map (eval w) = padBits n H := by
  have split (_ : floor < h) := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ h)] using
      rowPrefix_wordBit base ok (k := h - 1) (by omega) (by omega)
  obtain ⟨countEq, heightEq⟩ := (rowCount_equations c h floor _ _ (wordBit w ids h) (wordBit w ids (h - 1)) admitted
    (by omega) (rowPrefix_lt base ok (by omega) (by omega)) split
    (fun _ => rowPrefix_lt base ok (by omega) (by omega))).mp ⟨upper, empty, lower⟩
  have whole : (if wordBit w ids h then 2 ^ h else 0) + rowPrefix w ids h = rowPrefix w ids (H + 1) := by
    rw [← rowPrefix_wordBit base ok (by omega) (by omega)]
    exact (rowPrefix_stable base ok (by omega) (by omega) (by omega) fun k h₁ h₂ => zero k h₁ (by omega)).symm
  refine ⟨_, countEq, heightEq, ?_⟩
  rw [whole]
  apply List.ext_getElem (by simp [padBits, len])
  intro j hj _
  simp only [List.length_map] at hj
  simp [padBits, wordBit_eval base ok hj, prefix_bit base ok (by omega : H + 1 ≤ 64), show j < H + 1 by omega, bitE]

/-- A satisfying assignment reads the count as a number `n` whose stock height is the height `h` that the one-hot
reads, and the returned bits as the bits of `n` up to the largest height. -/
theorem rowCountU_checked {s : Builder} (hs : Allocated s) {count : Val} (hc : ValBound count s)
    {height : OneHot} (hh : OneHotBound height s) (floor : Nat) (admitted : floor ≤ height.low)
    (fits : height.high < 64) :
    Checked s (Universal.rowCount count height floor)
      (fun out t => ListBound out t ∧ out.length = height.high + 1)
      (fun w out => ∀ h, OneHotReads w height h →
        ∃ n, eval w count = eOfNat n ∧ max (log2Ceil n) floor = h ∧ out.map (eval w) = padBits n height.high) := by
  unfold Universal.rowCount
  dsimp only
  refine Checked.seq (value_checked hs count) fun _ s₁ hs₁ ss₁ _ => ?_
  refine Checked.seq (booleans_checked hs₁ _) fun bits s₂ hs₂ ss₂ hbits => ?_
  obtain ⟨ids, rfl, len, idsBound⟩ := hbits
  simp only [List.length_map, List.length_range] at len
  have bitsBound : ListBound (ids.map Val.ofWord) s₂ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ofWord_bound hs₂ (idsBound i hi)
  have bitBound (k : Nat) (hk : k ≤ height.high) : ValBound ((ids.map Val.ofWord)[k]!) s₂ :=
    bitsBound _ (by rw [getElem!_pos _ k (by simp; omega)]; exact List.getElem_mem _)
  refine Checked.seq (oneHot_mask_reads hs₂ (hh.grow (by omega))) fun mask s₃ hs₃ ss₃ maskBound => ?_
  refine Checked.seq (Checked.loop _ PUnit.unit _ (fun _ _ q => s₃.values.size ≤ q.values.size)
    (fun w pre _ => ∀ p ∈ pre, eval w p.2 = 0 → eval w p.1 = 0) hs₃ (Nat.le_refl _) (fun _ _ p hp => nomatch hp) ?_)
    fun _ s₄ hs₄ ss₄ ss₃₄ => ?_
  · intro pre x rest _ q split hq sq
    obtain ⟨bit, below⟩ := x
    have mem : (bit, below) ∈ ((ids.map Val.ofWord).drop 1).zip mask := by rw [split]; simp
    have bitB : ValBound bit q :=
      valBound_grow (bitsBound _ (List.mem_of_mem_drop (List.of_mem_zip mem).1)) (by omega)
    have belowB : ValBound below q := valBound_grow (maskBound _ (List.of_mem_zip mem).2) sq
    dsimp only
    refine Checked.seq (add_checked hq (constant_bound 1 q) belowB) fun sel q₁ hq₁ sq₁ selB => ?_
    refine Checked.seq (assertEqIf_checked hq₁ selB (valBound_grow bitB sq₁) (constant_bound 0 q₁))
      fun _ q₂ hq₂ sq₂ _ => ?_
    refine Checked.pure hq₂ ⟨_, rfl, by omega⟩ fun w _ guarded selEq prev => ⟨_, rfl, fun p hp => ?_⟩
    rcases List.mem_append.mp hp with hp | hp
    · exact prev p hp
    · obtain rfl := List.mem_singleton.mp hp
      intro zero
      simpa using guarded.2 (by rw [selEq, eval_constant, zero, add_zero])
  refine Checked.seq (selectHeights_checked hs₄ (hh.grow (by omega)) fun k hk =>
    valBound_grow (bitBound k hk) (by omega))
    fun top s₅ hs₅ ss₅ topB => ?_
  refine Checked.seq (pack_checked hs₅ ((ids.map Val.ofWord).take height.high) 0 (by simp; omega)
    fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)) fun packed s₆ hs₆ ss₆ packedB => ?_
  refine Checked.seq (selectHeights_checked hs₆ (hh.grow (by omega)) fun k _ => ?_) fun lowX s₇ hs₇ ss₇ lowXB => ?_
  · split <;> exact constant_bound _ _
  refine Checked.seq (mul_checked hs₇ (valBound_grow topB (by omega)) lowXB) fun prod₁ s₈ hs₈ ss₈ prod₁B => ?_
  refine Checked.seq (add_checked hs₈ (valBound_grow packedB (by omega)) prod₁B) fun low s₉ hs₉ ss₉ lowB => ?_
  refine Checked.seq (selectHeights_checked hs₉ (hh.grow (by omega)) fun k _ => constant_bound _ _)
    fun xh s₁₀ hs₁₀ ss₁₀ xhB => ?_
  refine Checked.seq (mul_checked hs₁₀ (valBound_grow topB (by omega)) xhB) fun prod₂ s₁₁ hs₁₁ ss₁₁ prod₂B => ?_
  refine Checked.seq (add_checked hs₁₁ (valBound_grow lowB (by omega)) prod₂B) fun total s₁₂ hs₁₂ ss₁₂ totalB => ?_
  refine Checked.seq (Checked.assertEq hs₁₂ (valBound_grow hc (by omega)) totalB) fun _ s₁₃ hs₁₃ ss₁₃ _ => ?_
  refine Checked.seq (mul_checked hs₁₃ (valBound_grow topB (by omega)) (valBound_grow lowB (by omega)))
    fun prod₃ s₁₄ hs₁₄ ss₁₄ prod₃B => ?_
  refine Checked.seq (Checked.assertEq hs₁₄ prod₃B (constant_bound 0 _)) fun _ s₁₅ hs₁₅ ss₁₅ _ => ?_
  refine Checked.seq (selectHeights_checked hs₁₅ (hh.grow (by omega)) fun k _ => constant_bound _ _)
    fun above s₁₆ hs₁₆ ss₁₆ aboveB => ?_
  refine (?_ : Checked s₁₆ _ (fun out t => ListBound out t ∧ out.length = height.high + 1)
    (fun w out => out = ids.map Val.ofWord ∧ ∀ h, OneHotReads w height h → floor < h → eval w above = 1 →
      eval w top + eval w ((ids.map Val.ofWord)[h - 1]!) = 1 ∧ ∃ c inv,
        (ofK (packedLimbs w ((ids.map Val.ofWord).take (height.high - 1)) 0) + eval w top * c +
          eval w ((ids.map Val.ofWord)[h - 1]!) * (if h < height.high then eOfNat (2 ^ (h - 1)) else 0)) * inv =
          eval w ((ids.map Val.ofWord)[h - 1]!))).imp (fun _ _ _ _ b => b)
    fun w out base' ⟨outEq, lower⟩ aboveR assert₂R prod₃R assert₁R totalR prod₂R xhR lowR prod₁R lowXR packedR topR
      loopR maskR boolsR _ h hr => ?_
  · split
    · refine Checked.seq (selectHeights_checked hs₁₆
      (hh.grow (by omega)) fun k hk => ?_) fun next s₁₇ hs₁₇ ss₁₇ nextB => ?_
      · split
        · exact valBound_grow (bitBound (k - 1) (by omega)) (by omega)
        · exact constant_bound _ _
      refine Checked.seq (pack_checked hs₁₇ ((ids.map Val.ofWord).take (height.high - 1)) 0 (by simp; omega)
        fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)) fun p₂ s₁₈ hs₁₈ ss₁₈ p₂B => ?_
      refine Checked.seq (selectHeights_checked hs₁₈ (hh.grow (by omega)) fun k _ => ?_) fun t₃ s₁₉ hs₁₉ ss₁₉ t₃B => ?_
      · split <;> exact constant_bound _ _
      refine Checked.seq (mul_checked hs₁₉ (valBound_grow topB (by omega)) t₃B) fun t₄ s₂₀ hs₂₀ ss₂₀ t₄B => ?_
      refine Checked.seq (add_checked hs₂₀ (valBound_grow p₂B (by omega)) t₄B) fun below₁ s₂₁ hs₂₁ ss₂₁ below₁B => ?_
      refine Checked.seq (selectHeights_checked hs₂₁ (hh.grow (by omega)) fun k _ => ?_) fun t₅ s₂₂ hs₂₂ ss₂₂ t₅B => ?_
      · split <;> exact constant_bound _ _
      refine Checked.seq (mul_checked hs₂₂ (valBound_grow nextB (by omega)) t₅B) fun t₆ s₂₃ hs₂₃ ss₂₃ t₆B => ?_
      refine Checked.seq (add_checked hs₂₃ (valBound_grow below₁B (by omega)) t₆B) fun below s₂₄ hs₂₄ ss₂₄ belowB => ?_
      refine Checked.seq (add_checked hs₂₄ (valBound_grow topB (by omega)) (valBound_grow nextB (by omega)))
        fun t₇ s₂₅ hs₂₅ ss₂₅ t₇B => ?_
      refine Checked.seq (assertEqIf_checked hs₂₅ (valBound_grow aboveB (by omega)) t₇B (constant_bound 1 _))
        fun _ s₂₆ hs₂₆ ss₂₆ _ => ?_
      refine Checked.seq (value_checked hs₂₆ below) fun v s₂₇ hs₂₇ ss₂₇ _ => ?_
      refine Checked.seq (free_checked hs₂₇ v⁻¹) fun inv s₂₈ hs₂₈ ss₂₈ invB => ?_
      refine Checked.seq (mul_checked hs₂₈ (valBound_grow belowB (by omega)) invB) fun t₈ s₂₉ hs₂₉ ss₂₉ t₈B => ?_
      refine Checked.seq (assertEqIf_checked hs₂₉ (valBound_grow aboveB (by omega)) t₈B
        (valBound_grow nextB (by omega))) fun _ s₃₀ hs₃₀ ss₃₀ _ => ?_
      refine Checked.pure hs₃₀ ⟨listBound_grow bitsBound (by omega), by simp [len]⟩
        fun w _ check₂ t₈R _ _ check₁ t₇R belowR t₆R t₅R below₁R t₄R t₃R p₂R nextR => ⟨rfl, fun h hr pos one => ?_⟩
      have nextEq : eval w next = eval w ((ids.map Val.ofWord)[h - 1]!) := by rw [nextR h hr, ite_eq_left pos]
      refine ⟨by rw [← nextEq, ← t₇R]; simpa using check₁.2 one, eval w t₃, eval w inv, ?_⟩
      have t₅Eq : eval w t₅ = if h < height.high then eOfNat (2 ^ (h - 1)) else 0 := by
        rw [t₅R h hr]
        by_cases lt : h < height.high
        · rw [ite_eq_left (by simp [pos, lt]), ite_eq_left lt, eval_constant]
          rfl
        · rw [ite_eq_right (by simp [lt]), ite_eq_right lt, eval_constant]
      have key := check₂.2 one
      rw [t₈R, belowR, below₁R, t₄R, t₆R, t₅Eq, p₂R, nextEq] at key
      exact key
    · rename_i zeroAbove
      refine Checked.pure hs₁₆ ⟨listBound_grow bitsBound (by omega), by simp [len]⟩
        fun w _ => ⟨rfl, fun h _ _ one => absurd one ?_⟩
      rw [not_not.mp zeroAbove, eval_constant]
      exact zero_ne_one
  subst outEq
  have base : Base w := ⟨base'.zero, base'.one⟩
  obtain ⟨ids', same, ok'⟩ := boolsR
  obtain rfl : ids = ids' := List.map_injective_iff.mpr ofWord_injective same
  have hH := hr.high
  have bitAt (k : Nat) (hk : k ≤ height.high) : eval w ((ids.map Val.ofWord)[k]!) = bitE (wordBit w ids k) := by
    rw [getElem!_pos _ k (by simp; omega), List.getElem_map, wordBit_eval base ok' (by omega)]
  have maskEq := maskR h hr
  have maskLen : mask.length = height.high := by simpa using congrArg List.length maskEq
  have zero (k : Nat) (hk : h < k) (hkH : k ≤ height.high) : wordBit w ids k = false := by
    have j : k - 1 < (((ids.map Val.ofWord).drop 1).zip mask).length := by simp [len, maskLen]; omega
    have e := loopR _ (List.getElem_mem j)
    simp only [List.getElem_zip, List.getElem_drop, List.getElem_map] at e
    rw [wordBit_eval base ok' (by omega), show 1 + (k - 1) = k by omega] at e
    refine bitE_eq_zero.mp (e ?_)
    have m := List.getElem_of_eq maskEq (i := k - 1) (by simp; omega)
    simp only [List.getElem_map, List.getElem_range] at m
    rw [m, ite_eq_right (by omega)]
  have topEq : eval w top = bitE (wordBit w ids h) := (topR h hr).trans (bitAt h hH)
  have lowXEq : eval w lowX = if h < height.high then eOfNat (2 ^ h) else 0 := by
    rw [lowXR h hr]
    by_cases lt : h < height.high
    · rw [ite_eq_left (decide_eq_true lt), ite_eq_left lt, eval_constant]
      rfl
    · rw [ite_eq_right (by simpa using lt), ite_eq_right lt, eval_constant]
  have lowEq : eval w low = eOfNat (rowPrefix w ids h) := by
    rw [lowR, prod₁R, topEq, lowXEq, packedR, packedLimbs_rowPrefix, rowCountU_low base ok' len fits hH zero]
  have upper : eval w count = eOfNat (rowPrefix w ids h) + bitE (wordBit w ids h) * eOfNat (2 ^ h) := by
    rw [assert₁R, totalR, prod₂R, lowEq, topEq, xhR h hr, eval_constant]
    rfl
  have empty : bitE (wordBit w ids h) * eOfNat (rowPrefix w ids h) = 0 := by
    rw [← topEq, ← lowEq, ← prod₃R, assert₂R, eval_constant]
  refine rowCount_final base ok' len fits hH (le_trans admitted hr.1) zero upper empty fun pos => ?_
  have one : eval w above = 1 := by rw [aboveR h hr, eval_constant, ite_eq_left pos]
  obtain ⟨sum, c, inv, check⟩ := lower h hr pos one
  rw [topEq, bitAt (h - 1) (by omega)] at sum check
  rw [packedLimbs_rowPrefix] at check
  exact ⟨sum, lower_value base ok' len fits hH (by omega) zero sum check⟩

end VerifierCircuit.Proof
