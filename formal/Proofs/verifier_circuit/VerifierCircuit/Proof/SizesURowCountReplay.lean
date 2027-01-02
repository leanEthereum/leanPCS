module

public import VerifierCircuit.Proof.SizesURowCount
public import VerifierCircuit.Proof.SizesURowCountRuns
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas

/-! # The honest run of the row count at a height that is data

From an honest builder, with a count that reads `eOfNat n` and a one-hot that reads the stock height
`h = max (log2Ceil n) floor`, the run of `Universal.rowCount` exists, ends honest and its bits read the bits of `n`
(`rowCountU_replay`). The guards of `assertEqIf` hold because each difference has cells or is zero. A selection of the
bits gives the selected value or new cells (`selectHeights_newCells`).
-/

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

/-- From an honest start where each agreeing assignment satisfies `pre`, the run of `f` exists, ends honest and bounds
its result by `B`. Each assignment that agrees with the end state reads `P`. -/
private def Lifts {α : Type} (s : Builder) (f : Build α) (B : α → Builder → Prop)
    (P : (Word → UInt64) → α → Prop) (pre : (Word → UInt64) → Prop) : Prop :=
  Honest s → (∀ w, Agrees w s → pre w) → HonestBuild s f fun a t => B a t ∧ ∀ w, Agrees w t → P w a

private theorem Lifts.pure {α : Type} {s : Builder} (hs : Allocated s) {a : α} {B : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} {pre : (Word → UInt64) → Prop} (hb : B a s)
    (hp : ∀ w, pre w → P w a) : Lifts s (Pure.pure a) B P pre := fun h hpre =>
  HonestBuild.pure hs h ⟨hb, fun w hw => hp w (hpre w hw)⟩

private theorem Lifts.seq {α β : Type} {s : Builder} {f : Build α} {g : α → Build β} {B : α → Builder → Prop}
    {C : β → Builder → Prop} {P : (Word → UInt64) → α → Prop} {R : (Word → UInt64) → β → Prop}
    {pre : (Word → UInt64) → Prop} (hf : Lifts s f B P pre)
    (hg : ∀ a t, Allocated t → s.values.size ≤ t.values.size → B a t →
      Lifts t (g a) C R (fun w => P w a ∧ pre w)) : Lifts s (f >>= g) C R pre := fun h hpre =>
  (hf h hpre).bind fun a t ht wt st ag ⟨hb, hp⟩ => hg a t ht st hb wt fun w hw => ⟨hp w hw, hpre w (ag w hw)⟩

private theorem Lifts.weaken {α : Type} {s : Builder} {f : Build α} {B : α → Builder → Prop}
    {P P' : (Word → UInt64) → α → Prop} {pre pre' : (Word → UInt64) → Prop} (h : Lifts s f B P pre)
    (hpre : ∀ w, pre' w → pre w) (hp : ∀ w a, pre' w → P w a → P' w a) : Lifts s f B P' pre' := fun honest h' => by
  obtain ⟨a, t, r, ht, wt, st, ag, hb, hP⟩ := h honest fun w hw => hpre w (h' w hw)
  exact ⟨a, t, r, ht, wt, st, ag, hb, fun w hw => hp w a (h' w (ag w hw)) (hP w hw)⟩

private theorem Lifts.ofReplay {α : Type} {s : Builder} {f : Build α} {B C : α → Builder → Prop}
    {P : (Word → UInt64) → α → Prop} {pre : (Word → UInt64) → Prop} (hc : Checked s f C P) (hr : Replay s f B) :
    Lifts s f B P pre := fun h _ => (HonestBuild.ofReplay h hr).reads hc

private theorem value_lifts {s : Builder} (hs : Allocated s) {v : Val} (hv : ValBound v s)
    {pre : (Word → UInt64) → Prop} :
    Lifts s v.value (fun x _ => ∀ w, Agrees w s → eval w v = x) (fun w x => eval w v = x) pre := fun h _ => by
  rw [← bind_pure v.value]
  exact HonestBuild.value (HonestBuild.pure hs h ⟨fun w hw => eval_agrees hv hw, fun w hw => eval_agrees hv hw⟩)

private theorem free_lifts {s : Builder} (hs : Allocated s) (v : E) {pre : (Word → UInt64) → Prop} :
    Lifts s (Val.free v) (fun x t => ValBound x t ∧ ∃ d, x = .fromLimbs d ∧ s.values.size ≤ d[0])
      (fun w x => eval w x = v) pre := fun h _ => by
  obtain ⟨x, t, run, ht, e, hx, named⟩ := val_free_replay hs v
  exact HonestBuild.ofReplay h ⟨x, t, run, ht, e, ⟨hx, free_new run⟩, named⟩

private theorem add_lifts {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    {pre : (Word → UInt64) → Prop} :
    Lifts s (a.add b) ValBound (fun w v => eval w v = eval w a + eval w b) pre :=
  Lifts.ofReplay (add_checked hs ha hb) (add_replay hs a b ha hb)

private theorem mul_lifts {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    {pre : (Word → UInt64) → Prop} :
    Lifts s (a.mul b) ValBound (fun w v => eval w v = eval w a * eval w b) pre :=
  Lifts.ofReplay (mul_checked hs ha hb) (mul_replay hs a b ha hb)

private theorem pack_lifts {s : Builder} (hs : Allocated s) (vs : List Val) (fits : vs.length ≤ 64)
    (hb : ∀ a ∈ vs, ValBound a s) {pre : (Word → UInt64) → Prop} :
    Lifts s (pack vs 0) ValBound (fun w v => eval w v = ofK (packedLimbs w vs 0)) pre :=
  Lifts.ofReplay (pack_checked hs vs 0 (by omega) hb) (pack_replay hs vs 0 (by omega) hb)

private theorem selectHeights_lifts {s : Builder} (hs : Allocated s) {height : OneHot} (hh : OneHotBound height s)
    (nonempty : 0 < height.entries.length) {f : Nat → Val} (hf : ∀ k ≤ height.high, ValBound (f k) s)
    {pre : (Word → UInt64) → Prop} :
    Lifts s (height.select ((List.range' height.low (height.high + 1 - height.low)).map f)) ValBound
      (fun w x => ∀ h, OneHotReads w height h → eval w x = eval w (f h)) pre :=
  Lifts.ofReplay (selectHeights_checked hs hh hf) (selectHeights_replay hs hh nonempty hf)

private theorem Lifts.assertEq {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s) (hb : ValBound b s)
    {pre : (Word → UInt64) → Prop} (eq : ∀ w, pre w → eval w a = eval w b) :
    Lifts s (a.assertEq b) (fun _ _ => True) (fun _ _ => True) pre := fun h hpre =>
  (HonestBuild.assertEq hs h ha hb fun w hw => eq w (hpre w hw)).imp fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩

/-- The guard of `assertEqIf` holds where the difference has cells or is zero. -/
private theorem Lifts.assertEqIf {s : Builder} (hs : Allocated s) {sel a b : Val} (hsel : ValBound sel s)
    (ha : ValBound a s) (hb : ValBound b s) {pre : (Word → UInt64) → Prop}
    (eq : ∀ w, pre w → eval w sel * (eval w a + eval w b) = 0)
    (cells : ∀ d t, (a.add b).run s = some (d, t) → d.cells.isSome ∨ d = .constant 0) :
    Lifts s (assertEqIf sel a b) (fun _ _ => True) (fun _ _ => True) pre := by
  unfold Spec.VerifierCircuit.assertEqIf
  split
  · rename_i one
    subst one
    exact Lifts.assertEq hs ha hb fun w p => CharTwo.add_eq_zero.mp (by simpa using eq w p)
  split
  · exact Lifts.pure hs trivial fun _ _ => trivial
  obtain ⟨d, t, run, ht, st, hd⟩ := add_replay hs a b ha hb
  refine Lifts.seq (B := fun d t => ValBound d t ∧ (d.cells.isSome ∨ d = .constant 0))
    (Lifts.ofReplay (add_checked hs ha hb) ⟨d, t, run, ht, st, hd, cells d t run⟩) fun d t ht st ⟨hd, hc⟩ => ?_
  split
  · rename_i nonzero
    have rest : Lifts t (sel.mul d >>= fun m => m.assertEq (.constant 0)) (fun _ _ => True) (fun _ _ => True)
        (fun w => eval w d = eval w a + eval w b ∧ pre w) :=
      Lifts.seq (mul_lifts ht (valBound_grow hsel st) hd) fun m u hu su hm =>
        Lifts.assertEq hu hm (constant_bound 0 u) fun w ⟨em, ed, p⟩ => by
          rw [em, ed, eval_constant]
          exact eq w p
    intro honest hpre
    refine HonestBuild.value (HonestBuild.guard ?_ (rest honest hpre))
    rcases hc with c | c
    · intro e
      rw [e] at c
      contradiction
    · exact absurd c nonzero
  · exact Lifts.pure ht trivial fun _ _ => trivial

private theorem Lifts.loop {α : Type} (xs : List α) (body : α → PUnit → Build (ForInStep PUnit))
    {pre : (Word → UInt64) → Prop} {s : Builder}
    (step : ∀ x ∈ xs, ∀ q, Allocated q → s.values.size ≤ q.values.size →
      Lifts q (body x PUnit.unit) (fun r _ => r = .yield PUnit.unit) (fun _ _ => True) pre)
    (hs : Allocated s) : Lifts s (forIn xs PUnit.unit body) (fun _ _ => True) (fun _ _ => True) pre := fun h hpre =>
  (HonestBuild.loop (B := fun _ u => ∀ w, Agrees w u → pre w) xs PUnit.unit body hs h hpre
    fun x hx _ t ht wt st hb => by
      obtain ⟨r, u, run, hu, wu, tu, ag, hr, -⟩ := step x hx t ht st wt hb
      exact ⟨r, u, run, hu, wu, tu, ag, PUnit.unit, hr, fun w hw => hb w (ag w hw)⟩).imp
    fun _ _ _ => ⟨trivial, fun _ _ => trivial⟩

private theorem isBit_of_words {w : Word → UInt64} {ids : List Word} {bs : List Bool}
    (word : ids.map w = bs.map bitWord) : ∀ i ∈ ids, IsBit ⟨w i⟩ := by
  intro i hi
  obtain ⟨b, -, e⟩ := List.mem_map.mp (word ▸ List.mem_map_of_mem (f := w) hi)
  rw [← e]
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem booleans_lifts {s : Builder} (hs : Allocated s) (bs : List Bool) :
    ∃ ids : List Word, ids.length = bs.length ∧ ids.Nodup ∧ ∀ pre : (Word → UInt64) → Prop,
      Lifts s (booleans bs) (fun l t => l = ids.map Val.ofWord ∧ ∀ i ∈ ids, i < t.values.size)
        (fun w _ => ids.map w = bs.map bitWord) pre := by
  obtain ⟨ids, t, run, names, checks⟩ := booleans_spec hs bs
  have word (w : Word → UInt64) (hw : Agrees w t) : ids.map w = bs.map bitWord := by
    clear run checks
    induction names with
    | nil => rfl
    | cons head _ ih => simp only [List.map_cons, ih, head.2 w hw, bitWord]
  refine ⟨ids, names.length_eq.symm, booleans_nodup run, fun pre honest _ =>
    ⟨_, t, run, checks.allocated, fun w hw => ?_,
    checks.size, fun w hw => checks.agrees hw, ⟨rfl, fun i hi => ?_⟩, word⟩⟩
  · have h := honest w (checks.agrees hw)
    have raw := checks.forward w hw h.1
    exact ⟨raw, (checks.copies w (base_reads checks.allocated hw) raw).mpr ⟨h.2, isBit_of_words (word w hw)⟩⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    exact (names.get (names.length_eq ▸ hk) hk).1

/-- The words `ids` hold the bits of `n` up to the largest height `H`. -/
private structure HonestBits (w : Word → UInt64) (ids : List Word) (n H : Nat) : Prop where
  base : Base w
  ok : ∀ i ∈ ids, IsBit ⟨w i⟩
  len : ids.length = H + 1
  bit : ∀ k ≤ H, wordBit w ids k = n.testBit k
  rows : ∀ m ≤ H + 1, m ≤ 64 → rowPrefix w ids m = n % 2 ^ m

private theorem HonestBits.of {w : Word → UInt64} {ids : List Word} {n H : Nat} (base : Base w)
    (len : ids.length = H + 1) (word : ids.map w = ((List.range (H + 1)).map n.testBit).map bitWord) :
    HonestBits w ids n H := by
  have flags : ids.map (w · == 1) = (List.range (H + 1)).map n.testBit := by
    rw [show ids.map (w · == 1) = (ids.map w).map (· == 1) by rw [List.map_map]; rfl, word, List.map_map,
      List.map_map]
    exact List.map_congr_left fun k _ => by simp only [Function.comp]; cases n.testBit k <;> rfl
  have bit (k : Nat) (hk : k ≤ H) : wordBit w ids k = n.testBit k := by
    simp [wordBit, flags, List.getD_eq_getElem?_getD, show k < H + 1 by omega]
  refine ⟨base, isBit_of_words word, len, bit, fun m hm fits => rowPrefix_value base (isBit_of_words word) n
    (fun j hj => ?_) m (by omega) fits⟩
  rw [← bit j (by omega)]
  simp [wordBit, List.getD_eq_getElem?_getD, hj]

private theorem HonestBits.bitValue {w : Word → UInt64} {ids : List Word} {n H : Nat} (hb : HonestBits w ids n H)
    {k : Nat} (hk : k ≤ H) : eval w ((ids.map Val.ofWord)[k]!) = bitE (n.testBit k) := by
  rw [getElem!_pos _ k (by simp [hb.len]; omega), List.getElem_map,
    wordBit_eval hb.base hb.ok (by rw [hb.len]; omega), hb.bit k hk]

private theorem HonestBits.readsBits {w : Word → UInt64} {ids : List Word} {n H : Nat} (hb : HonestBits w ids n H) :
    (ids.map Val.ofWord).map (eval w) = padBits n H := by
  apply List.ext_getElem (by simp [padBits, hb.len])
  intro j hj _
  simp only [List.length_map] at hj
  simp only [List.getElem_map, padBits, List.getElem_range]
  rw [wordBit_eval hb.base hb.ok hj, hb.bit j (by rw [hb.len] at hj; omega)]
  rfl

private theorem HonestBits.zero {w : Word → UInt64} {ids : List Word} {n H h : Nat} (hb : HonestBits w ids n H)
    (limit : n ≤ 2 ^ h) {k : Nat} (hk : h < k) (hkH : k ≤ H) : wordBit w ids k = false := by
  rw [hb.bit k hkH]
  exact Nat.testBit_lt_two_pow (lt_of_le_of_lt limit (Nat.pow_lt_pow_right (by decide) hk))

private theorem ofBits_eOfNat (k : Nat) : ofK (K.ofBits k) = eOfNat k := rfl

private theorem eval_ite (w : Word → UInt64) (c : Prop) [Decidable c] (x : E) :
    eval w (if c then Val.constant x else Val.constant 0) = if c then x else 0 := by
  split <;> simp

/-- The honest low part reads as the bits of `n` below `h`. -/
private theorem honest_low {w : Word → UInt64} {ids : List Word} {n H h : Nat} (hb : HonestBits w ids n H)
    (fits : H < 64) (hH : h ≤ H) (limit : n ≤ 2 ^ h) :
    eOfNat (n % 2 ^ H) + bitE (n.testBit h) * (if h < H then eOfNat (2 ^ h) else 0) = eOfNat (n % 2 ^ h) := by
  have low := rowCountU_low hb.base hb.ok hb.len fits hH fun k hk hkH => hb.zero limit hk hkH
  rwa [hb.rows H (by omega) (by omega), hb.rows h (by omega) (by omega), hb.bit h hH] at low

/-- The honest equations of the row count at the height `h`, with the inverse of the hint. -/
private theorem honest_rows {w : Word → UInt64} {ids : List Word} {n H h floor : Nat} (hb : HonestBits w ids n H)
    (fits : H < 64) (hH : h ≤ H) (classEq : max (log2Ceil n) floor = h) :
    eOfNat n = eOfNat (n % 2 ^ h) + bitE (n.testBit h) * eOfNat (2 ^ h) ∧
      bitE (n.testBit h) * eOfNat (n % 2 ^ h) = 0 ∧
      (floor < h → bitE (n.testBit h) + bitE (n.testBit (h - 1)) = 1 ∧
        eOfNat (n % 2 ^ (h - 1)) * (eOfNat (n % 2 ^ (h - 1)))⁻¹ = bitE (n.testBit (h - 1))) := by
  obtain ⟨admitted, limit, _⟩ := (height_class_iff n h floor).mp classEq
  have decomp : (if n.testBit h then 2 ^ h else 0) + n % 2 ^ h = n := by
    have step := rowPrefix_wordBit hb.base hb.ok (k := h) (by rw [hb.len]; omega) (by omega)
    rw [hb.rows (h + 1) (by omega) (by omega), hb.rows h (by omega) (by omega), hb.bit h hH,
      Nat.mod_eq_of_lt (lt_of_le_of_lt limit (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self h)))] at step
    exact step.symm
  have split (pos : floor < h) :
      n % 2 ^ h = (if n.testBit (h - 1) then 2 ^ (h - 1) else 0) + n % 2 ^ (h - 1) := by
    have step := rowPrefix_wordBit hb.base hb.ok (k := h - 1) (by rw [hb.len]; omega) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ h), hb.rows h (by omega) (by omega),
      hb.rows (h - 1) (by omega) (by omega), hb.bit (h - 1) (by omega)] at step
  have small : n % 2 ^ h < 2 ^ h := Nat.mod_lt _ (Nat.two_pow_pos _)
  have smallBelow (_ : floor < h) : n % 2 ^ (h - 1) < 2 ^ (h - 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have valid : max (log2Ceil ((if n.testBit h then 2 ^ h else 0) + n % 2 ^ h)) floor = h := by
    rw [decomp]
    exact classEq
  obtain ⟨upper, empty, lower⟩ := (rowCount_equations (eOfNat n) h floor _ _ (n.testBit h) (n.testBit (h - 1))
    admitted (by omega) small split smallBelow).mpr ⟨by rw [decomp]; rfl, valid⟩
  exact ⟨upper, empty, fun pos => ⟨(lower pos).1,
    rowCount_honest h floor _ _ _ _ admitted (by omega) small split smallBelow valid pos⟩⟩

/-- Where the top bit is set, the count is `2^h`, and the term `x^h` removes it from the prefix of `below`. -/
private theorem honest_belowTop {n H h : Nat} (limit : n ≤ 2 ^ h) (pos : 0 < h) (top : n.testBit h = true) (c : E) :
    eOfNat (n % 2 ^ (H - 1)) + bitE true * (if h + 2 ≤ H then eOfNat (2 ^ h) else 0) +
      bitE (n.testBit (h - 1)) * c = eOfNat (n % 2 ^ (h - 1)) := by
  obtain rfl : n = 2 ^ h := by
    by_contra ne
    rw [Nat.testBit_lt_two_pow (by omega)] at top
    contradiction
  have next : (2 ^ h).testBit (h - 1) = false := by
    simp only [Nat.testBit_two_pow, decide_eq_false_iff_not]
    omega
  rw [next, show bitE false = 0 from rfl, zero_mul, add_zero, show bitE true = 1 from rfl, one_mul,
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (Nat.sub_le h 1))]
  by_cases big : h + 2 ≤ H
  · rw [ite_eq_left big, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)), CharTwo.add_self_eq_zero]
    rfl
  · rw [ite_eq_right big, add_zero, Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 (by omega))]

/-- Where the top bit is zero, `below` reads as the bits of `n` below `h - 1`. -/
private theorem honest_belowNoTop {w : Word → UInt64} {ids : List Word} {n H h : Nat} (hb : HonestBits w ids n H)
    (fits : H < 64) (hH : h ≤ H) (pos : 0 < h) (limit : n ≤ 2 ^ h) (top : n.testBit h = false) (c : E) :
    eOfNat (n % 2 ^ (H - 1)) + bitE false * c + bitE (n.testBit (h - 1)) * (if h < H then eOfNat (2 ^ (h - 1)) else 0) =
      eOfNat (n % 2 ^ (h - 1)) := by
  have below := rowCountU_below hb.base hb.ok hb.len fits hH pos (fun k hk hkH => hb.zero limit hk hkH)
    (by rw [hb.bit h hH, top])
  rw [hb.rows (H - 1) (by omega) (by omega), hb.rows (h - 1) (by omega) (by omega),
    hb.bit (h - 1) (by omega)] at below
  rw [show bitE false = 0 from rfl, zero_mul, add_zero, below]

/-- From an honest builder, with a count that reads `eOfNat n` and a one-hot that reads the stock height of `n`, the run
of the row count exists and ends honest, and its bits read the bits of `n` up to the largest height. -/
theorem rowCountU_replay {s : Builder} (hs : Allocated s) (honest : Honest s) {count : Val} (hc : ValBound count s)
    {height : OneHot} (hh : OneHotBound height s) (floor : Nat) {n h : Nat}
    (value : ∀ w, Agrees w s → eval w count = eOfNat n) (reads : ∀ w, Agrees w s → OneHotReads w height h)
    (classEq : max (log2Ceil n) floor = h) (fits : height.high < 64) :
    HonestBuild s (Universal.rowCount count height floor)
      (fun out t => ListBound out t ∧ out.length = height.high + 1 ∧
        ∀ w, Agrees w t → out.map (eval w) = padBits n height.high) := by
  obtain ⟨_, limit, _⟩ := (height_class_iff n h floor).mp classEq
  have hr₀ := reads (hints s) fun _ _ => rfl
  have hH : h ≤ height.high := hr₀.high
  have nonempty : 0 < height.entries.length := by
    have : height.low ≤ h ∧ h < height.low + height.entries.length := ⟨hr₀.1, hr₀.2.1⟩
    omega
  suffices main : Lifts s (Universal.rowCount count height floor)
      (fun out t => ListBound out t ∧ out.length = height.high + 1)
      (fun w out => out.map (eval w) = padBits n height.high) (fun w => Agrees w s) from
    (main honest fun _ hw => hw).imp fun _ _ ⟨⟨bound, len⟩, read⟩ => ⟨bound, len, read⟩
  unfold Universal.rowCount
  dsimp only
  refine Lifts.seq (value_lifts hs hc) fun v s₁ hs₁ ss₁ hv => ?_
  have eqn : v.c0.lane.toNat = n := by
    rw [← hv _ fun _ _ => rfl, value _ fun _ _ => rfl]
    exact UInt64.toNat_ofNat_of_lt' (lt_of_le_of_lt limit
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : h < 64)))
  obtain ⟨ids, len, nodup, hbools⟩ := booleans_lifts hs₁ ((List.range (height.high + 1)).map v.c0.lane.toNat.testBit)
  simp only [List.length_map, List.length_range] at len
  refine Lifts.seq (hbools _) fun bits s₂ hs₂ ss₂ hbits => ?_
  obtain ⟨rfl, idsBound⟩ := hbits
  refine Lifts.weaken (pre := fun w => Agrees w s ∧ HonestBits w ids n height.high) ?_
    (fun w ⟨word, _, hw⟩ => ⟨hw, HonestBits.of (base_reads hs hw) len (by simpa only [eqn] using word)⟩)
    fun _ _ _ q => q
  have bitsBound : ListBound (ids.map Val.ofWord) s₂ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact ofWord_bound hs₂ (idsBound i hi)
  have bitWord (k : Nat) (hk : k ≤ height.high) : (ids.map Val.ofWord)[k]! = .ofWord (ids[k]'(by omega)) := by
    rw [getElem!_pos _ k (by simp; omega), List.getElem_map]
  have bitBound (k : Nat) (hk : k ≤ height.high) : ValBound ((ids.map Val.ofWord)[k]!) s₂ :=
    bitsBound _ (by rw [getElem!_pos _ k (by simp; omega)]; exact List.getElem_mem _)
  have bitApart (a b : Nat) (ha : a ≤ height.high) (hb : b ≤ height.high)
      (e : (ids.map Val.ofWord)[a]! = (ids.map Val.ofWord)[b]!) : a = b := by
    rw [bitWord a ha, bitWord b hb] at e
    exact (List.Nodup.getElem_inj_iff nodup).mp (ofWord_inj e)
  refine Lifts.seq (Lifts.ofReplay (oneHot_mask_reads hs₂ (hh.grow (by omega))) (mask_gates hs₂ (hh.grow (by omega))))
    fun mask s₃ hs₃ ss₃ maskBound => ?_
  refine Lifts.seq (Lifts.loop _ _ (fun x hx q hq sq => ?_) hs₃) fun _ s₄ hs₄ ss₄ _ => ?_
  · obtain ⟨bit, below⟩ := x
    have bitB : ValBound bit q :=
      valBound_grow (bitsBound _ (List.mem_of_mem_drop (List.of_mem_zip hx).1)) (by omega)
    have belowB : ValBound below q := valBound_grow (maskBound _ (List.of_mem_zip hx).2) sq
    obtain ⟨j, hj, e⟩ := List.mem_iff_getElem.mp hx
    rw [List.getElem_zip] at e
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    dsimp only
    refine Lifts.seq (add_lifts hq (constant_bound 1 q) belowB) fun sel q₁ hq₁ sq₁ selB => ?_
    refine Lifts.seq (Lifts.assertEqIf hq₁ selB (valBound_grow bitB sq₁) (constant_bound 0 q₁) (fun w p => ?_)
      fun _ _ run => .inl (add_isSome (.inl (by simp [Val.ofWord, Val.fromLimbs])) (fun _ _ e => by cases e) run))
      fun _ q₂ hq₂ _ _ => Lifts.pure hq₂ rfl fun _ _ => trivial
    obtain ⟨selEq, maskR, hw, hb⟩ := p
    have maskEq := maskR h (reads w hw)
    have maskLen : mask.length = height.high := by simpa using congrArg List.length maskEq
    have m := List.getElem_of_eq maskEq (i := j) (by simp at hj ⊢; omega)
    simp only [List.getElem_map, List.getElem_range] at m
    simp only [List.length_zip, List.length_drop, List.length_map] at hj
    rw [selEq, eval_constant, eval_constant, add_zero, m, List.getElem_drop, List.getElem_map,
      wordBit_eval hb.base hb.ok (by omega)]
    by_cases lt : j < h
    · rw [ite_eq_left lt, CharTwo.add_self_eq_zero, zero_mul]
    · rw [hb.zero limit (by omega) (by omega)]
      exact mul_zero _
  refine Lifts.seq (Lifts.ofReplay (selectHeights_checked hs₄ (hh.grow (by omega)) fun k hk =>
      valBound_grow (bitBound k hk) (by omega))
    (selectHeights_newCells hs₄ (hh.grow (by omega)) (fun k hk => valBound_grow (bitBound k hk) (by omega)) hr₀
      (fun k hk => .inr ⟨_, bitWord k hk⟩) fun a ha b hb _ _ e _ => bitApart a b ha hb e))
    fun top s₅ hs₅ ss₅ ⟨topB, topForm⟩ => ?_
  refine Lifts.seq (pack_lifts hs₅ ((ids.map Val.ofWord).take height.high) (by simp; omega)
    fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)) fun packed s₆ hs₆ ss₆ packedB => ?_
  refine Lifts.seq (selectHeights_lifts hs₆ (hh.grow (by omega)) nonempty fun k _ => ?_)
    fun lowX s₇ hs₇ ss₇ lowXB => ?_
  · split <;> exact constant_bound _ _
  refine Lifts.seq (mul_lifts hs₇ (valBound_grow topB (by omega)) lowXB) fun prod₁ s₈ hs₈ ss₈ prod₁B => ?_
  refine Lifts.seq (add_lifts hs₈ (valBound_grow packedB (by omega)) prod₁B) fun low s₉ hs₉ ss₉ lowB => ?_
  refine Lifts.weaken (pre := fun w => eval w top = bitE (n.testBit h) ∧ eval w low = eOfNat (n % 2 ^ h) ∧
    Agrees w s ∧ HonestBits w ids n height.high) ?_
    (fun w ⟨lowR, prod₁R, lowXR, packedR, topR, _, _, hw, hb⟩ => ?_) fun _ _ _ q => q
  rotate_left
  · have hr := reads w hw
    have topV : eval w top = bitE (n.testBit h) := (topR h hr).trans (hb.bitValue hH)
    refine ⟨topV, ?_, hw, hb⟩
    rw [lowR, prod₁R, topV, lowXR h hr, packedR, eval_ite, packedLimbs_rowPrefix, hb.rows _ (by omega) (by omega),
      ofBits_eOfNat]
    simpa only [decide_eq_true_eq] using honest_low hb fits hH limit
  refine Lifts.seq (selectHeights_lifts hs₉ (hh.grow (by omega)) nonempty fun k _ => constant_bound _ _)
    fun xh s₁₀ hs₁₀ ss₁₀ xhB => ?_
  refine Lifts.seq (mul_lifts hs₁₀ (valBound_grow topB (by omega)) xhB) fun prod₂ s₁₁ hs₁₁ ss₁₁ prod₂B => ?_
  refine Lifts.seq (add_lifts hs₁₁ (valBound_grow lowB (by omega)) prod₂B) fun total s₁₂ hs₁₂ ss₁₂ totalB => ?_
  refine Lifts.seq (Lifts.assertEq hs₁₂ (valBound_grow hc (by omega)) totalB
    fun w ⟨totalR, prod₂R, xhR, topV, lowV, hw, hb⟩ => ?_) fun _ s₁₃ hs₁₃ ss₁₃ _ => ?_
  · rw [value w hw, totalR, prod₂R, lowV, topV, xhR h (reads w hw), eval_constant, ofBits_eOfNat]
    exact (honest_rows hb fits hH classEq).1
  refine Lifts.seq (mul_lifts hs₁₃ (valBound_grow topB (by omega)) (valBound_grow lowB (by omega)))
    fun prod₃ s₁₄ hs₁₄ ss₁₄ prod₃B => ?_
  refine Lifts.seq (Lifts.assertEq hs₁₄ prod₃B (constant_bound 0 _)
    fun w ⟨prod₃R, _, _, _, _, topV, lowV, _, hb⟩ => ?_) fun _ s₁₅ hs₁₅ ss₁₅ _ => ?_
  · rw [prod₃R, topV, lowV, eval_constant]
    exact (honest_rows hb fits hH classEq).2.1
  refine Lifts.seq (selectHeights_lifts hs₁₅ (hh.grow (by omega)) nonempty fun k _ => constant_bound _ _)
    fun above s₁₆ hs₁₆ ss₁₆ aboveB => ?_
  refine Lifts.weaken (pre := fun w => eval w above = (if floor < h then 1 else 0) ∧ eval w top = bitE (n.testBit h) ∧
    Agrees w s ∧ HonestBits w ids n height.high) ?_
    (fun w ⟨aboveR, _, _, _, _, _, _, topV, _, hw, hb⟩ => ⟨by rw [aboveR h (reads w hw), eval_constant],
      topV, hw, hb⟩) fun _ _ _ q => q
  refine Lifts.weaken (P := fun _ out => out = ids.map Val.ofWord) ?_ (fun _ p => p)
    fun w out ⟨_, _, _, hb⟩ e => by rw [e]; exact hb.readsBits
  have ending (t : Builder) (ht : Allocated t) (st : s₂.values.size ≤ t.values.size) {pre : (Word → UInt64) → Prop} :
      Lifts t (Pure.pure (ids.map Val.ofWord)) (fun out t => ListBound out t ∧ out.length = height.high + 1)
        (fun _ out => out = ids.map Val.ofWord) pre :=
    Lifts.pure ht ⟨fun x hx => valBound_grow (bitsBound x hx) st, by simp [len]⟩ fun _ _ => rfl
  split
  · refine Lifts.seq (Lifts.ofReplay (selectHeights_checked hs₁₆ (hh.grow (by omega)) fun k hk => ?_)
      (selectHeights_newCells hs₁₆ (hh.grow (by omega)) (fun k hk => ?_) hr₀ (fun k hk => ?_)
        fun a ha b hb _ _ e nz => ?_)) fun next s₁₇ hs₁₇ ss₁₇ ⟨nextB, nextForm⟩ => ?_
    · split
      · exact valBound_grow (bitBound (k - 1) (by omega)) (by omega)
      · exact constant_bound _ _
    · split
      · exact valBound_grow (bitBound (k - 1) (by omega)) (by omega)
      · exact constant_bound _ _
    · split
      · exact .inr ⟨_, bitWord (k - 1) (by omega)⟩
      · exact .inl rfl
    · by_cases pa : a > floor
      · by_cases pb : b > floor
        · rw [ite_eq_left pa, ite_eq_left pb] at e
          have := bitApart (a - 1) (b - 1) (by omega) (by omega) e
          omega
        · rw [ite_eq_left pa, ite_eq_right pb, bitWord _ (by omega)] at e
          simp [Val.ofWord, Val.fromLimbs, Val.constant] at e
      · exact absurd (ite_eq_right pa) nz
    refine Lifts.seq (pack_lifts hs₁₇ ((ids.map Val.ofWord).take (height.high - 1)) (by simp; omega)
      fun a ha => valBound_grow (bitsBound a (List.mem_of_mem_take ha)) (by omega)) fun p₂ s₁₈ hs₁₈ ss₁₈ p₂B => ?_
    refine Lifts.seq (selectHeights_lifts hs₁₈ (hh.grow (by omega)) nonempty fun k _ => ?_)
      fun t₃ s₁₉ hs₁₉ ss₁₉ t₃B => ?_
    · split <;> exact constant_bound _ _
    refine Lifts.seq (mul_lifts hs₁₉ (valBound_grow topB (by omega)) t₃B) fun t₄ s₂₀ hs₂₀ ss₂₀ t₄B => ?_
    refine Lifts.seq (add_lifts hs₂₀ (valBound_grow p₂B (by omega)) t₄B) fun below₁ s₂₁ hs₂₁ ss₂₁ below₁B => ?_
    refine Lifts.seq (selectHeights_lifts hs₂₁ (hh.grow (by omega)) nonempty fun k _ => ?_)
      fun t₅ s₂₂ hs₂₂ ss₂₂ t₅B => ?_
    · split <;> exact constant_bound _ _
    refine Lifts.seq (mul_lifts hs₂₂ (valBound_grow nextB (by omega)) t₅B) fun t₆ s₂₃ hs₂₃ ss₂₃ t₆B => ?_
    refine Lifts.seq (add_lifts hs₂₃ (valBound_grow below₁B (by omega)) t₆B) fun below s₂₄ hs₂₄ ss₂₄ belowB => ?_
    have topSome : top.cells.isSome := by
      rcases topForm with e | ⟨X, hX, -⟩
      · rw [e, bitWord h hH]
        rfl
      · simp [hX]
    have apart := rowCount_top_next_apart nodup (by omega) idsBound (by omega : s₂.values.size ≤ s₄.values.size)
      (by omega : s₅.values.size ≤ s₁₆.values.size) topForm (fun _ => topB.first) nextForm
    refine Lifts.seq (Lifts.ofReplay (add_checked hs₂₄ (valBound_grow topB (by omega)) (valBound_grow nextB (by omega)))
      (add_isSome_replay hs₂₄ (valBound_grow topB (by omega)) (valBound_grow nextB (by omega)) (.inl topSome) apart))
      fun t₇ s₂₅ hs₂₅ ss₂₅ ⟨t₇B, t₇Some⟩ => ?_
    refine Lifts.seq (Lifts.assertEqIf hs₂₅ (valBound_grow aboveB (by omega)) t₇B (constant_bound 1 _)
      (fun w ⟨t₇R, _, _, _, _, _, _, _, nextR, aboveV, topV, hw, hb⟩ => ?_)
      fun _ _ run => .inl (add_isSome (.inl t₇Some) (fun _ _ e => by cases e) run)) fun _ s₂₆ hs₂₆ ss₂₆ _ => ?_
    · rw [aboveV, eval_constant]
      by_cases pos : floor < h
      · rw [ite_eq_left pos, one_mul, t₇R, topV, nextR h (reads w hw), ite_eq_left pos, hb.bitValue (by omega),
          ((honest_rows hb fits hH classEq).2.2 pos).1, CharTwo.add_self_eq_zero]
      · rw [ite_eq_right pos, zero_mul]
    refine Lifts.seq (value_lifts hs₂₆ (valBound_grow belowB (by omega))) fun x s₂₇ hs₂₇ ss₂₇ _ => ?_
    refine Lifts.seq (free_lifts hs₂₇ x⁻¹) fun inv s₂₈ hs₂₈ ss₂₈ invNew => ?_
    obtain ⟨invB, y, rfl, hy⟩ := invNew
    refine Lifts.seq (Lifts.ofReplay (mul_checked hs₂₈ (valBound_grow belowB (by omega)) invB)
      (mul_newCells hs₂₈ (valBound_grow belowB (by omega)) (invB y rfl))) fun t₈ s₂₉ hs₂₉ ss₂₉ ⟨t₈B, t₈Form⟩ => ?_
    refine Lifts.seq (Lifts.assertEqIf hs₂₉ (valBound_grow aboveB (by omega)) t₈B (valBound_grow nextB (by omega))
      (fun w ⟨t₈R, invR, xR, _, _, belowR, t₆R, t₅R, below₁R, t₄R, t₃R, p₂R, nextR, aboveV, topV, hw, hb⟩ => ?_)
      fun d _ run => ?_) fun _ s₃₀ hs₃₀ ss₃₀ _ => ending s₃₀ hs₃₀ (by omega)
    · rw [aboveV]
      by_cases pos : floor < h
      · have hr := reads w hw
        have nextV : eval w next = bitE (n.testBit (h - 1)) := by
          rw [nextR h hr, ite_eq_left pos, hb.bitValue (by omega)]
        have belowV : eval w below = eOfNat (n % 2 ^ (h - 1)) := by
          rw [belowR, below₁R, t₄R, t₆R, t₃R h hr, t₅R h hr, p₂R, topV, nextV, eval_ite, eval_ite,
            packedLimbs_rowPrefix, hb.rows _ (by omega) (by omega)]
          simp only [ofBits_eOfNat, Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, pos, true_and]
          cases top : n.testBit h
          · exact honest_belowNoTop hb fits hH (by omega) limit top _
          · exact honest_belowTop limit (by omega) top _
        rw [ite_eq_left pos, one_mul, t₈R, invR, ← xR, belowV, ((honest_rows hb fits hH classEq).2.2 pos).2, nextV,
          CharTwo.add_self_eq_zero]
      · rw [ite_eq_right pos, zero_mul]
    exact rowCount_inverse_cells t₈Form hy (by omega) ss₂₈ (fun _ => nextB.first)
      (zero_or_cells (by rw [bitWord _ (by omega)]; rfl) nextForm) run
  · exact ending s₁₆ hs₁₆ (by omega)

end VerifierCircuit.Proof
