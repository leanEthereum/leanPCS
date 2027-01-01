-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Konst
public import Mldsa.Exp.Reduce

/-!
# The exponent gadgets' specifications, from `Mldsa.Exp`

An exponent integer of the builder (`Spec.Mldsa.Circuit.ExpInt`: a source and static bounds) read under a valuation is
`Mldsa.Exp`'s (`Mldsa.Exp.ExpInt`: a cell value and the same bounds), `toE val i`. Each gadget's run gives, under every
valuation satisfying its final state, the `Mldsa.Exp` operation of its inputs' readings, so `Mldsa.Exp`'s `Holds.*`
lemmas apply; the Rust's value-free assertions (`check`'s `2^62` bounds, `scale`'s `a.lo ≥ 0`, lengths) are read from
`ok`:

- `spec_check`, `spec_intFromBits` (`Mldsa.Exp`'s `fromBits` exactly), `spec_bits` (`AllBits`: each value a bit, under
  the rows alone), `spec_intBits` (`Mldsa.Exp`'s `reduceT`), `spec_add`, `spec_addConst`, `spec_assertIntEq`;
- `spec_squares` (a chain of squares, `SqChain`, the cache sound), `spec_scale` (`Mldsa.Exp`'s `scale` by `Squares`);
- `spec_intWires` (binary factors), `spec_scaleReduce` (`t ≡ ζ·v`), `spec_subLazy` (`holds_subLazy`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit

/-- The builder's exponent integer read under `val`: `Mldsa.Exp`'s exponent integer. -/
def toE (val : Src → K) (i : ExpInt) : Mldsa.Exp.ExpInt := ⟨val i.cell, i.lo, i.hi⟩

/-- The Rust's `check` on the static bounds: `−2^62 < lo`, `hi < 2^62`. -/
def CheckedB (i : ExpInt) : Prop := -Mldsa.Exp.intBound < i.lo ∧ i.hi < Mldsa.Exp.intBound

/-- The builder's `intBound` is `Mldsa.Exp`'s. -/
theorem intBound_eq : Spec.Mldsa.Circuit.intBound = Mldsa.Exp.intBound := by
  rw [Spec.Mldsa.Circuit.intBound, Mldsa.Exp.intBound_eq]

/-- **`check`**: if the final state is `ok`, the bounds are within `±2^62`. -/
theorem spec_check (i : ExpInt) (g : Gb) :
    GSpecAt (Gb.check i) g fun _ g' => g'.ok = true → CheckedB i :=
  (spec_require _ g).mono fun _ _ _ _ h hok => by
    have := h hok
    simp only [Bool.and_eq_true, decide_eq_true_eq, intBound_eq] at this
    exact this

/-- A fold over `k + 1` elements is the fold over `k`, then element `k`. -/
theorem foldl_take_succ {α β : Type} (f : β → α → β) (x : β) (l : List α) {k : Nat} (hk : k < l.length) :
    (l.take (k + 1)).foldl f x = f ((l.take k).foldl f x) l[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

/-- The pairs (bit, weight) `int_from_bits` reads, under `val`. -/
def bitPairs (val : Src → K) (bits : Array Src) (weights : Array Int) : List (K × Int) :=
  (bits.toList.map val).zip weights.toList

/-- `int_from_bits` reads as many pairs as the shorter of its arrays. -/
theorem bitPairs_length (val : Src → K) (bits : Array Src) (weights : Array Int) :
    (bitPairs val bits weights).length = min bits.size weights.size := by
  simp [bitPairs]

/-- Pair `k` is bit `k`'s value and weight `k`. -/
theorem bitPairs_getElem (val : Src → K) (bits : Array Src) (weights : Array Int) {k : Nat}
    (hk : k < (bitPairs val bits weights).length) :
    (bitPairs val bits weights)[k] = (val (bits.getD k .zero), weights.getD k 0) := by
  rw [bitPairs_length] at hk
  simp [bitPairs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show k < bits.size by omega),
    Array.getElem?_eq_getElem (show k < weights.size by omega)]

/-- **`int_from_bits(bits, weights, offset)`** reads, under every satisfying valuation, `Mldsa.Exp`'s `fromBits` of the
bits' values and the weights (exactly: cell and bounds); if the state stays `ok`, the lengths agree and the bounds are
checked. `Mldsa.Exp`'s `holds_fromBits` then gives its integer when the bits are bits. -/
theorem spec_intFromBits (bits : Array Src) (weights : Array Int) (offset : Int) (g : Gb) :
    GSpecAt (Gb.intFromBits bits weights offset) g fun i g' =>
      Forced g' (fun val => toE val i = Mldsa.Exp.ExpInt.fromBits offset (bitPairs val bits weights)) ∧
      (g'.ok = true → bits.size = weights.size ∧ CheckedB i) := by
  unfold Gb.intFromBits
  dsimp only
  refine (spec_require _ g).bind fun _ g1 _ _ hreq => ?_
  let I : Nat → Src × Int × Int → Gb → Prop := fun k st g' =>
    Forced g' fun val => (⟨val st.1, st.2.1, st.2.2⟩ : Mldsa.Exp.ExpInt) =
      ((bitPairs val bits weights).take k).foldl Mldsa.Exp.ExpInt.step (Mldsa.Exp.ExpInt.const offset)
  split_ifs with h0
  on_goal 1 => refine (GSpecAt.pure (P := fun c g' => Forced g' fun val => val c = Mldsa.Exp.gz offset)
      fun val hv => by show val .one = _; rw [hv.one, h0, Mldsa.Exp.gz_zero]).bind ?_
  on_goal 2 => refine (spec_konst_gexp offset g1).bind ?_
  all_goals
    intro c0 g2 he2 _ hc0
    refine (GSpecAt.forIn_range 0 (min bits.size weights.size) (c0, offset, offset) _ I g2
      (fun val hv => by simp only [List.take_zero, List.foldl_nil]; rw [hc0 val hv]; rfl) ?_).bind
      fun st g3 he3 _ hI => (spec_check _ g3).bind fun _ g4 he4 _ hchk => GSpecAt.pure
        ⟨fun val hv => ?_, fun hok => ⟨?_, hchk hok⟩⟩
    rotate_left
    · have h := hI val (hv.of_ext he4)
      rw [Nat.zero_add, Nat.sub_zero, ← bitPairs_length val bits weights, List.take_length] at h
      exact h
    · have := hreq (he2.ok (he3.ok (he4.ok hok)))
      simpa using this
    intro k _ hk st g' _ hst
    refine (spec_konst_gexp _ g').bind fun cy g5 he5 _ hcy => ?_
    refine (spec_konst _ g5).bind fun cc g6 he6 _ hcc => ?_
    refine (spec_row _ _ _ g6).bind fun f g7 he7 _ ⟨_, hf⟩ => ?_
    refine (spec_mul _ _ g7).bind fun x g8 he8 _ hx => ?_
    have hcell : Forced g8 fun val => val x = val st.1 * Mldsa.Exp.factor (val (bits.getD k .zero))
        (weights.getD k 0) := fun val hv => by
      have hv7 := hv.of_ext he8
      have hv6 := hv7.of_ext he7
      have hv5 := hv6.of_ext he6
      show val x = _
      rw [hx val hv.toRSat, hf val hv7.toRSat, hcc val hv6, hcy val hv5, gexp_eq_gz]
      rfl
    split_ifs with hw
    all_goals refine GSpecAt.pure ⟨_, rfl, fun val hv => ?_⟩
    all_goals
      have hv' := (((hv.of_ext he8).of_ext he7).of_ext he6).of_ext he5
      show (⟨val x, _, _⟩ : Mldsa.Exp.ExpInt) = _
      rw [foldl_take_succ _ _ _ (by rw [bitPairs_length]; omega), bitPairs_getElem, ← hst val hv',
        Mldsa.Exp.ExpInt.step, hcell val hv]
    · rw [ite_eq_left hw]
    · rw [ite_eq_right hw]

/-! ## Bits, sums, constants, equalities -/

/-- Every source of `xs` reads a bit (`v² = v`) under every valuation satisfying `g`. -/
def AllBits (g : Gb) (xs : Array Src) : Prop := ForcedR g fun val => ∀ x ∈ xs, val x * val x = val x

/-- Extensions keep bits bits. -/
theorem AllBits.of_ext {g g' : Gb} {xs : Array Src} (h : Ext g g') (hb : AllBits g xs) : AllBits g' xs :=
  ForcedR.of_ext h hb

/-- The bits' values are bits, as `Mldsa.Exp` states it. -/
theorem AllBits.map {g : Gb} {xs : Array Src} (hb : AllBits g xs) {val : Src → K} (hv : GSat val g) :
    ∀ b ∈ xs.toList.map val, b * b = b := by
  intro b hb'
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hb'
  exact hb val hv.toRSat x (Array.mem_toList_iff.1 hx)

/-- **`bits_of(v, n)`**: `n` sources, each a bit. -/
theorem spec_bits (n : Nat) (g : Gb) :
    GSpecAt (Gb.bits n) g fun out g' => out.size = n ∧ AllBits g' out := by
  unfold Gb.bits
  dsimp only
  refine (GSpecAt.forIn_range 0 n #[] _ (fun k out g' => out.size = k ∧ AllBits g' out) g
    ⟨rfl, fun _ _ x hx => absurd hx (by simp)⟩ ?_).bind fun out g' _ _ ⟨hs, hb⟩ =>
      GSpecAt.pure ⟨by rw [hs]; omega, hb⟩
  intro k _ _ out g' _ ⟨hs, hb⟩
  refine (spec_bit g').bind fun o g'' he _ ⟨_, _, ho⟩ => GSpecAt.pure ⟨_, rfl, by simp [hs], fun val hv x hx => ?_⟩
  rcases Array.mem_push.1 hx with hx | rfl
  · exact hb val (hv.of_ext he) x hx
  · exact ho val hv

/-- The weights `s·2^i` read as `Mldsa.Exp`'s `binary s`. -/
theorem bitPairs_binary (val : Src → K) (bs : Array Src) (s : Int) {n : Nat} (hn : bs.size = n) :
    bitPairs val bs ((Array.range n).map fun i => s * 2 ^ i) =
      Mldsa.Exp.ExpInt.binary s (bs.toList.map val) := by
  subst hn
  simp [bitPairs, Mldsa.Exp.ExpInt.binary, Mldsa.Exp.ExpInt.binWeights, List.map_map, Function.comp_def]

/-- `binaryWeights n` are the weights `1·2^i`. -/
theorem binaryWeights_eq (n : Nat) : Gb.binaryWeights n = (Array.range n).map fun i => (1 : Int) * 2 ^ i := by
  simp [Gb.binaryWeights]

/-- **`int_bits(v, n)`**: `n` bits and their integer, `Mldsa.Exp`'s `reduceT` (`fromBits 0 (binary 1 ·)`) of their
values. -/
theorem spec_intBits (n : Nat) (g : Gb) :
    GSpecAt (Gb.intBits n) g fun r g' => r.2.size = n ∧ AllBits g' r.2 ∧
      Forced g' (fun val => toE val r.1 = Mldsa.Exp.ExpInt.reduceT (r.2.toList.map val)) ∧
      (g'.ok = true → CheckedB r.1) := by
  unfold Gb.intBits
  refine (spec_bits n g).bind fun bs g1 _ _ ⟨hs, hb⟩ => (spec_intFromBits _ _ 0 g1).bind
    fun i g2 he2 _ ⟨hi, hc⟩ => GSpecAt.pure ⟨hs, hb.of_ext he2, fun val hv => ?_, fun hok => (hc hok).2⟩
  show toE val i = _
  rw [hi val hv, binaryWeights_eq, bitPairs_binary val bs 1 hs]
  rfl

/-- **`add(a, b)`**: `Mldsa.Exp`'s `add` of the readings; checked if `ok`. -/
theorem spec_add (a b : ExpInt) (g : Gb) :
    GSpecAt (Gb.add a b) g fun r g' =>
      Forced g' (fun val => toE val r = (toE val a).add (toE val b)) ∧ (g'.ok = true → CheckedB r) := by
  unfold Gb.add
  refine (spec_mul _ _ g).bind fun c g1 _ _ hc => (spec_check _ g1).bind fun _ g2 he2 _ hchk =>
    GSpecAt.pure ⟨fun val hv => ?_, hchk⟩
  show (⟨val c, _, _⟩ : Mldsa.Exp.ExpInt) = ⟨val a.cell * val b.cell, _, _⟩
  rw [hc val (hv.of_ext he2).toRSat]
  rfl

/-- **`add_const(a, c)`**: `Mldsa.Exp`'s `addConst` of the reading; checked if `ok`. -/
theorem spec_addConst (a : ExpInt) (c : Int) (g : Gb) :
    GSpecAt (Gb.addConst a c) g fun r g' =>
      Forced g' (fun val => toE val r = (toE val a).addConst c) ∧ (g'.ok = true → CheckedB r) := by
  unfold Gb.addConst
  refine (spec_konst_gexp c g).bind fun k g1 _ _ hk => (spec_mul _ _ g1).bind fun m g2 he2 _ hm =>
    (spec_check _ g2).bind fun _ g3 he3 _ hchk => GSpecAt.pure ⟨fun val hv => ?_, hchk⟩
  show (⟨val m, _, _⟩ : Mldsa.Exp.ExpInt) = ⟨val a.cell * Mldsa.Exp.gz c, _, _⟩
  rw [hm val (hv.of_ext he3).toRSat, hk val ((hv.of_ext he3).of_ext he2)]
  rfl

/-- **`assert_int_eq(a, b)`**: the cells equal; both checked if `ok`. -/
theorem spec_assertIntEq (a b : ExpInt) (g : Gb) :
    GSpecAt (Gb.assertIntEq a b) g fun _ g' =>
      Forced g' (fun val => val a.cell = val b.cell) ∧ (g'.ok = true → CheckedB a ∧ CheckedB b) := by
  unfold Gb.assertIntEq
  refine (spec_check a g).bind fun _ g1 _ _ ha => (spec_check b g1).bind fun _ g2 he2 _ hb =>
    (spec_assertEq _ _ g2).mono fun _ g3 he3 _ he => ⟨he, fun hok => ⟨ha (he2.ok (he3.ok hok)), hb (he3.ok hok)⟩⟩

/-! ## Squares and scaling -/

/-- `size n = log2 n + 1` for `n ≠ 0`: the Rust's `63 − leading_zeros(ζ)` (`topBit`) is `size ζ − 1`. -/
theorem size_eq_log2_succ {n : Nat} (hn : n ≠ 0) : Nat.size n = Nat.log2 n + 1 := by
  apply le_antisymm
  · exact Nat.size_le.2 Nat.lt_log2_self
  · exact Nat.lt_size.2 (Nat.log2_self_le hn)

/-- The last entry of a nonempty array. -/
theorem back?_getD {sq : Array Src} (h : 0 < sq.size) (y : Src) :
    sq.back?.getD y = sq.getD (sq.size - 1) .zero := by
  simp [Array.back?, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (show sq.size - 1 < sq.size by omega)]

/-- A chain extended by the square of its last entry. -/
theorem SqChain.push {g : Gb} {y : Src} {sq : Array Src} (hs : SqChain g y sq) {o : Src}
    (ho : Forced g fun val => val o = val (sq.getD (sq.size - 1) .zero) * val (sq.getD (sq.size - 1) .zero)) :
    SqChain g y (sq.push o) := by
  obtain ⟨h0, hy, hch⟩ := hs
  have hget : ∀ j < sq.size, (sq.push o).getD j .zero = sq.getD j .zero := fun j hj => by
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, hj.ne, Array.getElem?_eq_getElem hj]
  refine ⟨by simp, by rw [hget 0 h0, hy], fun val hv i hi => ?_⟩
  simp only [Array.size_push] at hi
  rw [hget i (by omega)]
  by_cases hlt : i + 1 < sq.size
  · rw [hget (i + 1) hlt]
    exact hch val hv i hlt
  · have : i + 1 = sq.size := by omega
    rw [this, show i = sq.size - 1 by omega]
    rw [show (sq.push o).getD sq.size .zero = o by simp [Array.getD_eq_getD_getElem?]]
    exact ho val hv

/-- A prefix of a chain is a chain. -/
theorem SqChain.extract {g : Gb} {y : Src} {sq : Array Src} (hs : SqChain g y sq) {n : Nat} (hn : 0 < n)
    (hn' : n ≤ sq.size) : SqChain g y (sq.extract 0 n) ∧ (sq.extract 0 n).size = n := by
  obtain ⟨h0, hy, hch⟩ := hs
  have hsz : (sq.extract 0 n).size = n := by simp [Array.size_extract]; omega
  have hget : ∀ j < n, (sq.extract 0 n).getD j .zero = sq.getD j .zero := fun j hj => by
    have hj' : j < sq.size := by omega
    simp [Array.getD_eq_getD_getElem?, hj, hj']
  refine ⟨⟨by omega, by rw [hget 0 hn, hy], fun val hv i hi => ?_⟩, hsz⟩
  rw [hsz] at hi
  rw [hget i (by omega), hget (i + 1) hi]
  exact hch val hv i (by omega)

/-- **`squares(y, top)`** (a row's output `y`): if `ok`, `top + 1` sources, a chain of squares from `y`; the cache stays
sound. -/
theorem spec_squares (y : Src) (top : Nat) (g : Gb) :
    GSpecAt (Gb.squares y top) g fun out g' => g'.ok = true → out.size = top + 1 ∧ SqChain g' y out := by
  unfold Gb.squares
  split
  · next r =>
    dsimp only
    refine (spec_get g).bind fun x g1 _ hok1 ⟨hx, hg1⟩ => ?_
    subst hx hg1
    have h0 : SqChain g1 (.row r) ((g1.squareCache.get? r).getD #[.row r]) := by
      cases hc : g1.squareCache.get? r with
      | none => exact ⟨by simp, by simp [Array.getD_eq_getD_getElem?], fun val hv i hi => by simp at hi⟩
      | some sq => exact hok1.squares r sq hc
    refine (GSpecAt.forIn_range _ (top + 1) _ _ (fun k sq g' => SqChain g' (.row r) sq ∧ sq.size = k) _
      ⟨h0, rfl⟩ ?_).bind fun sq g2 _ hok2 ⟨hch, hsz⟩ => ?_
    · intro k _ _ sq g' _ ⟨hch, hsz⟩
      refine (spec_sqr _ g').bind fun o g'' he _ ho =>
        GSpecAt.pure ⟨_, rfl, (hch.of_ext he).push fun val hv => ?_, by simp [hsz]⟩
      show val o = _
      rw [ho val hv.toRSat, back?_getD hch.1]
    · intro _
      rw [grun_bind, grun_modify, grun_pure]
      have he : Ext g2 { g2 with squareCache := g2.squareCache.insert r sq } :=
        ⟨List.prefix_refl _, List.prefix_refl _, List.prefix_refl _, id⟩
      refine ⟨he, ⟨fun w s h => (hok2.consts w s h).of_ext he, fun r' sq' h => ?_⟩, fun _ => ?_⟩
      · rw [Std.HashMap.get?_insert] at h
        split at h
        · next hr =>
          cases h
          have : r = r' := by simpa using hr
          subst this
          exact hch.of_ext he
        · exact (hok2.squares r' sq' h).of_ext he
      · obtain ⟨h1, h2⟩ := (hch.of_ext he).extract (n := top + 1) (by omega) (by omega)
        exact ⟨h2, h1⟩
  · exact (spec_require false g).bind fun _ g1 _ _ h => GSpecAt.pure fun hok => absurd (h hok) (by simp)

/-- **`scale(a, ζ)`**: if `ok`, `a.lo ≥ 0`, the result is checked and reads `Mldsa.Exp`'s `scale` of `a`'s reading by
the squares of its cell (`Squares`, up to `size ζ`). -/
theorem spec_scale (a : ExpInt) (zeta : Nat) (g : Gb) :
    GSpecAt (Gb.scale a zeta) g fun r g' => g'.ok = true → 0 ≤ a.lo ∧ CheckedB r ∧
      Forced g' (fun val => ∃ σ : Nat → K, Mldsa.Exp.ExpInt.Squares (val a.cell) σ (Nat.size zeta) ∧
        toE val r = (toE val a).scale σ zeta) := by
  unfold Gb.scale
  dsimp only
  refine (spec_require _ g).bind fun _ g1 _ _ hreq => ?_
  have hlo : g1.ok = true → 0 ≤ a.lo := fun h => by simpa using hreq h
  split_ifs with hz
  · subst hz
    refine GSpecAt.pure fun hok => ⟨hlo hok, by unfold CheckedB Mldsa.Exp.intBound; decide,
      fun val hv => ⟨fun _ => val a.cell, ⟨rfl, fun i hi => absurd hi (by simp)⟩, ?_⟩⟩
    simp [toE, Mldsa.Exp.ExpInt.scale, Mldsa.Exp.ExpInt.scaleCell, hv.one]
  refine (spec_squares _ _ g1).bind fun sq g2 he2 _ hsq => ?_
  let I : Nat → Src → Gb → Prop := fun k cell g' => Forced g' fun val =>
    val cell = ∏ j ∈ Finset.range k, if zeta.testBit j then val (sq.getD j .zero) else 1
  refine (GSpecAt.forIn_range 0 sq.size Src.one _ I g2 (fun val hv => by
      show val .one = _
      rw [Finset.range_zero, Finset.prod_empty, hv.one]) ?_).bind
    fun cell g3 he3 _ hI => (spec_check _ g3).bind fun _ g4 he4 _ hchk => GSpecAt.pure fun hok => ?_
  · intro k _ _ cell g' _ hc
    by_cases hb : zeta >>> k % 2 = 1
    · rw [ite_eq_left hb]
      refine (spec_mul _ _ g').bind fun o g'' he _ ho => GSpecAt.pure ⟨o, rfl, fun val hv => ?_⟩
      show val o = _
      rw [ho val hv.toRSat, hc val (hv.of_ext he), Finset.prod_range_succ,
        ite_eq_left ((shiftRight_mod_two zeta k).mp hb)]
    · rw [ite_eq_right hb]
      refine GSpecAt.pure ⟨cell, rfl, fun val hv => ?_⟩
      show val cell = _
      rw [hc val hv, Finset.prod_range_succ, ite_eq_right (fun h => hb ((shiftRight_mod_two zeta k).mpr h)),
        mul_one]
  obtain ⟨hsz, hch⟩ := hsq (he3.ok (he4.ok hok))
  have hsize : sq.size = Nat.size zeta := by rw [hsz, size_eq_log2_succ hz]; rfl
  refine ⟨hlo (he2.ok (he3.ok (he4.ok hok))), hchk hok, fun val hv => ⟨fun j => val (sq.getD j .zero), ⟨?_, ?_⟩, ?_⟩⟩
  · show val (sq.getD 0 .zero) = val a.cell
    rw [hch.2.1]
  · intro i hi
    rw [Mldsa.Exp.gate_sqr]
    exact hch.2.2 val ((hv.of_ext he4).of_ext he3) i (by omega)
  · have h := hI val (hv.of_ext he4)
    rw [Nat.zero_add, Nat.sub_zero, hsize] at h
    show (⟨val cell, _, _⟩ : Mldsa.Exp.ExpInt) = ⟨Mldsa.Exp.ExpInt.scaleCell _ zeta, _, _⟩
    rw [h]
    rfl

/-! ## `int_wires`, `scale_reduce`, `sub_lazy` -/

/-- **`int_wires`**: the product with its denominator restored holds `unit · v` for an `n`-bit integer `v`. -/
theorem spec_intWires (n : Nat) (unit : Int) (g : Gb) :
    GSpecAt (Gb.intWires n unit) g fun t g' => g'.ok = true →
      t.lo = 0 ∧ t.hi = unit * (2 ^ n - 1) ∧ CheckedB t ∧
      Forced g' fun val => ∃ v : Int, 0 ≤ v ∧ v < 2 ^ n ∧ (toE val t).Holds (unit * v) := by
  unfold Gb.intWires
  dsimp only
  refine (spec_require _ g).bind fun _ g1 _ _ hreq => ?_
  let I : Nat → Src × K → Gb → Prop := fun i st g' =>
    0 < unit → unit * (2 ^ n - 1) < Mldsa.Exp.intBound →
      Forced g' fun val => ∃ v : Int, 0 ≤ v ∧ v < 2 ^ i ∧ val st.1 * st.2 = Mldsa.Exp.gz (unit * v)
  refine (GSpecAt.forIn_range 0 n (Src.one, 1) _ I g1
    (fun _ _ val hv => ⟨0, le_rfl, by simp, by simp [hv.one]⟩) ?_).bind fun st g2 he2 _ hI => ?_
  · intro i _ hi st g' _ hst
    refine (spec_konst _ g').bind fun c g3 he3 _ hc => (spec_wire g3).bind fun u g4 he4 _ _ =>
      (spec_row _ _ _ g4).bind fun z g5 he5 _ ⟨_, hz⟩ => (spec_assertEq _ _ g5).bind fun _ g6 he6 _ heq =>
        (spec_mul _ _ g6).bind fun x g7 he7 _ hx => GSpecAt.pure ⟨_, rfl, fun hu hb val hv => ?_⟩
    have hv6 := hv.of_ext he7
    have hv5 := hv6.of_ext he6
    have hv3 := (hv5.of_ext he5).of_ext he4
    obtain ⟨v, hv0, hvlt, hprod⟩ := hst hu hb val (hv3.of_ext he3)
    have h : val z = val .zero := heq val hv6
    rw [hz val hv5.toRSat, hc val hv3, gexp_eq_gz, hv.zero] at h
    obtain ⟨v', h0, hlt, hval⟩ := Mldsa.Exp.ExpInt.wire_step hu hi hb hv0 hvlt h
    refine ⟨v', h0, hlt, ?_⟩
    dsimp only
    rw [hx val hv.toRSat, gexp_eq_gz, ← hval, ← hprod]
    ac_rfl
  · refine (spec_konst _ g2).bind fun restore g3 he3 _ hr => (spec_mul _ _ g3).bind fun x g4 he4 _ hx =>
      (spec_check _ g4).bind fun _ g5 he5 _ hchk => GSpecAt.pure fun hok =>
        ⟨rfl, rfl, hchk hok, fun val hv => ?_⟩
    have hv4 := hv.of_ext he5
    have hv3 := hv4.of_ext he4
    have hu : 0 < unit := of_decide_eq_true (hreq (he2.ok (he3.ok (he4.ok (he5.ok hok)))))
    rw [Nat.zero_add, Nat.sub_zero] at hI
    obtain ⟨v, h0, hlt, hval⟩ := hI hu (hchk hok).2 val (hv3.of_ext he3)
    refine ⟨v, h0, hlt, ?_, mul_nonneg hu.le h0, mul_le_mul_of_nonneg_left (by omega) hu.le⟩
    show val x = _
    rw [hx val hv4.toRSat, hr val hv3, hval]

/-- The final assertion of `scale_reduce`: the difference is `q·k` with `k` in the allocated range. -/
private theorem spec_multiple (lhs rhs t : ExpInt) (q : Int) (g : Gb) :
    GSpecAt (do
      let k ← Gb.intWires (bitLen ((lhs.hi - rhs.lo).tdiv q)) q
      let sum ← Gb.add rhs k
      Gb.assertIntEq lhs sum
      return t) g fun out g' => out = t ∧ (g'.ok = true → Forced g' fun val =>
        ∀ l r, (toE val lhs).Holds l → (toE val rhs).Holds r →
          ∃ k : Int, 0 ≤ k ∧ k < 2 ^ bitLen ((lhs.hi - rhs.lo).tdiv q) ∧ l = r + q * k) := by
  refine (spec_intWires _ _ g).bind fun k g1 _ _ hk => (spec_add _ _ g1).bind fun sum g2 he2 _ ⟨hs, _⟩ =>
    (spec_assertIntEq _ _ g2).bind fun _ g3 he3 _ ⟨heq, hc⟩ =>
      GSpecAt.pure ⟨rfl, fun hok val hv l r hl hr => ?_⟩
  have hv2 := hv.of_ext he3
  obtain ⟨kv, h0, hlt, hkv⟩ := (hk (he2.ok (he3.ok hok))).2.2.2 val (hv2.of_ext he2)
  have hsum : (toE val sum).Holds (r + q * kv) := by rw [hs val hv2]; exact hr.add hkv
  exact ⟨kv, h0, hlt, Mldsa.Exp.ExpInt.eq_of_cell_eq hl hsum (hc hok).1 (hc hok).2 (heq val hv)⟩

/-- The quotient width computed from the bounds of the two sides of `scale_reduce`. -/
def scaleBits (frac : Int × Int) (q vHi tHi : Int) : Nat :=
  let (a, b) := frac
  let top := if 0 < a then a * vHi + q * ((b * tHi + q - 1).tdiv q) else -a * vHi + b * tHi
  bitLen (top.tdiv q)

/-- **`scale_reduce`**: the wires give bounded `t` and `k`. The checked integer equation for either sign gives
`t ≡ ζ·v` modulo prime `q`, independently of the choice of fraction. -/
theorem spec_scaleReduce (v : ExpInt) (zeta : Nat) (frac : Int × Int) (q tbits : Nat) (hq : q.Prime) (g : Gb) :
    GSpecAt (Gb.scaleReduce v zeta frac q tbits) g fun t g' => g'.ok = true → 0 ≤ v.lo ∧
      Forced g' fun val => t.lo = 0 ∧ t.hi = 2 ^ tbits - 1 ∧ ∀ x, (toE val v).Holds x →
        ∃ tv kv : Int, (toE val t).Holds tv ∧ tv ≡ zeta * x [ZMOD (q : Int)] ∧ 0 ≤ tv ∧ tv < 2 ^ tbits ∧
          0 ≤ kv ∧ kv < 2 ^ scaleBits frac q v.hi t.hi ∧
          if 0 < frac.1 then frac.1 * x + q * ((frac.2 * t.hi + q - 1).tdiv q) = frac.2 * tv + q * kv
          else -frac.1 * x + frac.2 * tv = q * kv := by
  obtain ⟨a, b⟩ := frac
  unfold Gb.scaleReduce
  dsimp only
  refine (spec_require _ g).bind fun _ g1 _ _ hreq => (spec_intWires _ _ g1).bind fun t g2 he2 _ ht =>
    (spec_scale _ _ g2).bind fun bt g3 he3 _ hbt => (spec_scale _ _ g3).bind fun av g4 he4 _ hav => ?_
  split_ifs with ha
  on_goal 1 =>
    refine (spec_addConst _ _ g4).bind fun lhs g5 he5 _ ⟨hl, _⟩ => ?_
    simp only [pure_bind]
    refine (spec_multiple lhs bt t q g5).mono ?_
  on_goal 2 =>
    refine (spec_add _ _ g4).bind fun lhs g5 he5 _ ⟨hl, _⟩ => ?_
    simp only [pure_bind]
    refine (spec_multiple lhs ExpInt.zero t q g5).mono ?_
  all_goals
    rintro out g6 he6 _ ⟨hout, hm⟩ hok
    subst out
    have ok4 := he5.ok (he6.ok hok)
    have ok3 := he4.ok ok4
    have ok2 := he3.ok ok3
    have hf := hreq (he2.ok ok2)
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq, beq_iff_eq] at hf
    obtain ⟨⟨⟨_, hb⟩, hb'⟩, hfrac⟩ := hf
    obtain ⟨ht0, hthi, _, htval⟩ := ht ok2
    rw [one_mul] at hthi
    refine ⟨(hav ok4).1, fun val hv => ⟨ht0, hthi, fun x hx => ?_⟩⟩
    have hv5 := hv.of_ext he6
    have hv4 := hv5.of_ext he5
    have hv3 := hv4.of_ext he4
    obtain ⟨tv, h0, hlt, htv⟩ := htval val (hv3.of_ext he3)
    rw [one_mul] at htv
    obtain ⟨σ, hσ, hbe⟩ := (hbt ok3).2.2 val hv3
    obtain ⟨τ, hτ, hae⟩ := (hav ok4).2.2 val hv4
    have hbtv : (toE val bt).Holds (tv * b.toNat) := by rw [hbe]; exact htv.scale hσ
    have havx : (toE val av).Holds (x * a.natAbs) := by rw [hae]; exact hx.scale hτ
    have hahi : av.hi = v.hi * a.natAbs := congrArg Mldsa.Exp.ExpInt.hi hae
    have hle := hl val hv5
    have hbcast := Int.toNat_of_nonneg hb.le
    rw [hbcast, mul_comm] at hbtv
    rw [Int.natCast_natAbs, mul_comm] at havx
    rw [Int.natCast_natAbs, mul_comm] at hahi
  · have hlo : bt.lo = t.lo * b.toNat := congrArg Mldsa.Exp.ExpInt.lo hbe
    have hhi : lhs.hi = av.hi + q * ((b * t.hi + q - 1).tdiv q) := congrArg Mldsa.Exp.ExpInt.hi hle
    rw [abs_of_pos ha] at havx hahi
    obtain ⟨k, hk, hk', he⟩ := hm hok val hv _ _ (by rw [hle]; exact havx.addConst _) hbtv
    rw [hhi, hahi, hlo, ht0, zero_mul, sub_zero] at hk'
    refine ⟨tv, k, htv, Mldsa.Exp.ExpInt.scaleReduce_sound (M := (b * t.hi + q - 1).tdiv q)
      (k := k) hq hb hb' hfrac (by rwa [ite_eq_left ha]), h0, hlt, hk, ?_, ?_⟩
    · simpa only [scaleBits, ite_eq_left ha] using hk'
    · simpa only [ite_eq_left ha] using he
  · have hbhi : bt.hi = t.hi * b.toNat := congrArg Mldsa.Exp.ExpInt.hi hbe
    have hhi : lhs.hi = av.hi + bt.hi := congrArg Mldsa.Exp.ExpInt.hi hle
    rw [abs_of_nonpos (le_of_not_gt ha)] at havx hahi
    have hz : (toE val ExpInt.zero).Holds 0 := ⟨by rw [Mldsa.Exp.gz_zero]; exact hv.one, le_rfl, le_rfl⟩
    obtain ⟨k, hk, hk', he⟩ := hm hok val hv _ _ (by rw [hle]; exact havx.add hbtv) hz
    rw [hbcast, mul_comm] at hbhi
    rw [hhi, hahi, hbhi, show ExpInt.zero.lo = 0 from rfl, sub_zero] at hk'
    rw [zero_add] at he
    refine ⟨tv, k, htv, Mldsa.Exp.ExpInt.scaleReduce_sound (M := 0) (k := k) hq hb hb' hfrac
      (by rwa [ite_eq_right ha]), h0, hlt, hk, ?_, ?_⟩
    · simpa only [scaleBits, ite_eq_right ha] using hk'
    · simpa only [ite_eq_right ha] using he

/-- **`sub_lazy(a, t, c)`**: if `ok`, the result is checked; under every satisfying valuation it reads `Mldsa.Exp`'s
`subLazy` of the readings with its free cell `f`, and `f · g^t = g^a · g^c` (the assertion), so `Mldsa.Exp`'s
`Holds.subLazy` applies (`holds_subLazy`). -/
theorem spec_subLazy (a t : ExpInt) (c : Int) (g : Gb) :
    GSpecAt (Gb.subLazy a t c) g fun r g' => (g'.ok = true → CheckedB r) ∧
      Forced g' (fun val => toE val r = (toE val a).subLazy (toE val t) c (val r.cell) ∧
        val r.cell * (toE val t).cell = ((toE val a).addConst c).cell) := by
  unfold Gb.subLazy
  refine (spec_addConst a c g).bind fun ac g1 _ _ ⟨hac, _⟩ => (spec_free g1).bind fun f g2 he2 _ _ =>
    (spec_mul _ _ g2).bind fun prod g3 he3 _ hprod => (spec_assertEq _ _ g3).bind fun _ g4 he4 _ heq =>
      (spec_check _ g4).bind fun _ g5 he5 _ hchk => GSpecAt.pure ⟨hchk, fun val hv => ⟨rfl, ?_⟩⟩
  have hv4 := hv.of_ext he5
  have hv3 := hv4.of_ext he4
  have hv1 := (hv3.of_ext he3).of_ext he2
  show val f * val t.cell = ((toE val a).addConst c).cell
  rw [← hprod val hv3.toRSat, heq val hv4]
  exact congrArg Mldsa.Exp.ExpInt.cell (hac val hv1)

/-- `sub_lazy` holds `a + c − t`. -/
theorem holds_subLazy {val : Src → K} {a t r : ExpInt} {c u v : Int}
    (h : toE val r = (toE val a).subLazy (toE val t) c (val r.cell) ∧
      val r.cell * (toE val t).cell = ((toE val a).addConst c).cell)
    (ha : (toE val a).Holds u) (ht : (toE val t).Holds v) : (toE val r).Holds (u + c - v) := by
  rw [h.1]
  exact ha.subLazy ht c h.2

end Mldsa.Link

end
