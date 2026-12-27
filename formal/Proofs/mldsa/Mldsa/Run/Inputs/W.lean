-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Inputs.H
public import Mldsa.Fips.Encode
public import Mldsa.Ntt.Bounds

/-!
# The circuit's input section "w: decompose, UseHint"

`run`'s `w'_approx` (`Spec.Mldsa.Circuit.Gb.wCoeff`, `Gb.wInts`): per coefficient (`8 × 256`, row by row) its
decomposition's bits (`r1` in `4`, `e = r0 + γ2` in `19`, `gt_const(e, 2γ2)` and `andn(any e, any r1)` asserted
zero), its exponent integer `int_from_bits(r1 ‖ e, 2γ2 · 2^k ‖ 2^k, q − γ2)`, and UseHint's four output bits
(`r1 ± 1 mod 16` by ripple, selected by `gt_const(e, γ2)` and the hint bit).

- `spec_wCoeff`: one coefficient, by `Mldsa.Bits.w_section`: the output bits are bits under every
  valuation satisfying the rows; under every valuation satisfying the final state the exponent integer holds `w + q` for
  an integer `w` (`r1 · 2γ2 + e − γ2`), with bounds `Mldsa.Ntt.wIn`, and the four output bits are
  `bitsOf (UseHint(h, w)) 4` (`WCoeffOk`);
- `wInts_eq`: the section as rows of `wCoeff` (`wRow`, by `rfl`); `spec_wRow`: one row;
- **`spec_wInts`**: the section's exponent integers hold `w[i][n] + q` for one `w : Vector Poly 8`, and its `8192`
  output wires (bits) spell `w1Encode (w1Of h w)` for the hint `h` the hint wires spell, bit by bit in the form of
  `Mldsa.Fips.bitOf_w1Encode_w1Of'` and as bytes (`wireBytes`).
-/

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## The ripple's cells, a step at a time -/

section Ripple

variable {F : Type} [Field F]

/-- The increment keeps the length. -/
theorem length_incFrom : ∀ (c : F) (r : List F), (Bits.incFrom c r).1.length = r.length
  | _, [] => rfl
  | c, a :: r => by simp only [Bits.incFrom, List.length_cons, length_incFrom]

/-- The decrement keeps the length. -/
theorem length_decFrom : ∀ (b : F) (r : List F), (Bits.decFrom b r).1.length = r.length
  | _, [] => rfl
  | b, a :: r => by simp only [Bits.decFrom, List.length_cons, length_decFrom]

/-- One step of the increment: from carry `c` at position `k`, output `k` is `r_k ⊕ c` and the carry `r_k ∧ c`. -/
theorem incFrom_step {R : List F} {k : Nat} {c : F} (hk : k < R.length)
    (h : (Bits.incFrom c (R.drop k)).1 = (Bits.incG R).drop k) :
    (Bits.incFrom (Bits.andG R[k] c) (R.drop (k + 1))).1 = (Bits.incG R).drop (k + 1) ∧
      (Bits.incG R).getD k 0 = Bits.xorG R[k] c := by
  have hl : k < (Bits.incG R).length := by rw [Bits.incG, length_incFrom]; exact hk
  rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hl] at h
  simp only [Bits.incFrom, List.cons.injEq] at h
  exact ⟨h.2, by rw [List.getD_eq_getElem _ _ hl, h.1]⟩

/-- One step of the decrement: from borrow `b` at position `k`, output `k` is `r_k ⊕ b` and the borrow
`b ∧ ¬r_k`. -/
theorem decFrom_step {R : List F} {k : Nat} {b : F} (hk : k < R.length)
    (h : (Bits.decFrom b (R.drop k)).1 = (Bits.decG R).drop k) :
    (Bits.decFrom (Bits.andnG R[k] b) (R.drop (k + 1))).1 = (Bits.decG R).drop (k + 1) ∧
      (Bits.decG R).getD k 0 = Bits.xorG R[k] b := by
  have hl : k < (Bits.decG R).length := by rw [Bits.decG, length_decFrom]; exact hk
  rw [List.drop_eq_getElem_cons hk, List.drop_eq_getElem_cons hl] at h
  simp only [Bits.decFrom, List.cons.injEq] at h
  exact ⟨h.2, by rw [List.getD_eq_getElem _ _ hl, h.1]⟩

end Ripple

/-- The values of bit wires are bits, as a list. -/
theorem AllBits.mapR {g : Gb} {xs : Array Src} (hb : AllBits g xs) {val : Src → K} (hv : RSat val g) :
    ∀ y ∈ xs.toList.map val, y * y = y := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hb val hv x (Array.mem_toList_iff.1 hx)

/-- `set!` within bounds, read back. -/
theorem getD_set! {α : Type} (a : Array α) {k : Nat} (j : Nat) (x d : α) (hk : k < a.size) :
    (a.set! k x).getD j d = if j = k then x else a.getD j d := by
  by_cases hj : j = k
  · subst hj
    simp [Array.getD_eq_getD_getElem?, hk]
  · simp [Array.getD_eq_getD_getElem?, hj, Ne.symm hj]

/-- `push`, read below the old size. -/
theorem getD_push_lt {α : Type} (a : Array α) (x d : α) {j : Nat} (hj : j < a.size) :
    (a.push x).getD j d = a.getD j d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_push, Nat.ne_of_lt hj]

/-- `push`, read at the old size. -/
theorem getD_push_size {α : Type} (a : Array α) (x d : α) : (a.push x).getD a.size d = x := by
  simp [Array.getD_eq_getD_getElem?]

/-- The values of an array's wires, read by `getD`, are the wires' values (`.zero` reading `0`). -/
theorem getD_map_val {val : Src → K} (hv0 : val .zero = 0) (xs : Array Src) (k : Nat) :
    (xs.toList.map val).getD k 0 = val (xs.getD k .zero) := by
  by_cases hk : k < xs.size
  · simp [Array.getD_eq_getD_getElem?, hk]
  · simp [Array.getD_eq_getD_getElem?, hk, hv0]

/-- `gt_const` of bits is a bit. -/
theorem gtConstG_bit {E : List K} (hE : ∀ x ∈ E, x * x = x) {c : Nat} (hc : c < 2 ^ E.length) :
    Bits.gtConstG E c * Bits.gtConstG E c = Bits.gtConstG E c := by
  obtain ⟨e, rfl⟩ := Bits.bools_of_bitRows E hE
  rw [List.length_map] at hc
  rw [Bits.gtConstG_spec e c hc]
  cases decide (c < Bits.val e) <;> simp [Bits.bitF]

/-- UseHint's output cells on bits are bits. -/
theorem useHintBitsG_bit {hv pv : K} {R : List K} (hh : hv * hv = hv) (hp : pv * pv = pv)
    (hR : ∀ x ∈ R, x * x = x) (k : Nat) :
    (Bits.useHintBitsG hv pv R).getD k 0 * (Bits.useHintBitsG hv pv R).getD k 0 =
      (Bits.useHintBitsG hv pv R).getD k 0 := by
  obtain ⟨r, rfl⟩ := Bits.bools_of_bitRows R hR
  obtain ⟨b, rfl⟩ := (Bits.isBit_of_mul_self hh).exists_bool
  obtain ⟨p, rfl⟩ := (Bits.isBit_of_mul_self hp).exists_bool
  rw [Bits.useHintBitsG_map, show (0 : K) = Bits.bitF false from rfl, List.getD_map]
  cases ((bif b then (bif p then Bits.incB r else Bits.decB r) else r).getD k false) <;> simp [Bits.bitF]

/-- UseHint's output cells, entry by entry. -/
theorem useHintBitsG_getD (hv pv : K) {R : List K} (hR : R.length = 4) {k : Nat} (hk : k < 4) :
    (Bits.useHintBitsG hv pv R).getD k 0 =
      Bits.muxG hv (R.getD k 0) (Bits.muxG pv ((Bits.decG R).getD k 0) ((Bits.incG R).getD k 0)) := by
  rw [Bits.useHintBitsG, getD_zipWith3 _ 0 0 0 0 _ _ _ k (by omega)
    (by rw [Bits.incG, length_incFrom]; omega) (by rw [Bits.decG, length_decFrom]; omega)]

/-! ## One coefficient -/

/-- What a coefficient of `w` means under a valuation, for its hint wire `h`, its exponent integer `x` and its output
wires `o 0, …, o 3`: bounds `Mldsa.Ntt`'s `wIn`; an integer `w` with `x` holding `w + q` and the output bits those of
`UseHint(h, w)`. -/
def WCoeffOk (val : Src → K) (h : Src) (x : ExpInt) (o : Nat → Src) : Prop :=
  x.lo = Mldsa.Ntt.wIn.1 ∧ x.hi = Mldsa.Ntt.wIn.2 ∧
    ∃ w : ℤ, (toE val x).Holds (w + Bits.q) ∧
      ∀ k < 4, bitB (val (o k)) = (Bits.bitsOf (Spec.Mldsa.Fips204.useHint (bitB (val h)) w).toNat 4).getD k false

/-- `int_from_bits`' weights in `wCoeff`: `Mldsa.Bits`'s `2γ2 · 2^k ‖ 2^k`. -/
theorem wWeights_toList :
    (((Array.range 4).map fun k => (2 * gammaTwo : Int) * 2 ^ k) ++ Gb.binaryWeights 19).toList =
      Bits.pow2Weights (2 * 261888) 4 ++ Bits.pow2Weights 1 19 := by
  rw [Array.toList_append, binaryWeights_toList]
  congr 1
  simp [Bits.pow2Weights, gammaTwo, Spec.Mldsa.Fips204.gamma2, Spec.Mldsa.Fips204.q]

/-- **The ripple loop of `wCoeff`**: on four wires `r1b`, the increment and decrement wires it writes read, under every
valuation satisfying the rows, `Mldsa.Bits`'s `incG` and `decG` of the wires' values. -/
theorem spec_ripple (r1b : Array Src) (hr1s : r1b.size = 4) (g : Gb) :
    GSpecAt (forIn [0:4] (Src.one, Src.one, Array.replicate 4 Src.zero, Array.replicate 4 Src.zero)
      fun k (st : Src × Src × Array Src × Array Src) => do
        let rk := r1b.getD k .zero
        let x1 ← Gb.xor rk st.1
        let c ← Gb.mul rk st.1
        let x2 ← Gb.xor rk st.2.1
        let b ← Gb.andn rk st.2.1
        pure (ForInStep.yield (c, b, st.2.2.1.set! k x1, st.2.2.2.set! k x2))) g
      fun st g' => st.2.2.1.size = 4 ∧ st.2.2.2.size = 4 ∧ ForcedR g' fun val => ∀ j < 4,
        val (st.2.2.1.getD j .zero) = (Bits.incG (r1b.toList.map val)).getD j 0 ∧
          val (st.2.2.2.getD j .zero) = (Bits.decG (r1b.toList.map val)).getD j 0 := by
  let Irip : Nat → Src × Src × Array Src × Array Src → Gb → Prop := fun k st g' =>
    st.2.2.1.size = 4 ∧ st.2.2.2.size = 4 ∧ ForcedR g' fun val =>
      (Bits.incFrom (val st.1) ((r1b.toList.map val).drop k)).1 = (Bits.incG (r1b.toList.map val)).drop k ∧
      (Bits.decFrom (val st.2.1) ((r1b.toList.map val).drop k)).1 = (Bits.decG (r1b.toList.map val)).drop k ∧
      ∀ j < k, val (st.2.2.1.getD j .zero) = (Bits.incG (r1b.toList.map val)).getD j 0 ∧
        val (st.2.2.2.getD j .zero) = (Bits.decG (r1b.toList.map val)).getD j 0
  refine (GSpecAt.forIn_range 0 4 _ _ Irip g ?_ ?_).mono fun st g' _ _ ⟨hi, hd, hrip⟩ =>
    ⟨hi, hd, fun val hv => (hrip val hv).2.2⟩
  · refine ⟨by simp, by simp, fun val hv => ?_⟩
    simp only [List.drop_zero, hv.one]
    exact ⟨rfl, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  rintro k _ hk ⟨carry, borrow, inc, dec⟩ g' _ ⟨hsi, hsd, hI⟩
  have hsi' : inc.size = 4 := hsi
  have hsd' : dec.size = 4 := hsd
  refine (spec_xor _ _ g').bind fun x1 ga hea _ hx1 => ?_
  refine (spec_mul _ _ ga).bind fun c' gb heb _ hc' => ?_
  refine (spec_xor _ _ gb).bind fun x2 gc hec _ hx2 => ?_
  refine (spec_andn _ _ gc).bind fun b' gd hed _ hb' =>
    GSpecAt.pure ⟨_, rfl, by simp [hsi], by simp [hsd], fun val hv => ?_⟩
  have hvc := hv.of_ext hed
  have hvb := hvc.of_ext hec
  have hva := hvb.of_ext heb
  have hv' := hva.of_ext hea
  obtain ⟨hi1, hd1, hj⟩ := hI val hv'
  have hk' : k < (r1b.toList.map val).length := by simp [hr1s]; omega
  have hrk : (r1b.toList.map val)[k] = val (r1b.getD k .zero) := by
    simp [Array.getD_eq_getD_getElem?, show k < r1b.size by omega]
  obtain ⟨hi2, hi3⟩ := incFrom_step hk' hi1
  obtain ⟨hd2, hd3⟩ := decFrom_step hk' hd1
  refine ⟨?_, ?_, fun j hj' => ?_⟩
  · show (Bits.incFrom (val c') _).1 = _
    rw [hc' val hvb, ← hrk, ← Bits.andG_eq]
    exact hi2
  · show (Bits.decFrom (val b') _).1 = _
    rw [hb' val hv, ← hrk, ← Bits.andnG_eq]
    exact hd2
  · show val ((inc.set! k x1).getD j .zero) = _ ∧ val ((dec.set! k x2).getD j .zero) = _
    rw [getD_set! inc j x1 .zero (by omega), getD_set! dec j x2 .zero (by omega)]
    split_ifs with hjk
    · subst hjk
      rw [hi3, hd3, hx1 val hva, hx2 val hvc, Bits.xorG_eq, Bits.xorG_eq, hrk]
      exact ⟨rfl, rfl⟩
    · exact hj j (by omega)

/-- **The output loop of `wCoeff`**: its four wires read, under every valuation satisfying the rows,
`mux(h, r1_k, mux(positive, dec_k, inc_k))` of the wires' values. -/
theorem spec_useHintOut (h pos : Src) (r1b inc dec : Array Src) (g : Gb) :
    GSpecAt (forIn [0:4] (#[] : Array Src) fun k out => do
        let moved ← Gb.mux pos (dec.getD k .zero) (inc.getD k .zero)
        let o ← Gb.mux h (r1b.getD k .zero) moved
        pure (ForInStep.yield (out.push o))) g
      fun out g' => out.size = 4 ∧ ForcedR g' fun val => ∀ j < 4, val (out.getD j .zero) =
        Bits.muxG (val h) (val (r1b.getD j .zero))
          (Bits.muxG (val pos) (val (dec.getD j .zero)) (val (inc.getD j .zero))) := by
  let Iout : Nat → Array Src → Gb → Prop := fun k out g' => out.size = k ∧ ForcedR g' fun val => ∀ j < k,
    val (out.getD j .zero) =
      Bits.muxG (val h) (val (r1b.getD j .zero)) (Bits.muxG (val pos) (val (dec.getD j .zero)) (val (inc.getD j .zero)))
  refine GSpecAt.forIn_range 0 4 #[] _ Iout g ⟨rfl, fun _ _ j hj => absurd hj (Nat.not_lt_zero j)⟩ ?_
  intro k _ _ out g' _ ⟨hos, hO⟩
  refine (spec_mux _ _ _ g').bind fun mv ga hea _ hmv => (spec_mux _ _ _ ga).bind fun o gb heb _ ho =>
    GSpecAt.pure ⟨_, rfl, by simp [hos], fun val hv => ?_⟩
  intro j hj
  have hva := hv.of_ext heb
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
  · rw [getD_push_lt _ _ _ (by omega)]
    exact hO val (hva.of_ext hea) j hj
  · rw [← hos, getD_push_size, ho val hv, hmv val hva, Bits.muxG_eq, Bits.muxG_eq, hos]

/-- **One coefficient of `w`** (its hint wire `h` a bit under the rows): four output wires, bits under the rows, and
`WCoeffOk` under every valuation satisfying the final state. -/
theorem spec_wCoeff (h : Src) (g : Gb) (hh : ForcedR g fun val => val h * val h = val h) :
    GSpecAt (Gb.wCoeff h) g fun r g' =>
      r.2.size = 4 ∧ AllBits g' r.2 ∧ Forced g' fun val => WCoeffOk val h r.1 fun k => r.2.getD k .zero := by
  unfold Gb.wCoeff
  refine (spec_bits 4 g).bind fun r1b g1 he1 _ ⟨hr1s, hr1b⟩ => ?_
  refine (spec_bits 19 g1).bind fun eb g2 he2 _ ⟨hes, heb⟩ => ?_
  refine (spec_gtConst eb _ g2).bind fun over g3 he3 _ hover => ?_
  refine (spec_assertEq over .zero g3).bind fun _ g4 he4 _ hoverz => ?_
  refine (spec_any eb g4).bind fun eN g5 he5 _ heN => ?_
  refine (spec_any r1b g5).bind fun rN g6 he6 _ hrN => ?_
  refine (spec_andn eN rN g6).bind fun bad g7 he7 _ hbad => ?_
  refine (spec_assertEq bad .zero g7).bind fun _ g8 he8 _ hbadz => ?_
  refine (spec_intFromBits (r1b ++ eb) _ _ g8).bind fun wx g9 he9 _ ⟨hwx, _⟩ => ?_
  refine (spec_gtConst eb gammaTwo g9).bind fun pos g10 he10 _ hpos => ?_
  have E10 : Ext g1 g10 :=
    he2.trans (he3.trans (he4.trans (he5.trans (he6.trans (he7.trans (he8.trans (he9.trans he10)))))))
  refine (spec_ripple r1b hr1s g10).bind fun ⟨carry, borrow, inc, dec⟩ g11 he11 _ ⟨hincs, hdecs, hrip⟩ => ?_
  refine (spec_useHintOut h pos r1b inc dec g11).bind fun out g12 he12 _ ⟨houts, hout'⟩ => ?_
  have hout : ForcedR g12 fun val => ∀ j < 4, val (out.getD j .zero) =
      Bits.muxG (val h) ((r1b.toList.map val).getD j 0) (Bits.muxG (val pos) ((Bits.decG (r1b.toList.map val)).getD j 0)
        ((Bits.incG (r1b.toList.map val)).getD j 0)) := by
    intro val hv j hj
    obtain ⟨hinc, hdec⟩ := hrip val (hv.of_ext he12) j hj
    rw [hout' val hv j hj, getD_map_val hv.zero, hinc, hdec]
  refine GSpecAt.pure ⟨houts, ?_, ?_⟩
  · intro val hv x hx
    obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hx
    have hv10 : RSat val g10 := (hv.of_ext he12).of_ext he11
    have hRl : (r1b.toList.map val).length = 4 := by simp [hr1s]
    have hpb : val pos * val pos = val pos := by
      rw [hpos val hv10]
      exact gtConstG_bit (AllBits.mapR (heb.of_ext (he3.trans (he4.trans (he5.trans (he6.trans (he7.trans
        (he8.trans (he9.trans he10)))))))) hv10)
        (by simp [hes, gammaTwo, Spec.Mldsa.Fips204.gamma2, Spec.Mldsa.Fips204.q])
    have hos : out.size = 4 := houts
    have hj4 : j < 4 := by rw [← hos]; exact hj
    have hxj : out[j] = out.getD j .zero := by simp [Array.getD_eq_getD_getElem?, hj]
    rw [hxj, hout val hv j hj4, ← useHintBitsG_getD _ _ hRl hj4]
    exact useHintBitsG_bit (hh val (hv10.of_ext (he1.trans E10))) hpb (AllBits.mapR (hr1b.of_ext E10) hv10) j
  · intro val hv
    have hv11 := hv.of_ext he12
    have hv10 := hv11.of_ext he11
    have hv9 := hv10.of_ext he10
    have hv8 := hv9.of_ext he9
    have hv7 := hv8.of_ext he8
    have hv6 := hv7.of_ext he7
    have hv5 := hv6.of_ext he6
    have hv4 := hv5.of_ext he5
    have hv3 := hv4.of_ext he4
    have hv2 := hv3.of_ext he3
    have hv1 := hv2.of_ext he2
    have hv0 := hv1.of_ext he1
    have hRb := AllBits.mapR hr1b hv1.toRSat
    have hEb := AllBits.mapR heb hv2.toRSat
    have hover' : Bits.gtConstG (eb.toList.map val) 523776 = 0 := by
      rw [show (523776 : Nat) = 2 * gammaTwo by decide, ← hover val hv3.toRSat, hoverz val hv4, hv.zero]
    have hbad' : Bits.andnG (Bits.anyG (eb.toList.map val)) (Bits.anyG (r1b.toList.map val)) = 0 := by
      rw [Bits.andnG_eq, ← heN val hv5.toRSat, ← hrN val hv6.toRSat, ← hbad val hv7.toRSat, hbadz val hv8,
        hv.zero]
    obtain ⟨hb, r1, e, hhE, hR, hE, hfun⟩ := Bits.w_section (val h) (r1b.toList.map val) (eb.toList.map val)
      (fun x hx => by
        rcases List.mem_cons.1 hx with rfl | hx
        · exact hh val hv0.toRSat
        · exact (List.mem_append.1 hx).elim (hRb x) (hEb x))
      (by simp [hr1s]) (by simp [hes]) hover' hbad'
    have hRl : (r1b.toList.map val).length = 4 := by simp [hr1s]
    -- the integer `w` and its exponent integer
    let S := Bits.weightedSum (Bits.pow2Weights (2 * 261888) 4 ++ Bits.pow2Weights 1 19) (r1 ++ e)
    obtain ⟨_, hUse⟩ := hfun (S + (Bits.q - Bits.gamma2) - Bits.q) (by
      unfold Int.ModEq
      simp only [Bits.q_val, Bits.gamma2_val]
      omega)
    have hRE : (r1b ++ eb).toList.map val = (r1 ++ e).map Bits.bitF := by
      rw [Array.toList_append, List.map_append, hR, hE, List.map_append]
    have hbRE : ∀ y ∈ (r1b ++ eb).toList.map val, y * y = y := by
      rw [Array.toList_append, List.map_append]
      exact fun y hy => (List.mem_append.1 hy).elim (hRb y) (hEb y)
    have hwx' : toE val wx = _ := hwx val hv9
    have hH := Mldsa.Exp.ExpInt.holds_fromBits ((qMod : Int) - gammaTwo)
      (bitPairs_bits (ws := ((Array.range 4).map fun k => (2 * gammaTwo : Int) * 2 ^ k) ++ Gb.binaryWeights 19)
        hbRE)
    rw [← hwx', bitsValue_bitPairs hRE, wWeights_toList] at hH
    obtain ⟨hlo, hhi⟩ := fromBits_bounds (val := val) (bs := r1b ++ eb)
      (ws := ((Array.range 4).map fun k => (2 * gammaTwo : Int) * 2 ^ k) ++ Gb.binaryWeights 19)
      ((qMod : Int) - gammaTwo) (by simp [hr1s, hes, Gb.binaryWeights]) (by
        rw [wWeights_toList]
        simp only [Bits.pow2Weights, List.mem_append, List.mem_map, List.mem_range]
        rintro w (⟨a, -, rfl⟩ | ⟨a, -, rfl⟩)
        · exact mul_pos (by norm_num) (pow_pos (by norm_num) a)
        · exact mul_pos (by norm_num) (pow_pos (by norm_num) a))
    rw [← hwx'] at hlo hhi
    rw [wWeights_toList] at hhi
    have hsumW : (Bits.pow2Weights (2 * 261888) 4 ++ Bits.pow2Weights 1 19).sum =
        15 * (2 * 261888) + (2 ^ 19 - 1) := by
      simp [Bits.pow2Weights, List.range_succ]
    refine ⟨hlo.trans (by decide), hhi.trans (by rw [hsumW]; decide), S + (Bits.q - Bits.gamma2) - Bits.q, ?_,
      fun k hk => ?_⟩
    · have hval : (qMod : Int) - gammaTwo + S = S + (Bits.q - Bits.gamma2) - Bits.q + Bits.q := by
        have : ((qMod : Int) - gammaTwo) = Bits.q - Bits.gamma2 := by decide
        rw [this]
        ring
      rw [← hval]
      exact hH
    · rw [hout val hv.toRSat k hk, ← useHintBitsG_getD _ _ hRl hk, hpos val hv10.toRSat,
        show gammaTwo = 261888 by decide, hUse, show (0 : K) = Bits.bitF false from rfl, List.getD_map,
        bitB_bitF, hhE, bitB_bitF]

/-! ## Rows and the section -/

/-- `WCoeffOk` reads the output wires below `4` only. -/
theorem WCoeffOk.congr {val : Src → K} {h : Src} {x : ExpInt} {o o' : Nat → Src} (hw : WCoeffOk val h x o)
    (ho : ∀ k < 4, o k = o' k) : WCoeffOk val h x o' := by
  obtain ⟨hlo, hhi, w, hH, hb⟩ := hw
  exact ⟨hlo, hhi, w, hH, fun k hk => by rw [← ho k hk]; exact hb k hk⟩

/-- `++`, read in its left part. -/
theorem getD_append_left {α : Type} (a b : Array α) {p : Nat} (hp : p < a.size) (d : α) :
    (a ++ b).getD p d = a.getD p d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_left hp]

/-- `++`, read in its right part. -/
theorem getD_append_right {α : Type} (a b : Array α) (k : Nat) (d : α) :
    (a ++ b).getD (a.size + k) d = b.getD k d := by
  simp [Array.getD_eq_getD_getElem?, Array.getElem?_append_right]

/-- The hint wire of coefficient `(i, n)`. -/
abbrev hAt (hBits : Array (Array Src)) (i n : Nat) : Src := (hBits.getD i #[]).getD n .zero

/-- One row of `w`: `256` coefficients, their output wires appended to `w1`. -/
def wRow (hBits : Array (Array Src)) (i : Nat) (w1 : Array Src) : GbM (Array Src × Array ExpInt) :=
  forIn [0:nCoeffs] (w1, (#[] : Array ExpInt)) fun n s => do
    let (w, out) ← Gb.wCoeff ((hBits.getD i #[]).getD n .zero)
    pure (.yield (s.1 ++ out, s.2.push w))

/-- `run`'s `w` is `8` rows of `wRow`. -/
theorem wInts_eq (hBits : Array (Array Src)) : Gb.wInts hBits =
    (forIn [0:kRows] ((#[] : Array (Array ExpInt)), (#[] : Array Src)) fun i s => do
      let r ← wRow hBits i s.2
      pure (.yield (s.1.push r.2, r.1))) >>= fun s => pure (s.1, s.2) := rfl

/-- **One row of `w`** (the hint wires bits, `w1` bit wires): `1024` output wires appended to `w1`, bits, and `256`
exponent integers, coefficient `n` meaning `WCoeffOk` with its output wires at `|w1| + 4n + k`. -/
theorem spec_wRow (hBits : Array (Array Src)) (i : Nat) (w1 : Array Src) (g : Gb) (hh : HintBits g hBits)
    (hb : AllBits g w1) :
    GSpecAt (wRow hBits i w1) g fun r g' =>
      r.1.size = w1.size + 1024 ∧ r.2.size = 256 ∧ w1.toList <+: r.1.toList ∧ AllBits g' r.1 ∧
      ∀ n < 256, Forced g' fun val =>
        WCoeffOk val (hAt hBits i n) (r.2.getD n default) fun k => r.1.getD (w1.size + 4 * n + k) .zero := by
  unfold wRow
  let I : Nat → Array Src × Array ExpInt → Gb → Prop := fun n st g' =>
    st.1.size = w1.size + 4 * n ∧ st.2.size = n ∧ w1.toList <+: st.1.toList ∧ AllBits g' st.1 ∧
      ∀ m < n, Forced g' fun val =>
        WCoeffOk val (hAt hBits i m) (st.2.getD m default) fun k => st.1.getD (w1.size + 4 * m + k) .zero
  refine (GSpecAt.forIn_range 0 nCoeffs (w1, #[]) _ I g ⟨rfl, rfl, List.prefix_refl _, hb,
    fun m hm => absurd hm (Nat.not_lt_zero m)⟩ ?_).mono fun r g' _ _ ⟨h1, h2, h3, h4, h5⟩ =>
      ⟨h1, h2, h3, h4, h5⟩
  rintro n _ hn ⟨w1', poly⟩ g' he' ⟨hs1, hs2, hpre, hab, hok⟩
  have hs1' : w1'.size = w1.size + 4 * n := hs1
  have hs2' : poly.size = n := hs2
  refine (spec_wCoeff _ g' fun val hv => (hh.of_ext he') val hv i n).bind
    fun ⟨wx, out⟩ g'' he'' _ ⟨hos, hob, hwok⟩ => GSpecAt.pure ⟨_, rfl, ?_, ?_, ?_, ?_, fun m hm => ?_⟩
  · show (w1' ++ out).size = _
    rw [Array.size_append, hs1', hos]
    ring
  · show (poly.push wx).size = _
    rw [Array.size_push, hs2']
  · show w1.toList <+: (w1' ++ out).toList
    rw [Array.toList_append]
    exact hpre.trans (List.prefix_append _ _)
  · intro val hv x hx
    rcases Array.mem_append.1 hx with hx | hx
    · exact (hab.of_ext he'') val hv x hx
    · exact hob val hv x hx
  · intro val hv
    show WCoeffOk val _ ((poly.push wx).getD m default) fun k => (w1' ++ out).getD (w1.size + 4 * m + k) .zero
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · rw [getD_push_lt _ _ _ (by omega)]
      exact (hok m hm val (hv.of_ext he'')).congr fun k hk => (getD_append_left _ _ (by omega) _).symm
    · have hpush : (poly.push wx).getD m default = wx := by rw [← hs2']; exact getD_push_size _ _ _
      rw [hpush]
      refine (hwok val hv).congr fun k _ => ?_
      rw [← hs1', getD_append_right]

/-- **The section "w: decompose, UseHint"** (the hint wires bits): `8 × 256` exponent integers with bounds
`Mldsa.Ntt.wIn` and `8192` output wires, bits; under every valuation satisfying the final state, polynomials `w` whose
coefficients plus `q` the exponent integers hold (so `≡ w (mod q)`), and output wires spelling `w1Encode (w1Of h w)`
for the hint `h` the hint wires spell: bit `p` as `Mldsa.Fips.bitOf_w1Encode_w1Of'` reads it, and as bytes. -/
theorem spec_wInts (hBits : Array (Array Src)) (g : Gb) (hh : HintBits g hBits) :
    GSpecAt (Gb.wInts hBits) g fun r g' =>
      r.1.size = 8 ∧ (∀ i < 8, (r.1.getD i #[]).size = 256) ∧ r.2.size = 8192 ∧ AllBits g' r.2 ∧
      Forced g' fun val =>
        (∀ i < 8, ∀ n < 256, ((r.1.getD i #[]).getD n default).lo = Mldsa.Ntt.wIn.1 ∧
          ((r.1.getD i #[]).getD n default).hi = Mldsa.Ntt.wIn.2) ∧
        ∃ w : Vector Spec.Mldsa.Fips204.Poly 8,
          (∀ (i : Fin 8) (n : Fin 256), (toE val ((r.1.getD i #[]).getD n default)).Holds (w[i][n] + Bits.q)) ∧
          (∀ p < 8192, bitB (val (r.2.getD p .zero)) =
            Spec.bitOf (Spec.Mldsa.Fips204.w1Encode (Spec.Mldsa.Fips204.w1Of (hintOf val hBits) w)) p) ∧
          wireBytes val r.2 = Spec.Mldsa.Fips204.w1Encode (Spec.Mldsa.Fips204.w1Of (hintOf val hBits) w) := by
  rw [wInts_eq]
  let I : Nat → Array (Array ExpInt) × Array Src → Gb → Prop := fun i st g' =>
    st.1.size = i ∧ st.2.size = 1024 * i ∧ AllBits g' st.2 ∧
      ∀ i' < i, (st.1.getD i' #[]).size = 256 ∧ ∀ n < 256, Forced g' fun val =>
        WCoeffOk val (hAt hBits i' n) ((st.1.getD i' #[]).getD n default)
          fun k => st.2.getD (4 * (256 * i' + n) + k) .zero
  refine (GSpecAt.forIn_range 0 kRows (#[], #[]) _ I g ⟨rfl, rfl, fun _ _ x hx => absurd hx (by simp),
    fun i hi => absurd hi (Nat.not_lt_zero i)⟩ ?_).bind fun ⟨wInt, w1⟩ g' _ _ ⟨hs1, hs2, hab, hok⟩ =>
      GSpecAt.pure ⟨hs1, fun i hi => (hok i hi).1, hs2, hab, fun val hv => ?_⟩
  · rintro i _ hi ⟨wInt, w1⟩ g' he' ⟨hs1, hs2, hab, hok⟩
    have hs1' : wInt.size = i := hs1
    have hs2' : w1.size = 1024 * i := hs2
    refine (spec_wRow hBits i w1 g' (hh.of_ext he') hab).bind
      fun ⟨w1n, poly⟩ g'' he'' _ ⟨hn1, hn2, hpre, habn, hokn⟩ =>
        GSpecAt.pure ⟨_, rfl, ?_, ?_, habn, fun i' hi' => ?_⟩
    · show (wInt.push poly).size = _
      rw [Array.size_push, hs1']
    · show w1n.size = _
      rw [hn1, hs2']
      ring
    · show ((wInt.push poly).getD i' #[]).size = 256 ∧ ∀ n < 256, Forced g'' fun val =>
        WCoeffOk val _ (((wInt.push poly).getD i' #[]).getD n default) fun k => w1n.getD (4 * (256 * i' + n) + k) .zero
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hi' | rfl
      · rw [getD_push_lt _ _ _ (by omega)]
        refine ⟨(hok i' hi').1, fun n hn val hv => ((hok i' hi').2 n hn val (hv.of_ext he'')).congr fun k hk => ?_⟩
        exact (getD_of_prefix hpre (by omega) _).symm
      · have hpush : (wInt.push poly).getD i' #[] = poly := by rw [← hs1']; exact getD_push_size _ _ _
        rw [hpush]
        refine ⟨hn2, fun n hn val hv => (hokn n hn val hv).congr fun k _ => ?_⟩
        rw [hs2']
        congr 1
        ring
  · have hs1' : wInt.size = 8 := hs1
    have hs2' : w1.size = 8192 := hs2
    have hok' : ∀ i < 8, ∀ n < 256, WCoeffOk val (hAt hBits i n) ((wInt.getD i #[]).getD n default)
        fun k => w1.getD (4 * (256 * i + n) + k) .zero := fun i hi n hn => (hok i hi).2 n hn val hv
    obtain ⟨w, hw⟩ := exists_vector (m := 8)
      (P := fun i n x => (toE val ((wInt.getD i #[]).getD n default)).Holds (x + Bits.q) ∧
        ∀ k < 4, bitB (val (w1.getD (4 * (256 * i + n) + k) .zero)) =
          (Bits.bitsOf (Spec.Mldsa.Fips204.useHint (bitB (val (hAt hBits i n))) x).toNat 4).getD k false)
      fun i hi n hn => (hok' i hi n hn).2.2
    have hbits : ∀ p < 8192, bitB (val (w1.getD p .zero)) =
        Spec.bitOf (Spec.Mldsa.Fips204.w1Encode (Spec.Mldsa.Fips204.w1Of (hintOf val hBits) w)) p := by
      intro p hp
      rw [Mldsa.Fips.bitOf_w1Encode_w1Of' _ _ (by omega)]
      have e := (hw ⟨p / 1024, by omega⟩ ⟨p % 1024 / 4, by omega⟩).2 (p % 4) (by omega)
      simp only [Fin.getElem_fin] at e
      rw [show 4 * (256 * (p / 1024) + p % 1024 / 4) + p % 4 = p by omega] at e
      rw [e, hintOf_getElem val hBits _ _ (by omega) (by omega)]
    refine ⟨fun i hi n hn => ⟨(hok' i hi n hn).1, (hok' i hi n hn).2.1⟩, w, fun i n => (hw i n).1, hbits, ?_⟩
    refine bytes_ext (by rw [wireBytes_length, Mldsa.Fips.w1Encode_length, hs2']) fun p hp => ?_
    rw [wireBytes_length, hs2'] at hp
    rw [bitOf_wireBytes val w1 (by rw [hs2']; omega)]
    exact hbits p (by omega)

end Mldsa.Run

end
