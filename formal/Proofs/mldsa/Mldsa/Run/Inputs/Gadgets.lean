-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Shake
public import Mldsa.Link.Exp
public import Mldsa.Bits.Sections
public import Mldsa.Fips.Lists
public import Spec.Mldsa.Circuit.Verify

/-!
# The input sections' common pieces: `gt_const`, `any`, and wires read as bits and bytes

What the specifications of the circuit's input sections (`Mldsa.Run.Inputs.*`) share, on `Mldsa.Link`'s builder
semantics (`Mldsa.Link`: `GSpecAt`, `Forced`, `ForcedR`):

- `spec_gtConst`, `spec_any`: the gadgets `gt_const` and `any` read, under every valuation satisfying the rows,
  `Mldsa.Bits`'s expressions `Mldsa.Bits.gtConstG` and `Mldsa.Bits.anyG` of their inputs' values (so `Mldsa.Bits`'s
  meanings on bits apply);
- `spec_forIn_push`: a loop pushing one result of a gadget a step;
- `bitB`: a wire's value read as a bit; `wireBytes val ws`: the bytes the wires `ws` spell (eight a byte, low bit first,
  FIPS 204's BitsToBytes of their bits), `bitOf_wireBytes`; `msgForcedR_wireBytes`: bit wires are a message of their
  bytes in `Mldsa.Link`'s sense (`Mldsa.Link.MsgForcedR`), what `Mldsa.Link`'s SHAKE256 specification takes;
  `bytes_ext`: byte strings with the same bits are equal;
- `hintOf`: the hint (`Spec.Mldsa.Fips204.Hint`) the hint wires spell; `exists_vector`: per-coefficient witnesses
  gathered into polynomials;
- `bitsValue_zip_bitF`, `bitsValue_bitPairs`: `Mldsa.Exp`'s integer of bits (`Mldsa.Exp.ExpInt.bitsValue`) is
  `Mldsa.Bits`'s `weightedSum`; `fromBits_bounds`: `int_from_bits`' bounds with positive weights.
-/

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## Lists -/

/-- Entry `k` of a three-way `zipWith`, below the three lengths. -/
theorem getD_zipWith3 {α β γ δ : Type} (f : α → β → γ → δ) (d : δ) (da : α) (db : β) (dc : γ) :
    ∀ (as : List α) (bs : List β) (cs : List γ) (k : Nat), k < as.length → k < bs.length → k < cs.length →
      (List.zipWith3 f as bs cs).getD k d = f (as.getD k da) (bs.getD k db) (cs.getD k dc)
  | [], _, _, _, h, _, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, [], _, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ :: _, [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, b :: bs, c :: cs, 0, _, _, _ => rfl
  | a :: as, b :: bs, c :: cs, k + 1, ha, hb, hc => by
    simp only [List.zipWith3, List.getD_cons_succ]
    exact getD_zipWith3 f d da db dc as bs cs k (by simpa using ha) (by simpa using hb) (by simpa using hc)

/-! ## `gt_const` and `any` -/

/-- **`gt_const(x, c)`** reads `Mldsa.Bits`'s `gtConstG` of the inputs' values, under every valuation satisfying the
rows. -/
theorem spec_gtConst (x : Array Src) (c : Nat) (g : Gb) :
    GSpecAt (Gb.gtConst x c) g fun o g' => ForcedR g' fun val => val o = Bits.gtConstG (x.toList.map val) c := by
  unfold Gb.gtConst
  refine (spec_require _ g).bind fun _ g1 _ _ _ => ?_
  let I : Nat → Src → Gb → Prop := fun k acc g' => ForcedR g' fun val =>
    Bits.gtConstFrom (val acc) ((x.toList.map val).drop k) (c >>> k) = Bits.gtConstG (x.toList.map val) c
  refine (GSpecAt.forIn_range 0 x.size Src.zero _ I g1 ?_ ?_).bind fun acc g2 _ _ hI => GSpecAt.pure ?_
  · intro val hv
    simp only [List.drop_zero, Nat.shiftRight_zero, hv.zero, Bits.gtConstG]
  · intro k _ hk acc g' _ hacc
    have hk' : ∀ val : Src → K, k < (x.toList.map val).length := fun val => by simpa using hk
    have hx : ∀ val : Src → K, (x.toList.map val)[k]'(hk' val) = val x[k] := fun val => by simp
    split
    · next hc =>
      refine (spec_mul _ _ g').bind fun o g'' he _ ho => GSpecAt.pure ⟨o, rfl, fun val hv => ?_⟩
      have h : _ = _ := hacc val (hv.of_ext he)
      have ho' : val o = val x[k] * val acc := ho val hv
      rw [List.drop_eq_getElem_cons (hk' val), Bits.gtConstFrom, ite_eq_left hc, ← Nat.shiftRight_succ,
        hx] at h
      show _ = _
      rw [← h, ho', Bits.andG_eq]
    · next hc =>
      refine (spec_or _ _ g').bind fun o g'' he _ ho => GSpecAt.pure ⟨o, rfl, fun val hv => ?_⟩
      have h : _ = _ := hacc val (hv.of_ext he)
      have ho' : val o = val x[k] + val acc + val x[k] * val acc := ho val hv
      rw [List.drop_eq_getElem_cons (hk' val), Bits.gtConstFrom, ite_eq_right hc, ← Nat.shiftRight_succ,
        hx] at h
      show _ = _
      rw [← h, ho', Bits.orG_eq]
  · intro val hv
    have h := hI val hv
    rwa [Nat.zero_add, Nat.sub_zero, List.drop_of_length_le (by simp), Bits.gtConstFrom] at h

/-- **`any(x)`** reads `Mldsa.Bits`'s `anyG` of the inputs' values, under every valuation satisfying the rows. -/
theorem spec_any (x : Array Src) (g : Gb) :
    GSpecAt (Gb.any x) g fun o g' => ForcedR g' fun val => val o = Bits.anyG (x.toList.map val) := by
  unfold Gb.any
  rw [← Array.foldlM_toList]
  have h := GSpecAt.foldlM_list x.toList (fun acc b => Gb.or acc b)
    (fun k s g' => ForcedR g' fun val => val s = ((x.toList.map val).take k).foldl Bits.orG 0) 0 .zero g
    (fun val hv => by simp only [List.take_zero, List.foldl_nil]; exact hv.zero)
    fun i hi s g' _ hs => (spec_or s _ g').mono fun o g'' he _ ho val hv => by
      show _ = _
      rw [ho val hv, hs val (hv.of_ext he), Nat.zero_add,
        foldl_take_succ _ _ _ (by simpa using hi), List.getElem_map, Bits.orG_eq]
  refine h.mono fun o g' _ _ ho val hv => ?_
  show _ = _
  rw [ho val hv, Nat.zero_add, ← List.length_map (f := val), List.take_length, Bits.anyG]

/-! ## Loops pushing a result a step -/

/-- **A loop pushing one result of `m` a step**, `n` steps from the empty array: `n` results, each satisfying `P`
(kept by extensions). -/
theorem spec_forIn_push {α : Type} [Inhabited α] (n : Nat) (m : GbM α) (P : α → Gb → Prop) (hP : Mono P)
    (hm : ∀ g, GSpecAt m g P) (g : Gb) :
    GSpecAt (forIn [0:n] (#[] : Array α) fun _ r => m >>= fun x => pure (ForInStep.yield (r.push x))) g
      fun out g' => out.size = n ∧ ∀ k < n, P (out.getD k default) g' := by
  have h := GSpecAt.forIn_range 0 n (#[] : Array α)
    (fun _ r => m >>= fun x => pure (ForInStep.yield (r.push x)))
    (fun k out g' => out.size = k ∧ ∀ j < k, P (out.getD j default) g') g ⟨rfl, fun j hj => absurd hj (by omega)⟩
    fun k _ _ out g' _ ⟨hs, hP'⟩ => (hm g').bind fun x g'' he _ hx =>
      GSpecAt.pure ⟨_, rfl, by simp [hs], fun j hj => ?_⟩
  · simpa using h
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · have h' := hP' j hj
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at h'
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_push_lt (by omega), Option.getD_some]
      exact hP _ _ _ he h'
    · rw [Array.getD_eq_getD_getElem?, ← hs, Array.getElem?_push_size, Option.getD_some]
      exact hx

/-! ## Wires as bits and bytes -/

/-- A wire's value read as a bit: `true` exactly at `1`. -/
def bitB (x : K) : Bool := decide (x = 1)

/-- `bitB` reads a bit back. -/
@[simp] theorem bitB_bitF (b : Bool) : bitB (Bits.bitF b : K) = b := by
  cases b <;> simp [bitB, Bits.bitF]

/-- A bit is `bitF` of its reading. -/
theorem bitF_bitB {x : K} (h : x * x = x) : Bits.bitF (bitB x) = x := by
  rcases Bits.isBit_of_mul_self h with h0 | h1
  · subst h0
    simp [bitB, Bits.bitF]
  · subst h1
    simp [bitB, Bits.bitF]

/-- The bytes the wires `ws` spell under `val`: BitsToBytes of their bits, eight a byte, low bit first. -/
def wireBytes (val : Src → K) (ws : Array Src) : Spec.Bytes :=
  Spec.Mldsa.Fips204.bitsToBytes (ws.toList.map fun x => bitB (val x))

/-- `8L` wires spell `L` bytes. -/
theorem wireBytes_length (val : Src → K) (ws : Array Src) : (wireBytes val ws).length = ws.size / 8 := by
  rw [wireBytes, Mldsa.Fips.length_bitsToBytes, List.length_map, Array.length_toList]

/-- **Bit `p` of the wires' bytes** is wire `p`'s bit. -/
theorem bitOf_wireBytes (val : Src → K) (ws : Array Src) {p : Nat} (hp : p < 8 * (ws.size / 8)) :
    Spec.bitOf (wireBytes val ws) p = bitB (val (ws.getD p .zero)) := by
  rw [wireBytes, Mldsa.Fips.bitOf_bitsToBytes _ (by simpa using hp)]
  have hp' : p < ws.size := by omega
  simp [Array.getD_eq_getD_getElem?, hp']

/-- **Bit wires are a message of their bytes** (`Mldsa.Link`'s `MsgForcedR`, what its SHAKE256 specification takes). -/
theorem msgForcedR_wireBytes {g : Gb} {ws : Array Src} {L : Nat} (hs : ws.size = 8 * L) (hb : AllBits g ws) :
    MsgForcedR g ws (fun val => wireBytes val ws) L := by
  refine ⟨hs, fun val => by rw [wireBytes_length, hs]; omega, fun p hp val hv => ?_⟩
  have hp' : p < ws.size := by omega
  show val _ = Mldsa.Bits.bitF (R := K) (Spec.bitOf (wireBytes val ws) p)
  rw [bitOf_wireBytes val ws (by rw [hs]; omega), bitF_bitB]
  have hmem : ws.getD p .zero ∈ ws := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp', Option.getD_some]
    exact Array.getElem_mem hp'
  exact hb val hv _ hmem

/-- Bit `j < 8` of byte `i` of a byte string. -/
theorem bitOf_byte (a : Spec.Bytes) (i j : Nat) (hj : j < 8) :
    Spec.bitOf a (8 * i + j) = (a.getD i 0).toNat.testBit j := by
  rw [Spec.bitOf, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

/-- **Byte strings of one length with the same bits are equal.** -/
theorem bytes_ext {a b : Spec.Bytes} (hl : a.length = b.length)
    (h : ∀ p < 8 * a.length, Spec.bitOf a p = Spec.bitOf b p) : a = b := by
  refine List.ext_getElem hl fun i h1 h2 => UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 8
  · have e := h (8 * i + j) (by omega)
    rw [bitOf_byte a i j hj, bitOf_byte b i j hj, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
    exact e
  · have hlt : ∀ u : UInt8, u.toNat < 2 ^ j := fun u =>
      lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _)]

/-! ## The hint the wires spell, and polynomials of per-coefficient witnesses -/

/-- The hint the hint wires spell: bit `(i, n)` is wire `n` of row `i`. -/
def hintOf (val : Src → K) (hBits : Array (Array Src)) : Spec.Mldsa.Fips204.Hint :=
  Vector.ofFn fun i : Fin 8 => Vector.ofFn fun n : Fin 256 => bitB (val ((hBits.getD i #[]).getD n .zero))

/-- Entry `(i, n)` of `hintOf`. -/
theorem hintOf_getElem (val : Src → K) (hBits : Array (Array Src)) (i n : Nat) (hi : i < 8) (hn : n < 256) :
    (hintOf val hBits)[i][n] = bitB (val ((hBits.getD i #[]).getD n .zero)) := by
  simp [hintOf]

/-- Per-coefficient witnesses gathered into `m` polynomials (choice). -/
theorem exists_vector {m : Nat} {P : Nat → Nat → Int → Prop} (h : ∀ i < m, ∀ n < 256, ∃ x, P i n x) :
    ∃ v : Vector Spec.Mldsa.Fips204.Poly m, ∀ (i : Fin m) (n : Fin 256), P i n v[i][n] := by
  refine ⟨Vector.ofFn fun i : Fin m => Vector.ofFn fun n : Fin 256 => Classical.choose (h i i.2 n n.2),
    fun i n => ?_⟩
  simp only [Fin.getElem_fin, Vector.getElem_ofFn]
  exact Classical.choose_spec (h i i.2 n n.2)

/-! ## Integers of bits -/

/-- **`Mldsa.Exp`'s integer of bit cells is `Mldsa.Bits`'s weighted sum** of their bits. -/
theorem bitsValue_zip_bitF : ∀ (bs : List Bool) (ws : List ℤ),
    Mldsa.Exp.ExpInt.bitsValue ((bs.map Bits.bitF).zip ws) = Bits.weightedSum ws bs
  | [], _ => by simp [Mldsa.Exp.ExpInt.bitsValue, Bits.weightedSum]
  | _ :: _, [] => by simp [Mldsa.Exp.ExpInt.bitsValue, Bits.weightedSum]
  | b :: bs, w :: ws => by
    have ih := bitsValue_zip_bitF bs ws
    simp only [Mldsa.Exp.ExpInt.bitsValue, List.map_cons, List.zip_cons_cons, List.sum_cons] at ih ⊢
    rw [ih, Bits.weightedSum]
    cases b <;> simp [Mldsa.Exp.ExpInt.bitVal, Bits.bitF]

/-- The binary weights are `Mldsa.Bits`'s `pow2Weights 1`. -/
theorem binaryWeights_toList (n : Nat) : (Gb.binaryWeights n).toList = Bits.pow2Weights 1 n := by
  simp [Gb.binaryWeights, Bits.pow2Weights]

/-- The pairs `int_from_bits` reads from bit cells `v.map bitF`: `Mldsa.Exp`'s integer is `Mldsa.Bits`'s weighted sum.
-/
theorem bitsValue_bitPairs {val : Src → K} {bs : Array Src} {ws : Array Int} {v : List Bool}
    (hv : bs.toList.map val = v.map Bits.bitF) :
    Mldsa.Exp.ExpInt.bitsValue (bitPairs val bs ws) = Bits.weightedSum ws.toList v := by
  rw [bitPairs, hv, bitsValue_zip_bitF]

/-- The bits of `int_from_bits`'s pairs are bits when its bit cells are. -/
theorem bitPairs_bits {val : Src → K} {bs : Array Src} {ws : Array Int}
    (hb : ∀ y ∈ bs.toList.map val, y * y = y) : ∀ p ∈ bitPairs val bs ws, p.1 * p.1 = p.1 :=
  fun p hp => hb p.1 (List.of_mem_zip hp).1

/-- `int_from_bits`'s bounds with positive weights: `[offset, offset + Σ weights]`. -/
theorem fromBits_bounds {val : Src → K} {bs : Array Src} {ws : Array Int} (offset : Int)
    (hl : bs.size = ws.size) (hpos : ∀ w ∈ ws.toList, 0 < w) :
    (Mldsa.Exp.ExpInt.fromBits offset (bitPairs val bs ws)).lo = offset ∧
      (Mldsa.Exp.ExpInt.fromBits offset (bitPairs val bs ws)).hi = offset + ws.toList.sum := by
  have hsnd : (bitPairs val bs ws).map Prod.snd = ws.toList :=
    List.map_snd_zip (by simp [hl])
  have h := Mldsa.Exp.ExpInt.foldl_bounds_pos (bitPairs val bs ws) (Mldsa.Exp.ExpInt.const offset)
    fun p hp => hpos p.2 (by rw [← hsnd]; exact List.mem_map_of_mem hp)
  rw [hsnd] at h
  exact h

end Mldsa.Run

end
