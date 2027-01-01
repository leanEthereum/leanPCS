-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Inputs.Gadgets

/-!
# The circuit's input section "h: weight"

`run`'s `h` (`Spec.Mldsa.Circuit.Gb.hWeight`): `8 × 256` free bits (the hint), their count (`int_from_bits` with
weights `1`) plus `7` free bits asserted equal to `ω = 75` as exponents, so mod `2^64 − 1`.

- `hWeight_eq`: the section as `hRows` (the bits) then the weight (by `rfl`);
- `hintOf_flatMap`: the hint the wires spell (`hintOf`), flattened, is the wires' bits in order;
- **`spec_hWeight`**: the hint wires are bits (`HintBits`, under every valuation satisfying the rows) and, under every
  valuation satisfying the final state, the hint they spell has at most `75` bits set, in `Mldsa.Fips`'s form (`hh` of
  `Mldsa.Fips.verifyMu_of_circuit`), by `Mldsa.Bits.h_section`.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- The hint's wires: `8` rows of `256` free bits. -/
def hRows : GbM (Array (Array Src)) := do
  let mut hBits := #[]
  for _ in [0:kRows] do
    hBits := hBits.push (← Gb.bits nCoeffs)
  return hBits

/-- `run`'s `h` is `hRows`, then the weight. -/
theorem hWeight_eq : Gb.hWeight = (do
    let hBits ← hRows
    let all := hBits.flatten
    let weight ← Gb.intFromBits all (Array.replicate all.size 1) 0
    let (room, _) ← Gb.intBits 7
    let total ← Gb.add weight room
    let om ← Gb.konst (gexp omega)
    Gb.assertEq total.cell om
    return hBits) := rfl

/-- **The hint wires are bits**, under every valuation satisfying the rows (out of range, `getD`'s `.zero`). -/
def HintBits (g : Gb) (hBits : Array (Array Src)) : Prop :=
  ForcedR g fun val => ∀ i n, val ((hBits.getD i #[]).getD n .zero) * val ((hBits.getD i #[]).getD n .zero) =
    val ((hBits.getD i #[]).getD n .zero)

/-- `HintBits` survives an extension. -/
theorem HintBits.of_ext {g g' : Gb} {hBits : Array (Array Src)} (h : Ext g g') (hb : HintBits g hBits) :
    HintBits g' hBits :=
  ForcedR.of_ext h hb

/-- A list of lists of one length `m`: its flattening has `m` a list. -/
theorem length_flatten_uniform {α : Type} {m : Nat} :
    ∀ L : List (List α), (∀ l ∈ L, l.length = m) → L.flatten.length = L.length * m
  | [], _ => by simp
  | l :: L, h => by
    rw [List.flatten_cons, List.length_append, h l List.mem_cons_self,
      length_flatten_uniform L fun l' hl' => h l' (List.mem_cons_of_mem _ hl'), List.length_cons]
    ring

/-- **The hint the wires spell, flattened**, is the wires' bits in order. -/
theorem hintOf_flatMap (val : Src → K) {hBits : Array (Array Src)} (hs : hBits.size = 8)
    (hr : ∀ i < 8, (hBits.getD i #[]).size = 256) :
    (hintOf val hBits).toList.flatMap Vector.toList = hBits.flatten.toList.map fun x => bitB (val x) := by
  rw [Array.toList_flatten, List.map_flatten, List.flatMap_def, List.map_map]
  congr 1
  refine List.ext_getElem (by simp [hintOf, hs]) fun i h1 h2 => ?_
  have hi : i < 8 := by simpa [hintOf] using h1
  have hr' : hBits[i].size = 256 := by
    have := hr i hi
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at this
  refine List.ext_getElem (by simp [hintOf, hr']) fun n h3 h4 => ?_
  have hn : n < 256 := by simpa [hintOf] using h3
  simp [hintOf, Array.getD_eq_getD_getElem?, hs, hr']

/-- Eight rows of `256` wires, bits under the rows, are `HintBits`; their flattening has `2048` wires. -/
theorem hintBits_of_rows {g : Gb} {hBits : Array (Array Src)} (hs8 : hBits.size = 8)
    (hrows' : ∀ i < 8, (hBits.getD i #[]).size = 256 ∧ AllBits g (hBits.getD i #[])) :
    HintBits g hBits ∧ (∀ row ∈ hBits, row.size = 256 ∧ AllBits g row) ∧ hBits.flatten.toList.length = 2048 := by
  have hrowmem : ∀ row ∈ hBits, row.size = 256 ∧ AllBits g row := by
    intro row hrow
    obtain ⟨i, hi, rfl⟩ := Array.mem_iff_getElem.1 hrow
    have h := hrows' i (by omega)
    rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some] at h
  refine ⟨?_, hrowmem, ?_⟩
  · intro val hv i n
    by_cases hi : i < 8
    · have hgi : hBits.getD i #[] = hBits[i]'(by omega) := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem, Option.getD_some]
      obtain ⟨hsz, hab⟩ := hrows' i hi
      rw [hgi] at hsz hab ⊢
      by_cases hn : n < 256
      · refine hab val hv _ ?_
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]
        exact Array.getElem_mem _
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none, hv.zero, mul_zero]
    · have hgi : hBits.getD i #[] = #[] := by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega), Option.getD_none]
      rw [hgi, Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by simp), Option.getD_none, hv.zero, mul_zero]
  · rw [Array.toList_flatten, length_flatten_uniform (m := 256) _ fun l hl => ?_]
    · simp [hs8]
    · obtain ⟨row, hrow, rfl⟩ := List.mem_map.1 hl
      simpa using (hrowmem row (Array.mem_toList_iff.1 hrow)).1

/-- **The section "h: weight"**: the hint wires (`8` rows of `256`) are bits, and under every valuation satisfying
the final state the hint they spell has at most `ω = 75` bits set. -/
theorem spec_hWeight : GSpec Gb.hWeight fun _ hBits g' =>
    hBits.size = 8 ∧ (∀ i < 8, (hBits.getD i #[]).size = 256) ∧ HintBits g' hBits ∧
    Forced g' fun val => ((hintOf val hBits).toList.flatMap Vector.toList).count true ≤ 75 := by
  intro g
  rw [hWeight_eq]
  refine (spec_forIn_push kRows (Gb.bits nCoeffs) (fun out g' => out.size = 256 ∧ AllBits g' out)
    (fun _ _ _ he h => ⟨h.1, h.2.of_ext he⟩) (spec_bits nCoeffs) g).bind
    fun hBits g1 _ _ ⟨hs, hrows⟩ => ?_
  have hs8 : hBits.size = 8 := hs
  have hrows' : ∀ i < 8, (hBits.getD i #[]).size = 256 ∧ AllBits g1 (hBits.getD i #[]) := hrows
  obtain ⟨hhb, hrowmem, hlen⟩ := hintBits_of_rows hs8 hrows'
  refine (spec_intFromBits hBits.flatten _ 0 g1).bind fun weight g2 he2 _ ⟨hw, _⟩ => ?_
  refine (spec_intBits 7 g2).bind fun ⟨room, rb⟩ g3 he3 _ ⟨hrs, hrb, hroom, _⟩ => ?_
  refine (spec_add weight room g3).bind fun total g4 he4 _ ⟨htot, _⟩ => ?_
  refine (spec_konst_gexp omega g4).bind fun om g5 he5 _ hom => ?_
  refine (spec_assertEq total.cell om g5).bind fun _ g6 he6 _ heq => GSpecAt.pure
    ⟨hs8, fun i hi => (hrows' i hi).1, hhb.of_ext (he2.trans (he3.trans (he4.trans (he5.trans he6)))),
      fun val hv => ?_⟩
  have hv5 := hv.of_ext he6
  have hv4 := hv5.of_ext he5
  have hv3 := hv4.of_ext he4
  have hv2 := hv3.of_ext he3
  have hv1 := hv2.of_ext he2
  have hbAll : ∀ y ∈ hBits.flatten.toList.map val, y * y = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    obtain ⟨row, hrow, hxr⟩ := Array.mem_flatten.1 (Array.mem_toList_iff.1 hx)
    exact (hrowmem row hrow).2 val hv1.toRSat x hxr
  have hrbAll : ∀ y ∈ rb.toList.map val, y * y = y := hrb.map hv3
  obtain ⟨hsL, d, hhc, hdc, himp⟩ := Bits.h_section (hBits.flatten.toList.map val) (rb.toList.map val)
    (fun x hx => (List.mem_append.1 hx).elim (hbAll x) (hrbAll x)) (by simp [hrs])
    (by rw [List.length_map, hlen]; decide)
  have hsLlen : hsL.length = hBits.flatten.size := by
    have := congrArg List.length hhc
    rw [List.length_map, List.length_map, Array.length_toList] at this
    exact this.symm
  have hdlen : d.length = 7 := by
    have := congrArg List.length hdc
    rw [List.length_map, List.length_map, Array.length_toList, hrs] at this
    exact this.symm
  -- the weight, the room and their sum
  have hW := Mldsa.Exp.ExpInt.holds_fromBits 0
    (bitPairs_bits (ws := Array.replicate hBits.flatten.size 1) hbAll)
  have hw' : toE val weight = _ := hw val hv2
  rw [← hw', bitsValue_bitPairs hhc, Array.toList_replicate, ← hsLlen] at hW
  have hD := Mldsa.Exp.ExpInt.holds_fromBits 0 (bs := Mldsa.Exp.ExpInt.binary 1 (d.map Bits.bitF))
    (fun p hp => by
      rw [← hdc] at hp
      exact hrbAll p.1 (List.of_mem_zip hp).1)
  have hbin : Mldsa.Exp.ExpInt.binary 1 (d.map Bits.bitF) = (d.map Bits.bitF).zip (Bits.pow2Weights 1 7) := by
    simp [Mldsa.Exp.ExpInt.binary, Mldsa.Exp.ExpInt.binWeights, Bits.pow2Weights, hdlen, Function.comp_def]
  have hroom' : toE val room = _ := hroom val hv3
  rw [hdc, Mldsa.Exp.ExpInt.reduceT] at hroom'
  rw [← hroom', hbin, bitsValue_zip_bitF] at hD
  have hT := hW.add hD
  have htot' : toE val total = _ := htot val hv4
  rw [← htot'] at hT
  have hcell : Mldsa.Exp.gz (0 + Bits.weightedSum (List.replicate hsL.length 1) hsL +
      (0 + Bits.weightedSum (Bits.pow2Weights 1 7) d)) = Mldsa.Exp.gz 75 := by
    rw [← hT.1]
    show val total.cell = _
    rw [heq val hv, hom val hv5]
    rfl
  rw [Mldsa.Exp.gz_eq_gz_iff, zero_add, zero_add] at hcell
  have hcount := himp (by
    have hN : ((Mldsa.Exp.N : ℕ) : ℤ) = 2 ^ 64 - 1 := by decide
    rwa [hN] at hcell)
  show _ ≤ 75
  rw [hintOf_flatMap val hs8 fun i hi => (hrows' i hi).1]
  have hmap : hBits.flatten.toList.map (fun x => bitB (val x)) = hsL := by
    have := congrArg (List.map bitB) hhc
    rw [List.map_map, List.map_map] at this
    simpa [Function.comp_def] using this
  rw [hmap]
  exact hcount

end Mldsa.Run

end
