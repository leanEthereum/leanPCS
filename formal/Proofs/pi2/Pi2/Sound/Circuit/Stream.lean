module

public import Pi2.Sound.Circuit.Check
public import Pi2.Circuit.Graph

/-!
# π2's witness holds π1's stream at its cells

On a witness satisfying the compiled circuit whose flow passes, each value the stream is read from carries the word at
its place (`Pi2.Circuit.Flow.val_holds`, where `streamOk` says the value sits there). So the stream the witness's
values spell (`Pi2.Circuit.streamOf`) is the one π2's extractor reads at the cells (`Spec.Pi2.pi1StreamOf` at
`cellsOf`) from the positions' words (`streamOf_eq`).
-/

@[expose] public section

namespace Pi2.Sound

open LeanVM.Parameters Spec.Pi2 Pi2.Circuit
open Spec.Pi2.Compile (noneV Trace)

variable {c : Layout.Circuit} {F : Flow} {tr : Trace} {w : Nat → K}

theorem placedOk_val (hok : F.ok c = true) (hw : Lay.Satisfied c w) {u : Nat} (h : placedOk c F u = true)
    {words : List K} (hwords : ∀ q < 2 ^ c.logN, words.getD q 0 = w q) :
    words.getD (placeOf F u) 0 = F.val c w u := by
  unfold placedOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨hlt, hcell⟩, hu⟩ := h
  rw [hwords _ hlt, F.val_holds c hok hw _ hlt (by rw [hcell]; exact hu), hcell]

theorem byteOf_congr {f g : Nat → Bool} (h : ∀ j < 8, f j = g j) : byteOf f = byteOfBits g := by
  unfold byteOf byteOfBits
  congr 1
  refine List.foldl_ext _ _ _ fun acc j hj ↦ ?_
  rw [h j (List.mem_range.mp hj)]

/-- **The stream the witness spells is the one read at the cells.** -/
theorem streamOf_eq (hok : F.ok c = true) (hw : Lay.Satisfied c w) (hs : streamOk c F tr = true) {words : List K}
    (hwords : ∀ q < 2 ^ c.logN, words.getD q 0 = w q) : streamOf c F tr w = pi1StreamOf (cellsOf F tr) words := by
  unfold streamOf pi1StreamOf cellsOf
  rw [List.map_map]
  refine List.map_congr_left fun i hi ↦ ?_
  have hsi := List.all_eq_true.mp hs i hi
  simp only [Function.comp_apply]
  unfold streamByte
  by_cases hh : tr.hashed.getD i false = true
  · simp only [hh, ↓reduceIte] at hsi ⊢
    unfold StreamCell.byte
    refine byteOf_congr fun j hj ↦ ?_
    have hpos : ((List.range 8).map fun j ↦ placeOf F (tr.bitSelf.getD (8 * i + j) 0)).getD j 0 =
        placeOf F (tr.bitSelf.getD (8 * i + j) 0) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some]
    rw [hpos, placedOk_val hok hw (List.all_eq_true.mp hsi j (List.mem_range.mpr hj)) hwords]
    rfl
  · simp only [hh, Bool.false_eq_true, ↓reduceIte] at hsi ⊢
    revert hsi
    generalize tr.nodes.getD ((freeOwner tr).getD i noneV) default = n
    cases n <;> intro hsi <;> dsimp only at hsi ⊢
    case input o len =>
      show _ = ((words.getD (placeOf F ((limbsOf tr ((freeOwner tr).getD i noneV)).getD (2 - (i - o) / 8) 0)) 0).lane >>>
        (8 * (7 - (i - o) % 8)).toUInt64).toUInt8
      rw [placedOk_val hok hw hsi hwords]
    all_goals rfl

end Pi2.Sound

/-- info: 'Pi2.Sound.streamOf_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.streamOf_eq

end
