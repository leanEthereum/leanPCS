module

public import Pi2.Sound.Circuit.PortLimbs
public import Base.Evm.Words

/-!
# π2's public scalars and the bytes they spell

The public scalars π2's verifier reads (`Spec.Pi2.statementWords` of the 32-byte public input, then each 40-byte
claim hash's five `hashLimbs`) are `K` words (`scalarsK`): eight bytes each, big-endian. Eight-byte words determine
their bytes (`bytes_eq_of_limbs`), so the statement port's limbs spell the public input (`statementBytes_eq`) and a
claim hash's limbs determine the hash.
-/

@[expose] public section

namespace Pi2.Sound

open LeanVM.Parameters Spec Spec.Pi2 Pi2.Circuit

/-! ## Bytes in eight-byte words -/

/-- Eight bytes at `8l` are the slice by `drop` and `take`. -/
theorem slice_eight (X : Bytes) (l : Nat) : slice X (8 * l) (8 * l + 8) = (X.drop (8 * l)).take 8 := by
  simp [slice]

/-- A slice of eight bytes within bounds has length `8`. -/
theorem slice_eight_length {X : Bytes} {l : Nat} (h : 8 * l + 8 ≤ X.length) : (slice X (8 * l) (8 * l + 8)).length = 8 := by
  rw [slice_eight, List.length_take, List.length_drop]
  omega

/-- **A word's eight bytes are its bytes**: `beK` is injective on eight bytes. -/
theorem beK_inj {s s' : Bytes} (h : s.length = 8) (h' : s'.length = 8) (e : beK s = beK s') : s = s' := by
  have e1 : (beK s).lane.toNat = (beK s').lane.toNat := by rw [e]
  unfold beK at e1
  rw [Base.Evm.lane_ofBits h, Base.Evm.lane_ofBits h'] at e1
  rw [← Base.Evm.beBytes_beNat h, ← Base.Evm.beBytes_beNat h', e1]

/-- A byte string of `8n` bytes is its `n` eight-byte words, concatenated. -/
theorem chunks_flatMap : ∀ (n : Nat) (X : Bytes), X.length = 8 * n →
    (List.range n).flatMap (fun l ↦ slice X (8 * l) (8 * l + 8)) = X
  | 0, X, h => by simp at h; simp [h]
  | n + 1, X, h => by
    have ih := chunks_flatMap n (X.drop 8) (by rw [List.length_drop, h]; omega)
    have e : ∀ l, slice X (8 * (l + 1)) (8 * (l + 1) + 8) = slice (X.drop 8) (8 * l) (8 * l + 8) := fun l ↦ by
      rw [slice_eight, slice_eight, List.drop_drop]
      congr 2
      omega
    calc (List.range (n + 1)).flatMap (fun l ↦ slice X (8 * l) (8 * l + 8))
        = slice X 0 8 ++ (List.range n).flatMap (fun l ↦ slice (X.drop 8) (8 * l) (8 * l + 8)) := by
          rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
          simp only [e]
      _ = X := by
          rw [ih]
          show (X.drop 0).take (8 - 0) ++ X.drop 8 = X
          simp

/-- **Byte strings of `8n` bytes with the same `n` words are equal.** -/
theorem bytes_eq_of_limbs (n : Nat) {X Y : Bytes} (hX : X.length = 8 * n) (hY : Y.length = 8 * n)
    (h : ∀ l < n, beK (slice X (8 * l) (8 * l + 8)) = beK (slice Y (8 * l) (8 * l + 8))) : X = Y := by
  rw [← chunks_flatMap n X hX, ← chunks_flatMap n Y hY]
  refine List.flatMap_congr fun l hl ↦ ?_
  have hl' := List.mem_range.mp hl
  exact beK_inj (slice_eight_length (by omega)) (slice_eight_length (by omega)) (h l hl')

/-! ## The public scalars -/

/-- **The public scalars as `K` words**: the public input's four, then each claim hash's five. -/
def scalarsK (P : Bytes) (hashes : List Bytes) : List K :=
  (List.range 4).map (fun k ↦ beK (slice P (8 * k) (8 * k + 8))) ++
    hashes.flatMap fun h ↦ (List.range 5).map fun k ↦ beK (slice h (8 * k) (8 * k + 8))

/-- The verifier's scalars are `scalarsK`'s words in `E`. -/
theorem scalars_eq (P : Bytes) (hashes : List Bytes) :
    statementWords P ++ hashes.flatMap hashLimbs = (scalarsK P hashes).map ofK := by
  unfold statementWords hashLimbs scalarsK
  simp [List.map_flatMap, Function.comp_def]

/-- Reading an array of `K` words mapped to `E` gives the word in `E`. -/
theorem at_map_ofK (l : List K) (k : Nat) : at! (l.map ofK).toArray k = kE (l.getD k 0) := by
  unfold at!
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map]
  cases h : l[k]? with
  | none => simp [List.getD_eq_getElem?_getD, h]; rfl
  | some x => simp [List.getD_eq_getElem?_getD, h]; rfl

/-- Entry `n i + l` of blocks of length `n` is entry `l` of block `i`. -/
theorem flatMap_getD_block {α β : Type} (f : α → List β) (n : Nat) (hf : ∀ a, (f a).length = n) (d : β) :
    ∀ (xs : List α) (i l : Nat) (hi : i < xs.length), l < n → (xs.flatMap f).getD (n * i + l) d = (f xs[i]).getD l d
  | [], _, _, hi, _ => absurd hi (by simp)
  | x :: xs, 0, l, _, hl => by
    rw [List.flatMap_cons, Nat.mul_zero, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_append_left
      (by rw [hf]; exact hl)]
    rfl
  | x :: xs, i + 1, l, hi, hl => by
    rw [List.flatMap_cons, List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hf]; nlinarith), hf,
      show n * (i + 1) + l - n = n * i + l by rw [Nat.mul_succ]; omega, ← List.getD_eq_getElem?_getD]
    exact flatMap_getD_block f n hf d xs i l (by simpa using hi) hl

/-- Scalar `k < 4` is word `k` of the public input. -/
theorem scalarsK_statement (P : Bytes) (hashes : List Bytes) {k : Nat} (hk : k < 4) :
    (scalarsK P hashes).getD k 0 = beK (slice P (8 * k) (8 * k + 8)) := by
  unfold scalarsK
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa using hk)]
  simp [hk]

/-- Scalar `4 + 5i + l` is limb `l` of claim hash `i`. -/
theorem scalarsK_hash (P : Bytes) {hashes : List Bytes} {i l : Nat} (hi : i < hashes.length) (hl : l < 5) :
    (scalarsK P hashes).getD (4 + 5 * i + l) 0 = beK (slice hashes[i] (8 * l) (8 * l + 8)) := by
  unfold scalarsK
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega), List.length_map, List.length_range,
    show 4 + 5 * i + l - 4 = 5 * i + l by omega, ← List.getD_eq_getElem?_getD,
    flatMap_getD_block _ 5 (fun _ ↦ by simp) 0 hashes i l hi hl]
  simp [hl]

/-! ## The statement port -/

/-- **The statement port's limbs spell the public input.** -/
theorem statementBytes_eq (c : Layout.Circuit) (w : Nat → K) {P : Bytes} (hP : P.length = 32)
    (h : ∀ l < 4, portLimb c w (portOf c .statement) l = beK (slice P (8 * l) (8 * l + 8))) :
    statementBytes c w = P := by
  unfold statementBytes
  conv_rhs => rw [← chunks_flatMap 4 P hP]
  refine List.flatMap_congr fun l hl ↦ ?_
  have hl' := List.mem_range.mp hl
  rw [h l hl']
  unfold beK
  rw [Base.Evm.lane_ofBits (slice_eight_length (by omega)), Base.Evm.beBytes_beNat (slice_eight_length (by omega))]

end Pi2.Sound

/-- info: 'Pi2.Sound.statementBytes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.statementBytes_eq

/-- info: 'Pi2.Sound.bytes_eq_of_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Sound.bytes_eq_of_limbs

end
