module

public import LeanPCS.Spec.Field

open LeanPCS

namespace Test.Fast

open Spec.Field

@[expose] public section

/-- A word's eight bytes pushed, little-endian. -/
@[inline] def pushWord (b : ByteArray) (x : UInt64) : ByteArray :=
  (((((((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8).push
    (x >>> 32).toUInt8).push (x >>> 40).toUInt8).push (x >>> 48).toUInt8).push (x >>> 56).toUInt8

/-- The word of eight little-endian bytes. -/
@[inline] def wordOf8 (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 + b1.toUInt64 * 0x100 + b2.toUInt64 * 0x10000 + b3.toUInt64 * 0x1000000 +
    b4.toUInt64 * 0x100000000 + b5.toUInt64 * 0x10000000000 + b6.toUInt64 * 0x1000000000000 +
    b7.toUInt64 * 0x100000000000000

theorem wordOf8_bytes (x : UInt64) :
    wordOf8 x.toUInt8 (x >>> 8).toUInt8 (x >>> 16).toUInt8 (x >>> 24).toUInt8 (x >>> 32).toUInt8
      (x >>> 40).toUInt8 (x >>> 48).toUInt8 (x >>> 56).toUInt8 = x := by
  apply UInt64.toNat_inj.mp
  have hx := x.toNat_lt
  simp only [wordOf8, UInt64.toNat_add, UInt64.toNat_mul, UInt8.toNat_toUInt64, UInt64.toNat_toUInt8,
    UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  simp only [UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow]
  omega

/-- The word at `8 i`; `0` past the end. -/
@[inline] def wordAt (b : ByteArray) (i : Nat) : UInt64 :=
  if h : 8 * i + 8 ≤ b.size then
    wordOf8 b[8 * i] b[8 * i + 1] b[8 * i + 2] b[8 * i + 3] b[8 * i + 4] b[8 * i + 5] b[8 * i + 6] b[8 * i + 7]
  else 0

theorem size_pushWord (b : ByteArray) (x : UInt64) : (pushWord b x).size = b.size + 8 := by
  simp only [pushWord, ByteArray.size_push]

/-- The eight bytes of a word, little-endian. -/
def bytesOf (x : UInt64) : List UInt8 :=
  [x.toUInt8, (x >>> 8).toUInt8, (x >>> 16).toUInt8, (x >>> 24).toUInt8, (x >>> 32).toUInt8, (x >>> 40).toUInt8,
    (x >>> 48).toUInt8, (x >>> 56).toUInt8]

theorem toList_pushWord (b : ByteArray) (x : UInt64) :
    (pushWord b x).data.toList = b.data.toList ++ bytesOf x := by
  simp [pushWord, bytesOf]

theorem getElem_pushWord_lt (b : ByteArray) (x : UInt64) (j : Nat) (h : j < b.size) :
    (pushWord b x)[j]'(by rw [size_pushWord]; omega) = b[j] := by
  simp only [ByteArray.getElem_eq_getElem_data]
  rw [← Array.getElem_toList, ← Array.getElem_toList]
  simp only [toList_pushWord]
  rw [List.getElem_append_left]

theorem getElem_pushWord_add (b : ByteArray) (x : UInt64) (k : Nat) (hk : k < 8) :
    (pushWord b x)[b.size + k]'(by rw [size_pushWord]; omega) = (bytesOf x)[k]'(by simp [bytesOf]; omega) := by
  simp only [ByteArray.getElem_eq_getElem_data]
  rw [← Array.getElem_toList]
  simp only [toList_pushWord]
  rw [List.getElem_append_right (by simp)]
  simp

theorem wordAt_of_le (b : ByteArray) (i : Nat) (h : 8 * i + 8 ≤ b.size) :
    wordAt b i = wordOf8 b[8 * i] b[8 * i + 1] b[8 * i + 2] b[8 * i + 3] b[8 * i + 4] b[8 * i + 5] b[8 * i + 6]
      b[8 * i + 7] := by
  simp only [wordAt, h, dite_true]

theorem wordAt_of_lt (b : ByteArray) (i : Nat) (h : b.size < 8 * i + 8) : wordAt b i = 0 := by
  simp only [wordAt, show ¬ 8 * i + 8 ≤ b.size by omega, dite_false]

theorem wordAt_pushWord (b : ByteArray) (x : UInt64) (n i : Nat) (hb : b.size = 8 * n) :
    wordAt (pushWord b x) i = if i < n then wordAt b i else if i = n then x else 0 := by
  have hs := size_pushWord b x
  by_cases hi : i < n
  · rw [wordAt_of_le _ _ (by omega), wordAt_of_le _ _ (by omega)]
    simp (disch := omega) only [getElem_pushWord_lt, hi, ite_true]
  · simp only [hi, ite_false]
    by_cases hin : i = n
    · subst hin
      rw [wordAt_of_le _ _ (by omega)]
      simp only [ite_true]
      have e : ∀ k (hk : k < 8), (pushWord b x)[8 * i + k]'(by omega) = (bytesOf x)[k]'(by simp [bytesOf]; omega) :=
        fun k hk ↦ by simp only [← hb]; exact getElem_pushWord_add b x k hk
      have e0 : (pushWord b x)[8 * i]'(by omega) = x.toUInt8 := by simpa [bytesOf] using e 0 (by omega)
      simp only [e0, e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega),
        e 7 (by omega), bytesOf, List.getElem_cons_succ, List.getElem_cons_zero]
      exact wordOf8_bytes x
    · rw [wordAt_of_lt _ _ (by omega)]
      simp only [hin, ite_false]

theorem getElem_append_shift (a b : ByteArray) (j : Nat) (h : a.size ≤ j) (h' : j < (a ++ b).size) :
    (a ++ b)[j] = b[j - a.size]'(by rw [ByteArray.size_append] at h'; omega) :=
  ByteArray.getElem_append_right h

theorem wordAt_append (a b : ByteArray) (n i : Nat) (ha : a.size = 8 * n) :
    wordAt (a ++ b) i = if i < n then wordAt a i else wordAt b (i - n) := by
  have hs : (a ++ b).size = a.size + b.size := ByteArray.size_append
  by_cases hi : i < n
  · rw [wordAt_of_le _ _ (by omega), wordAt_of_le _ _ (by omega)]
    simp (disch := omega) only [ByteArray.getElem_append_left, hi, ite_true]
  · simp only [hi, ite_false]
    by_cases hb : 8 * (i - n) + 8 ≤ b.size
    · rw [wordAt_of_le _ _ (by omega), wordAt_of_le _ _ hb]
      simp (disch := omega) only [getElem_append_shift]
      simp only [ha, show 8 * i - 8 * n = 8 * (i - n) by omega, show 8 * i + 1 - 8 * n = 8 * (i - n) + 1 by omega,
        show 8 * i + 2 - 8 * n = 8 * (i - n) + 2 by omega, show 8 * i + 3 - 8 * n = 8 * (i - n) + 3 by omega,
        show 8 * i + 4 - 8 * n = 8 * (i - n) + 4 by omega, show 8 * i + 5 - 8 * n = 8 * (i - n) + 5 by omega,
        show 8 * i + 6 - 8 * n = 8 * (i - n) + 6 by omega, show 8 * i + 7 - 8 * n = 8 * (i - n) + 7 by omega]
    · rw [wordAt_of_lt _ _ (by omega), wordAt_of_lt _ _ (by omega)]

/-! ## Filling -/

/-- `acc` with the words `f lo, …, f (hi − 1)` pushed. -/
@[specialize] def fillW (f : Nat → UInt64) (hi lo : Nat) (acc : ByteArray) : ByteArray :=
  if lo < hi then fillW f hi (lo + 1) (pushWord acc (f lo)) else acc
termination_by hi - lo

theorem size_fillW (f : Nat → UInt64) (hi : Nat) :
    ∀ d lo (acc : ByteArray), hi - lo = d → (fillW f hi lo acc).size = acc.size + 8 * (hi - lo)
  | 0, lo, acc, hd => by rw [fillW]; simp only [show ¬lo < hi by omega, ite_false]; omega
  | d + 1, lo, acc, hd => by
    rw [fillW]
    simp only [show lo < hi by omega, ite_true]
    rw [size_fillW f hi d (lo + 1) _ (by omega), size_pushWord]
    omega

theorem wordAt_fillW (f : Nat → UInt64) (hi : Nat) :
    ∀ d lo (acc : ByteArray) n i, hi - lo = d → acc.size = 8 * n →
      wordAt (fillW f hi lo acc) i =
        if i < n then wordAt acc i else if i < n + (hi - lo) then f (lo + (i - n)) else 0
  | 0, lo, acc, n, i, hd, ha => by
    rw [fillW]
    simp only [show ¬lo < hi by omega, ite_false, show hi - lo = 0 by omega, Nat.add_zero]
    by_cases hi : i < n
    · simp only [hi, ite_true]
    · simp only [hi, ite_false]; exact wordAt_of_lt _ _ (by omega)
  | d + 1, lo, acc, n, i, hd, ha => by
    rw [fillW]
    simp only [show lo < hi by omega, ite_true]
    rw [wordAt_fillW f hi d (lo + 1) _ (n + 1) i (by omega) (by rw [size_pushWord]; omega),
      wordAt_pushWord _ _ n i ha]
    by_cases h1 : i < n
    · simp only [h1, show i < n + 1 by omega, ite_true]
    · by_cases h2 : i = n
      · subst h2; simp only [Nat.lt_irrefl, ite_false, Nat.lt_succ_self, ite_true, Nat.sub_self, Nat.add_zero,
          show i < i + (hi - lo) by omega]
      · simp only [h1, h2, ite_false, show ¬i < n + 1 by omega]
        by_cases h3 : i < n + 1 + (hi - (lo + 1))
        · simp only [h3, show i < n + (hi - lo) by omega, ite_true]; congr 1; omega
        · simp only [h3, show ¬i < n + (hi - lo) by omega, ite_false]

/-- The chunks' size, `2^chunkWordsLog n`: about 256 chunks, at least `2^10` words each. -/
def chunkWordsLog (n : Nat) : Nat := max 10 (Nat.log2 n - 8)

/-- The words `f 0, …, f (n − 1)`, packed: below `2^12` in place, else a task a chunk of `2^chunkWordsLog n`, the
chunks appended. -/
@[specialize] def ofFnW (n : Nat) (f : Nat → UInt64) : ByteArray :=
  if n < 2 ^ 12 then fillW f n 0 (ByteArray.emptyWithCapacity (8 * n))
  else
    let c := 2 ^ chunkWordsLog n
    let tasks := (List.range (n / c + 1)).map fun j ↦
      Task.spawn fun _ ↦ fillW f (min n (j * c + c)) (min n (j * c)) (ByteArray.emptyWithCapacity (8 * c))
    tasks.foldl (fun acc t ↦ acc ++ t.get) (ByteArray.emptyWithCapacity (8 * n))

theorem get_spawn' {α : Type} (f : Unit → α) (p : Task.Priority) : (Task.spawn f p).get = f () := rfl

theorem size_empty_cap (c : Nat) : (ByteArray.emptyWithCapacity c).size = 0 := rfl

theorem wordAt_empty_cap (c i : Nat) : wordAt (ByteArray.emptyWithCapacity c) i = 0 :=
  wordAt_of_lt _ _ (by rw [size_empty_cap]; omega)

theorem ofFnW_chunks (f : Nat → UInt64) (n c : Nat) (init : ByteArray) (hinit : init.size = 0) :
    ∀ J, ((List.range J).foldl (fun acc j ↦ acc ++
        fillW f (min n (j * c + c)) (min n (j * c)) (ByteArray.emptyWithCapacity (8 * c))) init).size =
          8 * min n (J * c) ∧
      ∀ i, wordAt ((List.range J).foldl (fun acc j ↦ acc ++
        fillW f (min n (j * c + c)) (min n (j * c)) (ByteArray.emptyWithCapacity (8 * c))) init) i =
          if i < min n (J * c) then f i else 0
  | 0 => by
    simp only [List.range_zero, List.foldl_nil, hinit, Nat.zero_mul, Nat.min_zero, Nat.mul_zero, true_and]
    intro i
    simp only [Nat.not_lt_zero, ite_false]
    exact wordAt_of_lt _ _ (by omega)
  | J + 1 => by
    obtain ⟨hs, hw⟩ := ofFnW_chunks f n c init hinit J
    simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hf := size_fillW f (min n (J * c + c)) _ (min n (J * c)) (ByteArray.emptyWithCapacity (8 * c)) rfl
    rw [size_empty_cap] at hf
    refine ⟨by rw [ByteArray.size_append, hs, hf]; simp only [Nat.add_mul, Nat.one_mul]; omega, fun i ↦ ?_⟩
    rw [wordAt_append _ _ _ i hs, hw,
      wordAt_fillW f _ _ _ _ 0 (i - min n (J * c)) rfl (size_empty_cap _)]
    simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero, Nat.add_mul, Nat.one_mul]
    by_cases h1 : i < min n (J * c)
    · simp only [h1, ite_true, show i < min n (J * c + c) by omega]
    · simp only [h1, ite_false]
      by_cases h2 : i < min n (J * c + c)
      · simp only [show i - min n (J * c) < min n (J * c + c) - min n (J * c) by omega, h2, ite_true]
        congr 1; omega
      · simp only [show ¬i - min n (J * c) < min n (J * c + c) - min n (J * c) by omega, h2, ite_false]

theorem wordAt_ofFnW (n : Nat) (f : Nat → UInt64) (i : Nat) : wordAt (ofFnW n f) i = if i < n then f i else 0 := by
  unfold ofFnW
  split
  · rw [wordAt_fillW f n _ 0 _ 0 i rfl (size_empty_cap _)]
    simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero]
  · simp only [List.foldl_map]
    have h := (ofFnW_chunks f n (2 ^ chunkWordsLog n) _ (size_empty_cap (8 * n))
      (n / 2 ^ chunkWordsLog n + 1)).2 i
    have hn : min n ((n / 2 ^ chunkWordsLog n + 1) * 2 ^ chunkWordsLog n) = n := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 ^ chunkWordsLog n) (Nat.two_pow_pos _)
      rw [Nat.add_mul, Nat.one_mul]; omega
    rw [hn] at h
    exact h

/-! ## `K` and `E` -/

/-- Word `i` of a packed table of `K`. -/
@[inline] def kAt (b : ByteArray) (i : Nat) : K := ⟨wordAt b i⟩

/-- Element `i` of a packed table of `E`, three words. -/
@[inline] def eAt (b : ByteArray) (i : Nat) : E := ⟨⟨wordAt b (3 * i)⟩, ⟨wordAt b (3 * i + 1)⟩, ⟨wordAt b (3 * i + 2)⟩⟩

/-- The `n` words `f 0, …, f (n − 1)` of `K`, packed. -/
@[inline] def ofFnK (n : Nat) (f : Nat → K) : ByteArray := ofFnW n fun i ↦ (f i).lane

theorem kAt_ofFnK (n : Nat) (f : Nat → K) (i : Nat) : kAt (ofFnK n f) i = if i < n then f i else 0 := by
  simp only [kAt, ofFnK, wordAt_ofFnW]
  split <;> rfl

/-- An array of `K`, packed. -/
@[inline] def packK (a : Array K) : ByteArray := ofFnK a.size fun i ↦ a.getD i 0

theorem kAt_packK (a : Array K) (i : Nat) : kAt (packK a) i = a.getD i 0 := by
  rw [packK, kAt_ofFnK]
  split
  · rfl
  · simp_all

/-- Lane `l` of an element's limbs, `l < 3`. -/
@[inline] def limbLane (x : E) (l : Nat) : UInt64 := if l = 0 then x.c0.lane else if l = 1 then x.c1.lane else x.c2.lane

/-- `acc` with the elements `f lo, …, f (hi − 1)` pushed, three words each. -/
@[specialize] def fillE (f : Nat → E) (hi lo : Nat) (acc : ByteArray) : ByteArray :=
  if lo < hi then
    let x := f lo
    fillE f hi (lo + 1) (pushWord (pushWord (pushWord acc x.c0.lane) x.c1.lane) x.c2.lane)
  else acc
termination_by hi - lo

theorem fillE_eq (f : Nat → E) (hi : Nat) :
    ∀ d lo (acc : ByteArray), hi - lo = d →
      fillE f hi lo acc = fillW (fun j ↦ limbLane (f (j / 3)) (j % 3)) (3 * hi) (3 * lo) acc
  | 0, lo, acc, hd => by
    rw [fillE, fillW]
    simp only [show ¬lo < hi by omega, show ¬3 * lo < 3 * hi by omega, ite_false]
  | d + 1, lo, acc, hd => by
    rw [fillE, fillW]
    simp only [show lo < hi by omega, show 3 * lo < 3 * hi by omega, ite_true]
    rw [fillW]
    simp only [show 3 * lo + 1 < 3 * hi by omega, ite_true]
    rw [fillW]
    simp only [show 3 * lo + 1 + 1 < 3 * hi by omega, ite_true]
    rw [fillE_eq f hi d (lo + 1) _ (by omega)]
    simp only [limbLane, show 3 * lo + 1 + 1 + 1 = 3 * (lo + 1) by omega, Nat.mul_div_cancel_left _ (by omega : 0 < 3),
      Nat.mul_mod_right, show (3 * lo + 1) / 3 = lo by omega, show (3 * lo + 1) % 3 = 1 by omega,
      show (3 * lo + 1 + 1) / 3 = lo by omega, show (3 * lo + 1 + 1) % 3 = 2 by omega]
    rfl

/-- The `n` elements `f 0, …, f (n − 1)` of `E`, packed (`ofFnW`'s chunks). -/
@[specialize] def ofFnE (n : Nat) (f : Nat → E) : ByteArray :=
  if n < 2 ^ 12 then fillE f n 0 (ByteArray.emptyWithCapacity (24 * n))
  else
    let c := 2 ^ chunkWordsLog n
    let tasks := (List.range (n / c + 1)).map fun j ↦
      Task.spawn fun _ ↦ fillE f (min n (j * c + c)) (min n (j * c)) (ByteArray.emptyWithCapacity (24 * c))
    tasks.foldl (fun acc t ↦ acc ++ t.get) (ByteArray.emptyWithCapacity (24 * n))

theorem wordAt_ofFnE (n : Nat) (f : Nat → E) (i : Nat) :
    wordAt (ofFnE n f) i = if i < 3 * n then limbLane (f (i / 3)) (i % 3) else 0 := by
  unfold ofFnE
  split
  · rw [fillE_eq f n _ 0 _ rfl, wordAt_fillW _ _ _ _ _ 0 i rfl (size_empty_cap _)]
    simp only [Nat.not_lt_zero, ite_false, Nat.zero_add, Nat.sub_zero, Nat.mul_zero]
  · simp only [List.foldl_map, get_spawn']
    have e : ∀ j, fillE f (min n (j * 2 ^ chunkWordsLog n + 2 ^ chunkWordsLog n)) (min n (j * 2 ^ chunkWordsLog n))
        (ByteArray.emptyWithCapacity (24 * 2 ^ chunkWordsLog n)) =
        fillW (fun j ↦ limbLane (f (j / 3)) (j % 3))
          (min (3 * n) (j * (3 * 2 ^ chunkWordsLog n) + 3 * 2 ^ chunkWordsLog n))
          (min (3 * n) (j * (3 * 2 ^ chunkWordsLog n)))
          (ByteArray.emptyWithCapacity (8 * (3 * 2 ^ chunkWordsLog n))) := by
      intro j
      rw [fillE_eq f _ _ _ _ rfl]
      have : j * (3 * 2 ^ chunkWordsLog n) = 3 * (j * 2 ^ chunkWordsLog n) := Nat.mul_left_comm _ _ _
      congr 1 <;> omega
    simp only [e]
    have h := (ofFnW_chunks (fun j ↦ limbLane (f (j / 3)) (j % 3)) (3 * n) (3 * 2 ^ chunkWordsLog n) _
      (size_empty_cap (24 * n)) (n / 2 ^ chunkWordsLog n + 1)).2 i
    have hn : min (3 * n) ((n / 2 ^ chunkWordsLog n + 1) * (3 * 2 ^ chunkWordsLog n)) = 3 * n := by
      have := Nat.lt_div_mul_add (a := n) (b := 2 ^ chunkWordsLog n) (Nat.two_pow_pos _)
      rw [Nat.add_mul, Nat.one_mul]
      have : n / 2 ^ chunkWordsLog n * (3 * 2 ^ chunkWordsLog n) = 3 *
          (n / 2 ^ chunkWordsLog n * 2 ^ chunkWordsLog n) := by
        rw [Nat.mul_left_comm]
      omega
    rw [hn] at h
    exact h

theorem eAt_ofFnE (n : Nat) (f : Nat → E) (i : Nat) : eAt (ofFnE n f) i = if i < n then f i else 0 := by
  simp only [eAt, wordAt_ofFnE]
  by_cases h : i < n
  · simp only [show 3 * i < 3 * n by omega, show 3 * i + 1 < 3 * n by omega, show 3 * i + 2 < 3 * n by omega, h,
      ite_true, limbLane, show 3 * i / 3 = i by omega, show (3 * i + 1) / 3 = i by omega,
      show (3 * i + 2) / 3 = i by omega, show 3 * i % 3 = 0 by omega, show (3 * i + 1) % 3 = 1 by omega,
      show (3 * i + 2) % 3 = 2 by omega]
    rfl
  · simp only [show ¬3 * i < 3 * n by omega, show ¬3 * i + 1 < 3 * n by omega, show ¬3 * i + 2 < 3 * n by omega, h,
      ite_false]
    rfl

/-- An array of `E`, packed. -/
@[inline] def packE (a : Array E) : ByteArray := ofFnE a.size fun i ↦ a.getD i 0

theorem eAt_packE (a : Array E) (i : Nat) : eAt (packE a) i = a.getD i 0 := by
  rw [packE, eAt_ofFnE]
  split
  · rfl
  · simp_all

end

end Test.Fast
