-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Fips.Lists
public import Mldsa.Fips.Shake
public import Spec.Mldsa.Fips204.SigEncode
public import Spec.Mldsa.Fips204.Verify

/-!
# sigDecode inverts sigEncode, and Verify_internal on bytes

FIPS 204's sigEncode (Algorithm 26, `Spec.Mldsa.Fips204.SigEncode`) and sigDecode (Algorithm 27):

- `bitUnpack_bitPack`: BitUnpack inverts BitPack on coefficients `w` with `0 ≤ b − w < 2^bitlen(a + b)`
  (`bytesToBits_bitsToBytes`, `bitsToInteger_integerToBits`);
- `hintBitUnpack_hintBitPack`: HintBitUnpack inverts HintBitPack on hints of at most `ω` ones: HintBitPack writes the
  increasing indices of each polynomial's ones, then zeros, then the running counts (`Holds`,
  `holds_hintBitPack`), and HintBitUnpack reads them back (`hintPolyUnpack_ones`, polynomial by polynomial);
- **`sigDecode_sigEncode`**, **`length_sigEncode`**: a signature with `λ/4` bytes of `c̃`, `z`'s coefficients in
  `[−γ1 + 1, γ1]` and at most `ω` ones in the hint is sigDecode of its `sigBytes`-byte encoding;
- **`verifyInternal_sigEncode`**: a signature `verifyMu` accepts on `μ = H(H(pk, 64) ‖ M′, 64)` for the key FIPS 204
  expands from `pk` (of `pkBytes` bytes), its `z` in that range, is encoded to bytes that ML-DSA.Verify_internal
  accepts on `pk`, `M′` (`verifyMu` itself gives the length of `c̃` and the hint's weight).
-/

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-! ## Loops over `List.range` -/

/-- An invariant of a left fold over `range n`, step by step. -/
theorem foldl_range_inv {σ : Type} (f : σ → Nat → σ) (I : Nat → σ → Prop) (init : σ) (h0 : I 0 init) :
    ∀ n, (∀ t < n, ∀ s, I t s → I (t + 1) (f s t)) → I n ((List.range n).foldl f init)
  | 0, _ => h0
  | n + 1, hstep => by
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact hstep n (by omega) _ (foldl_range_inv f I init h0 n fun t ht ↦ hstep t (by omega))

/-- A monadic fold over `range n` in `Option` whose every step succeeds, from `g t` to `g (t + 1)`. -/
theorem foldlM_range_some {σ : Type} (f : σ → Nat → Option σ) (g : Nat → σ) (init : σ) (h0 : g 0 = init) :
    ∀ n, (∀ t < n, f (g t) t = some (g (t + 1))) → (List.range n).foldlM f init = some (g n)
  | 0, _ => by rw [← h0]; rfl
  | n + 1, hf => by
    rw [List.range_succ, List.foldlM_append, foldlM_range_some f g init h0 n fun t ht ↦ hf t (by omega)]
    simp [hf n (by omega)]

/-! ## Bits -/

/-- `IntegerToBits(x, c)`'s bit `j`: `x`'s bit `j` below `c`, `false` past it. -/
theorem getD_integerToBits (x c j : Nat) :
    (integerToBits x c).getD j false = if j < c then x.testBit j else false := by
  unfold integerToBits
  split
  · next hj => rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
  · next hj => rw [List.getD_eq_default _ _ (by simp; omega)]

/-- **BitsToInteger inverts IntegerToBits** below `2^c`. -/
theorem bitsToInteger_integerToBits {x c : Nat} (hx : x < 2 ^ c) : bitsToInteger (integerToBits x c) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [testBit_bitsToInteger, getD_integerToBits]
  split
  · rfl
  · next hj =>
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))).symm

/-- **BytesToBits inverts BitsToBytes** on whole bytes. -/
theorem bytesToBits_bitsToBytes {y : List Bool} (hy : y.length % 8 = 0) : bytesToBits (bitsToBytes y) = y := by
  have hlen : (bytesToBits (bitsToBytes y)).length = y.length := by
    rw [bytesToBits, length_flatMap_uniform _ 8 (fun _ ↦ length_integerToBits _ _), length_bitsToBytes]
    omega
  apply List.ext_getElem hlen
  intro t h1 h2
  have e := getD_bytesToBits (bitsToBytes y) t
  rw [bitOf_bitsToBytes y (by omega), List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
  exact e

/-- **Piece `i` of a concatenation of pieces of length `m`**, cut out by `drop (m · i)` and `take m`. -/
theorem take_drop_flatMap_uniform {α β : Type} (f : α → List β) (m : Nat) (hf : ∀ x, (f x).length = m)
    (l : List α) {i : Nat} (hi : i < l.length) : ((l.flatMap f).drop (m * i)).take m = f l[i] := by
  apply List.ext_getElem?
  intro r
  rw [List.getElem?_take, List.getElem?_drop]
  split
  · next hr => rw [getElem?_flatMap_uniform f m hf l i r hr, List.getElem?_eq_getElem hi, Option.bind_some]
  · next hr => rw [List.getElem?_eq_none (by rw [hf]; omega)]

/-- `bitsAt` of a list's array: `c` bits from `c · i`. -/
theorem bitsAt_toArray (y : List Bool) (c i : Nat) : bitsAt y.toArray c i = (y.drop (c * i)).take c := by
  simp [bitsAt, Nat.mul_comm]

/-- **BitUnpack inverts BitPack** on coefficients `w` with `0 ≤ b − w < 2^bitlen(a + b)`. -/
theorem bitUnpack_bitPack (w : Poly) (a b : Nat)
    (hw : ∀ n : Fin 256, 0 ≤ (b : Int) - w[n] ∧ (b : Int) - w[n] < 2 ^ bitlen (a + b)) :
    bitUnpack (bitPack w a b) a b = w := by
  have hbits : bytesToBits (bitPack w a b) =
      w.toList.flatMap fun wi ↦ integerToBits ((b : Int) - wi).toNat (bitlen (a + b)) := by
    unfold bitPack
    apply bytesToBits_bitsToBytes
    rw [length_flatMap_uniform _ (bitlen (a + b)) (fun _ ↦ length_integerToBits _ _), Vector.length_toList]
    omega
  apply Vector.ext
  intro n hn
  simp only [bitUnpack, Vector.getElem_ofFn]
  rw [hbits, bitsAt_toArray,
    take_drop_flatMap_uniform _ (bitlen (a + b)) (fun _ ↦ length_integerToBits _ _) _ (by simpa using hn),
    Vector.getElem_toList]
  have h := hw ⟨n, hn⟩
  simp only [Fin.getElem_fin] at h
  have hc : ((2 ^ bitlen (a + b) : Nat) : Int) = (2 : Int) ^ bitlen (a + b) := by push_cast; rfl
  rw [bitsToInteger_integerToBits (by omega)]
  omega

/-- `bitlen(γ1 − 1 + γ1) = 20`. -/
theorem bitlen_z : bitlen (gamma1 - 1 + gamma1) = 20 := by decide

/-- BitPack at `γ1 − 1, γ1` makes `640` bytes. -/
theorem length_bitPack_z (w : Poly) : (bitPack w (gamma1 - 1) gamma1).length = 640 := by
  rw [bitPack, length_bitsToBytes, length_flatMap_uniform _ _ (fun _ ↦ length_integerToBits _ _),
    Vector.length_toList, bitlen_z]

/-! ## The hint -/

/-- A byte of a list with one entry set. -/
theorem byteAt_set (y : Spec.Bytes) {i : Nat} (x : UInt8) (hi : i < y.length) (p : Nat) :
    byteAt (y.set i x) p = if i = p then x.toNat else byteAt y p := by
  unfold byteAt
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  split
  · rfl
  · rfl

/-- A natural number's byte, below `256`. -/
theorem toNat_toUInt8 {n : Nat} (hn : n < 256) : n.toUInt8.toNat = n := by
  have hu : n.toUInt8.toNat = n % 256 := by simp
  rw [hu, Nat.mod_eq_of_lt hn]

/-- An entry of a list with one more entry at its end. -/
theorem getD_append_singleton (P : List Nat) (j p : Nat) :
    (P ++ [j]).getD p 0 = if p = P.length then j else P.getD p 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge p P.length with hp | hp
  · rw [List.getElem?_append_left hp, ite_eq_right (by omega)]
  · rw [List.getElem?_append_right hp, List.getElem?_eq_none (l := P) hp]
    split
    · next e => simp [e]
    · next e => rw [List.getElem?_eq_none (by simp; omega)]

/-- The coefficients `j` with `r[j] = true`, increasing: what HintBitPack writes for one polynomial. -/
def ones (r : Vector Bool 256) : List Nat := (List.range 256).filter fun j ↦ r[j]!

/-- The indices HintBitPack writes for the first `t` polynomials of `h`. -/
def hintIdx (h : Hint) (t : Nat) : List Nat := (List.range t).flatMap fun i ↦ ones h[i]!

/-- `hintIdx` of `t + m` polynomials: of the first `t`, then of the next `m`. -/
theorem hintIdx_add (h : Hint) (t m : Nat) :
    hintIdx h (t + m) = hintIdx h t ++ (List.range m).flatMap fun i ↦ ones h[t + i]! := by
  rw [hintIdx, List.range_add, List.flatMap_append, List.flatMap_map]
  rfl

/-- `hintIdx` of `t + 1` polynomials. -/
theorem hintIdx_succ (h : Hint) (t : Nat) : hintIdx h (t + 1) = hintIdx h t ++ ones h[t]! := by
  rw [hintIdx_add]
  simp

/-- `hintIdx` grows with the polynomials. -/
theorem length_hintIdx_le (h : Hint) {t u : Nat} (htu : t ≤ u) : (hintIdx h t).length ≤ (hintIdx h u).length := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htu
  rw [hintIdx_add, List.length_append]
  omega

/-- **`y` holds the indices `P` and the counts `C`**: `ω + k` bytes, byte `p < ω` is `P[p]` (`0` past `P`), byte
`ω + i` is `C[i]` (`0` past `C`). -/
def Holds (y : Spec.Bytes) (P C : List Nat) : Prop :=
  y.length = omega + k ∧ ∀ p < omega + k, byteAt y p = if p < omega then P.getD p 0 else C.getD (p - omega) 0

/-- `ω + k` zero bytes hold no index and no count. -/
theorem holds_zero : Holds (List.replicate (omega + k) 0) [] [] :=
  ⟨List.length_replicate .., fun p _ ↦ by simp [byteAt]⟩

/-- Writing index `j` at `y[|P|]`. -/
theorem holds_push {y : Spec.Bytes} {P C : List Nat} (h : Holds y P C) {j : Nat} (hj : j < 256)
    (hP : P.length < omega) : Holds (y.set P.length j.toUInt8) (P ++ [j]) C := by
  refine ⟨by rw [List.length_set, h.1], fun p hp ↦ ?_⟩
  rw [byteAt_set _ _ (by rw [h.1]; omega), h.2 p hp, toNat_toUInt8 hj, getD_append_singleton]
  by_cases e : P.length = p
  · subst e
    simp [hP]
  · rw [ite_eq_right e, ite_eq_right (show ¬ p = P.length from fun h' ↦ e h'.symm)]

/-- Writing count `x` at `y[ω + |C|]`. -/
theorem holds_count {y : Spec.Bytes} {P C : List Nat} (h : Holds y P C) {x : Nat} (hx : x < 256)
    (hC : C.length < k) : Holds (y.set (omega + C.length) x.toUInt8) P (C ++ [x]) := by
  refine ⟨by rw [List.length_set, h.1], fun p hp ↦ ?_⟩
  rw [byteAt_set _ _ (by rw [h.1]; omega), h.2 p hp, toNat_toUInt8 hx, getD_append_singleton]
  by_cases e : omega + C.length = p
  · subst e
    simp
  · rw [ite_eq_right e]
    split
    · rfl
    · rw [ite_eq_right (by omega)]

/-- HintBitPack's inner step (steps 4–7), on the pair `(y, Index)`. -/
def packStep (r : Vector Bool 256) (s : Spec.Bytes × Nat) (j : Nat) : Spec.Bytes × Nat :=
  if r[j]! then (s.1.set s.2 j.toUInt8, s.2 + 1) else s

/-- HintBitPack's inner loop over one polynomial. -/
def packPoly (r : Vector Bool 256) (s : Spec.Bytes × Nat) : Spec.Bytes × Nat := (List.range 256).foldl (packStep r) s

/-- HintBitPack's outer step for `h[i]` (steps 3–9). -/
def packRow (h : Hint) (s : Spec.Bytes × Nat) (i : Nat) : Spec.Bytes × Nat :=
  ((packPoly h[i]! s).1.set (omega + i) (packPoly h[i]! s).2.toUInt8, (packPoly h[i]! s).2)

/-- Left folds of pointwise equal steps. -/
theorem foldl_congr_fun {α β : Type} {f g : α → β → α} (H : ∀ a b, f a b = g a b) (a : α) (l : List β) :
    l.foldl f a = l.foldl g a := by
  rw [show f = g from funext fun a ↦ funext fun b ↦ H a b]

/-- HintBitPack as the loops above. -/
theorem hintBitPack_eq (h : Hint) :
    hintBitPack h = ((List.range k).foldl (packRow h) (List.replicate (omega + k) 0, 0)).1 := by
  delta hintBitPack
  apply congrArg Prod.fst
  refine foldl_congr_fun (fun s i ↦ ?_) _ _
  obtain ⟨y, index⟩ := s
  dsimp only
  rw [foldl_congr_fun (g := packStep h[i]!) fun x j ↦ ?_]
  · unfold packRow packPoly
    generalize List.foldl (packStep h[i]!) (y, index) (List.range 256) = r
    obtain ⟨a, b⟩ := r
    rfl
  · obtain ⟨a, b⟩ := x
    rfl

/-- **HintBitPack makes `ω + k` bytes.** -/
theorem length_hintBitPack (h : Hint) : (hintBitPack h).length = omega + k := by
  rw [hintBitPack_eq]
  refine foldl_range_inv (packRow h) (fun _ s ↦ s.1.length = omega + k) _ (List.length_replicate ..) k
    fun t _ s hs ↦ ?_
  have hp : (packPoly h[t]! s).1.length = omega + k := by
    refine foldl_range_inv (packStep h[t]!) (fun _ s ↦ s.1.length = omega + k) s hs 256 fun j _ s' hs' ↦ ?_
    unfold packStep
    split
    · rw [List.length_set]
      exact hs'
    · exact hs'
  show (List.set _ _ _).length = _
  rw [List.length_set, hp]

/-- The ones of `r` below `s`. -/
abbrev onesBelow (r : Vector Bool 256) (s : Nat) : List Nat := (List.range s).filter fun j ↦ r[j]!

/-- The ones below `s` are at most those below `u ≥ s`. -/
theorem length_onesBelow_le (r : Vector Bool 256) {s u : Nat} (hsu : s ≤ u) :
    (onesBelow r s).length ≤ (onesBelow r u).length :=
  ((List.range_sublist.2 hsu).filter _).length_le

/-- **The inner loop writes the polynomial's ones** after `P`, given room for them. -/
theorem packPoly_holds (r : Vector Bool 256) {y : Spec.Bytes} {P C : List Nat} (hy : Holds y P C)
    (hroom : P.length + (ones r).length ≤ omega) :
    packPoly r (y, P.length) = ((packPoly r (y, P.length)).1, (P ++ ones r).length) ∧
      Holds (packPoly r (y, P.length)).1 (P ++ ones r) C := by
  have key := foldl_range_inv (packStep r)
    (fun s st ↦ st.2 = (P ++ onesBelow r s).length ∧ Holds st.1 (P ++ onesBelow r s) C) (y, P.length)
    ⟨by simp, by simp only [onesBelow, List.range_zero, List.filter_nil, List.append_nil]; exact hy⟩ 256
    fun s hs st ⟨h2, h1⟩ ↦ by
      have hle := length_onesBelow_le r (show s + 1 ≤ 256 by omega)
      unfold packStep
      by_cases hr : r[s]! = true
      · have hF : onesBelow r (s + 1) = onesBelow r s ++ [s] := by
          simp [onesBelow, List.range_succ, List.filter_append, hr]
        rw [ite_eq_left hr, hF, ← List.append_assoc]
        refine ⟨by rw [h2]; simp only [List.length_append, List.length_singleton], ?_⟩
        rw [h2]
        refine holds_push h1 (by omega) ?_
        have : (onesBelow r 256).length = (ones r).length := rfl
        rw [hF, List.length_append] at hle
        simp only [List.length_append, List.length_singleton] at hle ⊢
        omega
      · have hF : onesBelow r (s + 1) = onesBelow r s := by
          simp [onesBelow, List.range_succ, List.filter_append, hr]
        rw [ite_eq_right hr, hF]
        exact ⟨h2, h1⟩
  exact ⟨Prod.ext rfl key.1, key.2⟩

/-- **HintBitPack's loops, polynomial by polynomial**: after `t` polynomials, `y` holds their indices and running
counts, and `Index` is their number (given room for them). -/
theorem packRows_holds (h : Hint) : ∀ t ≤ k, (hintIdx h t).length ≤ omega →
    ∃ y, (List.range t).foldl (packRow h) (List.replicate (omega + k) 0, 0) = (y, (hintIdx h t).length) ∧
      Holds y (hintIdx h t) ((List.range t).map fun i ↦ (hintIdx h (i + 1)).length)
  | 0, _, _ => ⟨_, rfl, holds_zero⟩
  | t + 1, ht, hlen => by
    have hlen' := hlen
    rw [hintIdx_succ, List.length_append] at hlen'
    obtain ⟨y, hfold, hy⟩ := packRows_holds h t (by omega) (by omega)
    rw [List.range_succ, List.foldl_append, hfold, List.foldl_cons, List.foldl_nil]
    obtain ⟨hp2, hp1⟩ := packPoly_holds h[t]! hy (by omega)
    unfold packRow
    rw [hp2]
    refine ⟨_, by rw [hintIdx_succ], ?_⟩
    have hC : ((List.range t).map fun i ↦ (hintIdx h (i + 1)).length).length = t := by simp
    have e := holds_count hp1 (x := (hintIdx h t ++ ones h[t]!).length)
      (by rw [List.length_append]; unfold omega at hlen'; omega) (by rw [hC]; exact ht)
    rw [hC] at e
    rw [List.map_append, List.map_singleton, hintIdx_succ]
    exact e

/-- **What HintBitPack writes**: a hint of at most `ω` ones (`hintIdx h k`) gives its indices, then zeros, then
its running counts. -/
theorem holds_hintBitPack (h : Hint) (hw : (hintIdx h k).length ≤ omega) :
    Holds (hintBitPack h) (hintIdx h k) ((List.range k).map fun i ↦ (hintIdx h (i + 1)).length) := by
  obtain ⟨y, hf, hy⟩ := packRows_holds h k le_rfl hw
  rw [hintBitPack_eq, hf]
  exact hy

/-- A vector's entries are its `getElem!`s. -/
theorem toList_eq_map_range {α : Type} [Inhabited α] {n : Nat} (v : Vector α n) :
    v.toList = (List.range n).map fun i ↦ v[i]! := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < n := by simpa using h1
  rw [Vector.getElem_toList, List.getElem_map, List.getElem_range, getElem!_pos v i hi]

/-- A sum by a left fold. -/
theorem foldl_add {α : Type} (g : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun acc x ↦ acc + g x) a = a + (l.map g).sum
  | [], a => by simp
  | x :: l, a => by
    rw [List.foldl_cons, foldl_add g l, List.map_cons, List.sum_cons]
    omega

/-- **The hint's weight is the number of indices HintBitPack writes.** -/
theorem hintWeight_eq_hintIdx (h : Hint) : hintWeight h = (hintIdx h k).length := by
  have hr : ∀ r : Vector Bool 256, (r.toList.filter id).length = (ones r).length := fun r ↦ by
    rw [toList_eq_map_range, List.filter_map, List.length_map]
    rfl
  rw [hintWeight, foldl_add, hintIdx, List.length_flatMap, toList_eq_map_range, List.map_map, Nat.zero_add]
  congr 1
  apply List.map_congr_left
  intro i _
  exact hr _

/-- `ones r` is increasing. -/
theorem ones_pairwise (r : Vector Bool 256) : (ones r).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

/-- Every entry of `ones r` is below `256`. -/
theorem lt_of_mem_ones {r : Vector Bool 256} {j : Nat} (hj : j ∈ ones r) : j < 256 :=
  List.mem_range.1 (List.mem_filter.1 hj).1

/-- `v` with the entries at `L` set, in order (`setIfInBounds`). -/
def setAll (v : Vector Bool 256) (L : List Nat) : Vector Bool 256 := L.foldl (fun v j ↦ v.setIfInBounds j true) v

/-- An entry of `setAll v L`: `v`'s, or `true` at `L`. -/
theorem getElem_setAll : ∀ (L : List Nat) (v : Vector Bool 256) (j : Nat) (hj : j < 256),
    (setAll v L)[j] = (v[j] || decide (j ∈ L))
  | [], v, j, hj => by simp [setAll]
  | a :: L, v, j, hj => by
    rw [setAll, List.foldl_cons, ← setAll, getElem_setAll L _ j hj, Vector.getElem_setIfInBounds]
    by_cases e : a = j
    · subst e
      simp
    · simp [e, Ne.symm e]

/-- **A polynomial's ones set in a zero vector give it back.** -/
theorem setAll_ones (r : Vector Bool 256) : setAll (Vector.replicate 256 false) (ones r) = r := by
  apply Vector.ext
  intro j hj
  rw [getElem_setAll _ _ j hj, Vector.getElem_replicate, Bool.false_or, ones]
  simp [List.mem_filter, hj]

/-- **HintBitUnpack's inner loop reads a polynomial's ones back**: bytes `first, …` holding `ones r` give `r`. -/
theorem hintPolyUnpack_ones (y : Spec.Bytes) (first : Nat) (r : Vector Bool 256)
    (hy : ∀ s (hs : s < (ones r).length), byteAt y (first + s) = (ones r)[s]) :
    hintPolyUnpack y first (first + (ones r).length) = some r := by
  unfold hintPolyUnpack
  rw [Nat.add_sub_cancel_left]
  refine (foldlM_range_some _ (fun s ↦ setAll (Vector.replicate 256 false) ((ones r).take s))
    (Vector.replicate 256 false) (by simp [setAll]) _ fun t ht ↦ ?_).trans ?_
  rotate_left
  · rw [List.take_length, setAll_ones]
  have hlt : ¬ (first + t > first ∧ byteAt y (first + t - 1) ≥ byteAt y (first + t)) := by
    rintro ⟨h1, h2⟩
    rw [show first + t - 1 = first + (t - 1) by omega, hy _ (by omega), hy _ ht] at h2
    exact absurd h2 (Nat.not_le.2 (List.pairwise_iff_getElem.1 (ones_pairwise r) _ _ _ _ (by omega)))
  simp only [hlt, ↓reduceIte]
  rw [hy t ht, List.take_add_one, List.getElem?_eq_getElem ht, Option.toList_some, setAll, setAll,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The hint whose polynomials below `t` are `h`'s, the others zero. -/
def hintPrefix (h : Hint) (t : Nat) : Hint := Vector.ofFn fun i ↦ if i.val < t then h[i] else Vector.replicate 256 false

/-- **HintBitUnpack inverts what HintBitPack writes**: bytes holding the indices of a hint of at most `ω` ones and
its running counts give the hint. -/
theorem hintBitUnpack_of_holds {y : Spec.Bytes} {h : Hint} (hw : (hintIdx h k).length ≤ omega)
    (hy : Holds y (hintIdx h k) ((List.range k).map fun i ↦ (hintIdx h (i + 1)).length)) :
    hintBitUnpack y = some h := by
  have hidx : ∀ p < omega, byteAt y p = (hintIdx h k).getD p 0 := fun p hp ↦ by
    rw [hy.2 p (by unfold k; omega), ite_eq_left hp]
  have hcnt : ∀ i < k, byteAt y (omega + i) = (hintIdx h (i + 1)).length := fun i hi ↦ by
    rw [hy.2 _ (by omega), ite_eq_right (by omega), Nat.add_sub_cancel_left,
      List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  unfold hintBitUnpack
  rw [foldlM_range_some _ (fun t ↦ (hintPrefix h t, (hintIdx h t).length)) _ ?h0 k ?step]
  case h0 =>
    refine Prod.ext ?_ rfl
    apply Vector.ext
    intro i hi
    simp [hintPrefix, Hint.zero]
  case step =>
    intro t ht
    have hsucc := hintIdx_succ h t
    have hle := length_hintIdx_le h (show t + 1 ≤ k by omega)
    have hlen : (hintIdx h (t + 1)).length = (hintIdx h t).length + (ones h[t]!).length := by
      rw [hsucc, List.length_append]
    simp only
    rw [hcnt t ht, ite_eq_right (by omega), hlen]
    rw [hintPolyUnpack_ones y _ h[t]! fun s hs ↦ ?_]
    · simp only [Option.map_eq_map, Option.map_some]
      refine congrArg some (Prod.ext ?_ rfl)
      apply Vector.ext
      intro i hi
      simp only [hintPrefix, Vector.getElem_setIfInBounds, Vector.getElem_ofFn]
      by_cases e : t = i
      · subst e
        simp [getElem!_pos h t hi]
      · rw [ite_eq_right e]
        simp only [show (i < t) ↔ (i < t + 1) by omega]
    · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (show t + 1 ≤ k by omega)
      rw [hidx _ (by omega), hm, hintIdx_add, hsucc, List.append_assoc, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_append_left hs,
        List.getElem?_eq_getElem hs, Option.getD_some]
  have hany : (List.range (omega - (hintIdx h k).length)).any
      (fun t ↦ byteAt y ((hintIdx h k).length + t) ≠ 0) = false := by
    rw [List.any_eq_false]
    intro t ht
    rw [List.mem_range] at ht
    rw [hidx _ (by omega), List.getD_eq_default _ _ (by omega)]
    simp
  have hk : hintPrefix h k = h := by
    apply Vector.ext
    intro i hi
    simp [hintPrefix, show i < k from hi]
  simp only [Option.bind_eq_bind, Option.bind_some, hany, Bool.false_eq_true, ↓reduceIte, hk]

/-- **HintBitUnpack inverts HintBitPack** on hints of at most `ω` ones. -/
theorem hintBitUnpack_hintBitPack {h : Hint} (hw : hintWeight h ≤ omega) : hintBitUnpack (hintBitPack h) = some h := by
  rw [hintWeight_eq_hintIdx] at hw
  exact hintBitUnpack_of_holds hw (holds_hintBitPack h hw)

/-! ## sigEncode -/

/-- The bytes of `z` in sigEncode. -/
abbrev zBytes (z : Vector Poly 7) : Spec.Bytes := z.toList.flatMap fun zi ↦ bitPack zi (gamma1 - 1) gamma1

/-- `z`'s bytes: `7 · 640`. -/
theorem length_zBytes (z : Vector Poly 7) : (zBytes z).length = 640 * 7 := by
  rw [zBytes, length_flatMap_uniform _ 640 length_bitPack_z, Vector.length_toList]

/-- **sigEncode makes `sigBytes` bytes**, for `λ/4` bytes of `c̃`. -/
theorem length_sigEncode {sig : Signature} (hc : sig.ctilde.length = ctildeBytes) :
    (sigEncode sig).length = sigBytes := by
  rw [sigEncode, List.length_append, List.length_append, ← zBytes, length_zBytes, length_hintBitPack, hc]
  decide

/-- **sigDecode inverts sigEncode** on a signature with `λ/4` bytes of `c̃`, `z`'s coefficients in `[−γ1 + 1, γ1]`
and at most `ω` ones in the hint. -/
theorem sigDecode_sigEncode {sig : Signature} (hc : sig.ctilde.length = ctildeBytes)
    (hz : ∀ (i : Fin 7) (n : Fin 256), 1 - (gamma1 : Int) ≤ sig.z[i][n] ∧ sig.z[i][n] ≤ gamma1)
    (hw : hintWeight sig.h ≤ omega) : sigDecode (sigEncode sig) = some sig := by
  have hzp : zPolyBytes = 640 := by decide
  have hcz : (sig.ctilde ++ zBytes sig.z).length = ctildeBytes + zPolyBytes * l := by
    rw [List.length_append, hc, length_zBytes, hzp]
    rfl
  unfold sigDecode sigEncode
  rw [← zBytes, List.drop_left' hcz, hintBitUnpack_hintBitPack hw, List.append_assoc,
    List.take_left' hc]
  simp only [Option.map_eq_map, Option.map_some]
  congr
  apply Vector.ext
  intro i hi
  rw [Vector.getElem_ofFn]
  show bitUnpack ((List.drop (ctildeBytes + zPolyBytes * i) (sig.ctilde ++ (zBytes sig.z ++ hintBitPack sig.h))).take
    zPolyBytes) (gamma1 - 1) gamma1 = sig.z[i]
  rw [hzp, ← hc, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, Nat.add_sub_cancel_left,
    List.drop_append, show 640 * i - (zBytes sig.z).length = 0 by rw [length_zBytes]; omega, List.drop_zero,
    List.take_append_of_le_length (by rw [List.length_drop, length_zBytes]; omega),
    take_drop_flatMap_uniform _ 640 length_bitPack_z _ (by simpa using hi), Vector.getElem_toList]
  apply bitUnpack_bitPack
  intro n
  have h := hz ⟨i, hi⟩ n
  simp only [Fin.getElem_fin] at h ⊢
  rw [show gamma1 - 1 + gamma1 = 2 ^ 20 - 1 by decide, show bitlen (2 ^ 20 - 1) = 20 by decide]
  have hg : (gamma1 : Int) = 524288 := by decide
  omega

/-! ## Verify_internal on bytes -/

/-- `c̃' = H(μ ‖ w1Encode(w'1), λ/4)` has `λ/4` bytes. -/
theorem trace_ctilde_length {key : ExpandedKey} {mu : Spec.Bytes} {sig : Signature} {t : Trace}
    (ht : trace key mu sig = some t) : t.ctilde.length = ctildeBytes := by
  unfold trace at ht
  obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.1 ht
  show (shake256 _ ctildeBytes).length = _
  rw [← shake256_eq_fips _ (by decide)]
  exact Mldsa.Shake.shake256_length _ (by decide)

/-- **A signature `verifyMu` accepts has `λ/4` bytes of `c̃` and at most `ω` ones in its hint.** -/
theorem ctilde_hint_of_verifyMu {key : ExpandedKey} {mu : Spec.Bytes} {sig : Signature}
    (hv : verifyMu key mu sig = true) : sig.ctilde.length = ctildeBytes ∧ hintWeight sig.h ≤ omega := by
  unfold verifyMu at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  obtain ⟨⟨_, hh⟩, ht⟩ := hv
  refine ⟨?_, hh⟩
  split at ht
  · next t htr =>
    rw [← beq_iff_eq.1 ht]
    exact trace_ctilde_length htr
  · exact absurd ht Bool.false_ne_true

/-- **Verify_internal accepts the encoding of a signature `verifyMu` accepts**: for a public key `pk` of `pkBytes`
bytes that FIPS 204 expands to `key`, a signature whose `z` has its coefficients in `[−γ1 + 1, γ1]` and that
`verifyMu key` accepts on `μ = H(H(pk, 64) ‖ M′, 64)` is encoded (sigEncode) to bytes that ML-DSA.Verify_internal
accepts on `pk` and `M′`. -/
theorem verifyInternal_sigEncode {pk M : Spec.Bytes} {key : ExpandedKey} {sig : Signature}
    (hpk : pk.length = pkBytes) (hkey : expandKey (pkDecode pk) = some key)
    (hz : ∀ (i : Fin 7) (n : Fin 256), 1 - (gamma1 : Int) ≤ sig.z[i][n] ∧ sig.z[i][n] ≤ gamma1)
    (hv : verifyMu key (mu (tr pk) M) sig = true) : verifyInternal pk M (sigEncode sig) = true := by
  obtain ⟨hc, hw⟩ := ctilde_hint_of_verifyMu hv
  unfold verifyInternal
  rw [sigDecode_sigEncode hc hz hw, hkey, length_sigEncode hc, hpk]
  simp only [beq_self_eq_true, Bool.true_and]
  exact hv

end Mldsa.Fips

end
