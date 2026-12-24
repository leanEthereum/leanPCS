module

public import Pi2.Circuit.Graph

/-!
# π2's compiled circuit: packed limbs are words of bytes

On a satisfying witness: a checked packing is its sum of monomials times words (`packEq_val`); packing the
big-endian bytes `first .. first + n` of bits that are a byte string's (`packBytes`) gives the big-endian word of those
bytes (`packBytes_val`); the stream's hashed bytes are their free bits' (`streamOf_bit`). And the byte encodings the
graph reads back: `Spec.Pi1.beWord` of `Spec.Pi1.wordBe`, of `Spec.beBytes`.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K}

/-! ## Packings -/

/-- **A checked packing is its sum.** -/
theorem packEq_val (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} {bits : List (Nat × Nat)}
    (h : packEq c F u bits = true) : F.val c w u = (bits.map fun t ↦ mono t.1 * F.val c w t.2).sum := by
  unfold packEq at h
  rw [← Flow.linOf_eval hok hw (fun _ ↦ false) spongeFuel u, show Flow.linOf c F (fun _ ↦ false) spongeFuel u =
    linAll c F u from rfl, linEq_eval h, LinForm.eval_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, LinForm.eval_scale]
  rw [show linAll c F t.2 = Flow.linOf c F (fun _ ↦ false) spongeFuel t.2 from rfl, Flow.linOf_eval hok hw]

/-- Byte `q` of the `n` bytes from `first` is byte `first + q`. -/
theorem getD_take_drop' (D : Spec.Bytes) {first q n : Nat} (hq : q < n) :
    ((D.drop first).take n).getD q 0 = D.getD (first + q) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hq, ↓reduceIte, List.getElem?_drop]

/-- `beBits` pairs exponent `e` with the bit of its big-endian position. -/
theorem beBits_eq (bit : Nat → Nat) (first n : Nat) :
    beBits bit first n = (List.range (8 * n)).map fun e ↦ (e, bit (8 * (first + n - 1 - e / 8) + e % 8)) := rfl

/-- **Packing bytes of a byte string's bits**: bytes `first .. first + n ≤ |D|` of `D`, their bits' words given,
pack to their big-endian word. -/
theorem packBytes_val (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} {bits : Array Nat} {first n : Nat}
    (h : packBytes c F u bits first n = true) {D : Spec.Bytes} (hD : first + n ≤ D.length)
    (hbits : ∀ p, 8 * first ≤ p → p < 8 * (first + n) → F.val c w (bits.getD p 0) = ofBool (msgBit D p)) :
    F.val c w u = K.ofLane (Spec.Pi1.beWord ((D.drop first).take n)) := by
  unfold packBytes at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨_, hn⟩, hp⟩ := h
  rw [packEq_val hok hw hp, beBits_eq, List.map_map]
  have e : ((List.range (8 * n)).map ((fun t ↦ mono t.1 * F.val c w t.2) ∘
      fun e ↦ (e, bits.getD (8 * (first + n - 1 - e / 8) + e % 8) 0))) =
      (List.range (8 * n)).map fun e ↦ mono e * ofBool (msgBit D (8 * (first + n - 1 - e / 8) + e % 8)) := by
    apply List.map_congr_left
    intro e he
    simp only [List.mem_range] at he
    simp only [Function.comp_apply]
    rw [hbits _ (by omega) (by omega)]
  rw [e]
  apply sum_bits_eq _ (by omega)
  intro j hj
  rw [K.toBitVec_ofLane, beWord_bit _ hj]
  have hlen : ((D.drop first).take n).length = n := by simp; omega
  rw [hlen]
  by_cases hjn : j < 8 * n
  · simp only [hjn, decide_true, Bool.true_and]
    unfold msgBit byteBit
    rw [show (8 * (first + n - 1 - j / 8) + j % 8) / 8 = first + (n - 1 - j / 8) by omega,
      show (8 * (first + n - 1 - j / 8) + j % 8) % 8 = j % 8 by omega, getD_take_drop' _ (by omega)]
  · simp [hjn]

/-! ## Bytes of bits -/

theorem byteOf_aux (f : Nat → Bool) (m : Nat) :
    (List.range m).foldl (fun acc j ↦ acc + if f j then 2 ^ j else 0) 0 < 2 ^ m ∧
      ∀ t, ((List.range m).foldl (fun acc j ↦ acc + if f j then 2 ^ j else 0) 0).testBit t = (decide (t < m) && f t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨hlt, hbit⟩ := ih
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize (List.range m).foldl (fun acc j ↦ acc + if f j then 2 ^ j else 0) 0 = n at hlt hbit
    have e : n + (if f m then 2 ^ m else 0) = 2 ^ m * (if f m then 1 else 0) + n := by
      split <;> omega
    refine ⟨by rw [e, Nat.pow_succ]; split <;> omega, fun t ↦ ?_⟩
    rw [e, Nat.testBit_two_pow_mul_add _ hlt]
    by_cases ht : t < m
    · rw [ite_eq_left ht, hbit, decide_eq_true ht, decide_eq_true (by omega : t < m + 1)]
    · rw [ite_eq_right ht]
      by_cases htm : t = m
      · subst htm
        cases f t <;> simp
      · have : 0 < t - m := by omega
        rw [decide_eq_false (by omega : ¬ t < m + 1), Bool.false_and]
        split
        · exact Nat.testBit_lt_two_pow (Nat.one_lt_two_pow (by omega))
        · simp

/-- Bit `t < 8` of `byteOf f` is `f t`. -/
theorem byteOf_testBit (f : Nat → Bool) {t : Nat} (ht : t < 8) : (byteOf f).toNat.testBit t = f t := by
  unfold byteOf
  obtain ⟨hlt, hbit⟩ := byteOf_aux f 8
  rw [UInt8.toNat_ofNat_of_lt' (by unfold UInt8.size; simpa using hlt), hbit, decide_eq_true ht, Bool.true_and]

/-- `Spec.Pi1.beWord` of `Spec.Pi1.wordBe`. -/
theorem wordBe_getD (x : UInt64) {q : Nat} (hq : q < 8) :
    (Spec.Pi1.wordBe x).getD q 0 = (x >>> (8 * (7 - q)).toUInt64).toUInt8 := by
  unfold Spec.Pi1.wordBe
  rw [List.getD_eq_getElem _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range]

/-- Bit `t` of byte `k` of a word is its bit `8k + t`. -/
theorem shift_byte_bit (x : UInt64) {k t : Nat} (hk : k < 8) (ht : t < 8) :
    ((x >>> (8 * k).toUInt64).toUInt8).toNat.testBit t = x.toBitVec.getLsbD (8 * k + t) := by
  have := wordBytes_bit x hk ht
  rwa [LeanVM.RpmVcv.wordBytes_getD x k hk] at this

/-- `beWord` reads back the word that `wordBe` writes. -/
theorem beWord_wordBe (x : UInt64) : Spec.Pi1.beWord (Spec.Pi1.wordBe x) = x := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hlen : (Spec.Pi1.wordBe x).length = 8 := by simp [Spec.Pi1.wordBe]
  rw [beWord_bit _ hj, hlen, decide_eq_true (by omega : j < 8 * 8), Bool.true_and]
  unfold byteBit
  rw [wordBe_getD _ (by omega), shift_byte_bit _ (by omega) (by omega)]
  congr 1; omega

/-- `Spec.beBytes 8` is `wordBe` of its number's word. -/
theorem beBytes_eq_wordBe (n : Nat) : Spec.beBytes 8 n = Spec.Pi1.wordBe (UInt64.ofNat n) := by
  unfold Spec.beBytes Spec.Pi1.wordBe
  simp only [List.map_reverse]
  congr 1
  apply List.map_congr_left
  intro k hk
  simp only [List.mem_range] at hk
  apply UInt8.toNat_inj.mp
  have h8 : (8 * k).toUInt64.toNat = 8 * k := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, h8, Nat.mod_eq_of_lt (by omega : 8 * k < 64),
    UInt64.toNat_ofNat', Nat.shiftRight_eq_div_pow, Nat.toUInt8, UInt8.toNat_ofNat']
  have hp : (2 : Nat) ^ (8 * k) = 256 ^ k := by rw [Nat.pow_mul]
  have h64 : (2 : Nat) ^ 64 = 256 ^ k * 256 ^ (8 - k) := by
    rw [← Nat.pow_add, show (256 : Nat) = 2 ^ 8 by rfl, ← Nat.pow_mul]; congr 1; omega
  have hd : 256 ∣ 256 ^ (8 - k) := dvd_pow_self _ (by omega)
  rw [hp, h64, Nat.mod_mul_right_div_self, show (2 : Nat) ^ 8 = 256 by rfl, Nat.mod_mod_of_dvd _ hd, Nat.mod_mod]

/-- Bit `i` of a concatenation. -/
theorem msgBit_append (A B : Spec.Bytes) (i : Nat) :
    msgBit (A ++ B) i = if i < 8 * A.length then msgBit A i else msgBit B (i - 8 * A.length) := by
  unfold msgBit
  split
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), show i / 8 - A.length = (i - 8 * A.length) / 8 by omega,
      show i % 8 = (i - 8 * A.length) % 8 by omega]

/-! ## The stream's bytes -/

/-- The stream the witness spells has one byte for each entry of `tr.hashed`. -/
theorem streamOf_length (tr : Trace) : (streamOf c F tr w).length = tr.hashed.size := by simp [streamOf]

/-- Byte `i` of the spelled stream is `streamByte` at `i`. -/
theorem streamOf_getD (tr : Trace) {i : Nat} (hi : i < tr.hashed.size) :
    (streamOf c F tr w).getD i 0 = streamByte c F tr w (freeOwner tr) i := by
  unfold streamOf
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

/-- A passing `bitsCheck` gives the sizes, and that the bits are free bits with equal copies. -/
theorem bitsCheck_spec {tr : Trace} (h : bitsCheck c F tr = true) :
    width c ≤ 64 ∧ tr.bitSelf.size = 8 * tr.hashed.size ∧ tr.publicSelf.size = 256 ∧ tr.publicCopy.size = 256 ∧
      (∀ i < tr.hashed.size, tr.hashed.getD i false = true → ∀ j < 8,
        Flow.isBit c F (tr.bitSelf.getD (8 * i + j) 0) = true ∧
        (tr.bitCopy.getD (8 * i + j) noneV = noneV ∨
          linEq (linAll c F (tr.bitCopy.getD (8 * i + j) 0)) (.atom (tr.bitSelf.getD (8 * i + j) 0)) = true)) ∧
      (∀ j < 256, Flow.isBit c F (tr.publicSelf.getD j 0) = true ∧
        linEq (linAll c F (tr.publicCopy.getD j 0)) (.atom (tr.publicSelf.getD j 0)) = true) := by
  unfold bitsCheck at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨⟨hW, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  refine ⟨hW, h1, h2, h3, fun i hi hh j hj ↦ ?_, fun j hj ↦ h5 j hj⟩
  rcases h4 i hi with h | h
  · rw [hh] at h; cases h
  · exact h j hj

/-- A free bit's word is the bit `toBool` reads. -/
theorem val_ofBool_toBool (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} (h : Flow.isBit c F u = true)
    (hW : width c ≤ 64) : F.val c w u = ofBool (toBool (F.val c w u)) :=
  eq_ofBool_toBool (Flow.isBit_sq hok hw h (by omega))

/-- **A hashed byte's bits are its free bits.** -/
theorem streamOf_bit (hok : F.ok c = true) (hw : Satisfied c w) {tr : Trace} (hb : bitsCheck c F tr = true)
    {i j : Nat} (hi : i < tr.hashed.size) (hh : tr.hashed.getD i false = true) (hj : j < 8) :
    F.val c w (tr.bitSelf.getD (8 * i + j) 0) = ofBool (msgBit (streamOf c F tr w) (8 * i + j)) := by
  obtain ⟨hW, -, -, -, hs, -⟩ := bitsCheck_spec hb
  rw [val_ofBool_toBool hok hw (hs i hi hh j hj).1 hW]
  unfold msgBit
  rw [show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, streamOf_getD tr hi]
  unfold streamByte
  rw [hh, ite_eq_left rfl, byteOf_testBit _ hj]

/-- **A message's stream bit is its byte's bit** (a copy carries its bit's word). -/
theorem streamMsgBit_val (hok : F.ok c = true) (hw : Satisfied c w) {tr : Trace} (hb : bitsCheck c F tr = true)
    {i j : Nat} (hi : i < tr.hashed.size) (hh : tr.hashed.getD i false = true) (hj : j < 8) :
    bitVal c F w (streamMsgBit tr (8 * i + j)) = ofBool (msgBit (streamOf c F tr w) (8 * i + j)) := by
  obtain ⟨-, -, -, -, hs, -⟩ := bitsCheck_spec hb
  rw [← streamOf_bit hok hw hb hi hh hj]
  unfold streamMsgBit
  show F.val c w (if (tr.bitCopy.getD (8 * i + j) noneV != noneV) = true then tr.bitCopy.getD (8 * i + j) 0
    else tr.bitSelf.getD (8 * i + j) 0) = _
  split
  · rename_i hc
    rcases (hs i hi hh j hj).2 with h | h
    · simp only [bne_iff_ne, ne_eq] at hc; exact absurd h hc
    · rw [← Flow.linOf_eval hok hw (fun _ ↦ false) spongeFuel]
      exact (linEq_eval h _).trans (LinForm.eval_atom _ _)
  · rfl

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.packBytes_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.packBytes_val

/-- info: 'Pi2.Circuit.streamOf_bit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.streamOf_bit
