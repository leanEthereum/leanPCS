module

public import Pi2.Circuit.Ports
public import Base.Evm.Words
public import PcsUse.ChainBytes

/-!
# π2's compiled circuit: a hashed claim's message spells its claim

The chunks of a hashed claim (`claimChunks`) spell `tag32("leanPCS-claim") ‖ claim`, the claim as the graph run
encodes it (`chunks_bytes`: `Spec.Record.claimOfWords` of its words' bytes), the elements' values the expanded graph's;
and the message the circuit hashes holds those bytes' bits (`claim_msg`), chunk by chunk (`chunk_bits`): constant
bits, stream bits, an element's bits (constant, a hashed read's stream bits, a challenge's bits of its hash,
`forwardedBits_ok`, or free bits whose packings its limbs equal, `free_bits`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Record Spec.Pi2 Spec.Pi2.Compile Lay LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM.Parameters Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay LeanPcs.Field

/-- A chunk's bytes: constant bytes, stream bytes, an element's 24 bytes. -/
def chunkBytes (S : Spec.Bytes) (X : Array Value) : Chunk → Spec.Bytes
  | .bytes b => b
  | .stream a len => (S.drop a).take len
  | .elem x => scalarBytes (X[x]!).toE

theorem flatMap_drop_last (l : List Spec.Bytes) :
    l.dropLast.flatMap (·.drop 8) ++ ((l.getLast?.map (·.drop 8)).getD []) = l.flatMap (·.drop 8) := by
  rcases List.eq_nil_or_concat l with h | ⟨L, b, rfl⟩
  · subst h; rfl
  · simp

theorem restChunks_bytes (map : Array Nat) (S : Spec.Bytes) (X : Array Value) (V : Array Value) :
    ∀ (rest : List Spec.Record.Word), (∀ id, Spec.Record.Word.node id ∈ rest → X[map.getD id 0]! = V[id]!) →
      ∀ (chunks : List Chunk), restChunks map rest = some chunks →
      chunks.flatMap (chunkBytes S X) = (rest.map (Word.bytes S V)).flatMap (·.drop 8) := by
  intro rest
  induction rest with
  | nil => intro _ chunks h; simp only [restChunks, Option.some.injEq, List.nil_eq] at h; subst h; rfl
  | cons w rest ih =>
    intro hXV chunks h
    have hXV' : ∀ id, Spec.Record.Word.node id ∈ rest → X[map.getD id 0]! = V[id]! :=
      fun id hid ↦ hXV id (List.mem_cons_of_mem _ hid)
    cases w with
    | const x =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih hXV' cs hcs]
      rfl
    | node id =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih hXV' cs hcs, chunkBytes, Word.bytes,
        hXV id List.mem_cons_self]
      simp
    | stream a => simp [restChunks] at h

/-- **A claim's chunks spell `tag32 ‖ claim`**, the claim the graph run encodes. -/
theorem chunks_bytes (map : Array Nat) (S : Spec.Bytes) (X V : Array Value) {words : List Spec.Record.Word}
    (hXV : ∀ id, Spec.Record.Word.node id ∈ words → X[map.getD id 0]! = V[id]!) (hw : 3 ≤ words.length)
    {chunks : List Chunk}
    (h : claimChunks map words = some chunks)
    (hroot : ∀ a, words.head? = some (.stream a) → a + 40 ≤ S.length) :
    chunks.flatMap (chunkBytes S X) =
      Spec.Frame.tag32 Spec.Frame.claimTag ++ claimOfWords (words.map (Word.bytes S V)) := by
  match words, hw, h, hroot with
  | w0 :: w1 :: w2 :: rest, hw, h, hroot =>
    have hn : (w0 :: w1 :: w2 :: rest).length - 3 =
        (Word.bytes S V w2 :: rest.map (Word.bytes S V)).dropLast.length := by
      simp
    unfold claimChunks at h
    simp only [List.map_cons, claimOfWords]
    rw [List.append_assoc _ ((Word.bytes S V w2 :: rest.map (Word.bytes S V)).dropLast.flatMap _), flatMap_drop_last]
    rw [hn] at h
    split at h
    next a b rest' heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      split at h
      next hb =>
        subst hb
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨cs, hcs, rfl⟩ := h
        have ha := hroot a rfl
        simp only [List.flatMap_cons, chunkBytes,
            restChunks_bytes map S X V _ (fun id hid ↦ hXV id (by simp [hid])) cs hcs, Word.bytes]
        have e1 : Spec.bytesAt S a 32 = (S.drop a).take 32 := Base.Evm.bytesAt_eq (by omega)
        have e2 : (Spec.bytesAt S (a + 32) 32).take 8 = (S.drop (a + 32)).take 8 := by
          unfold Spec.bytesAt
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left (by omega)]
        have e3 : (S.drop a).take 40 = (S.drop a).take 32 ++ (S.drop (a + 32)).take 8 := by
          rw [show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
        simp only [List.append_assoc, e1, e2, e3, List.map_cons, List.flatMap_cons]
        rfl
      · cases h
    next x y rest' heq =>
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, chunkBytes,
          restChunks_bytes map S X V _ (fun id hid ↦ hXV id (by simp [hid])) cs hcs, Word.bytes]
      simp only [List.append_assoc, List.map_cons, List.flatMap_cons]
      rfl
    · cases h

/-! ## Message bits -/

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K} {tr : Trace}

/-- A message bit's word, as its source says. -/
def mval (c : Layout.Circuit) (F : Flow) (w : Nat → K) (tr : Trace) (cr : ClaimRec) : MBit → K
  | .const b => ofBool b
  | .stream k => F.val c w (tr.bitSelf.getD k 0)
  | .free e q => F.val c w ((cr.free.getD e default).bits.getD q 0)
  | .forward id => F.val c w id

theorem mbitOk_val (hok : F.ok c = true) (hw : Satisfied c w) {cr : ClaimRec} {m : Bit} {b : MBit}
    (h : mbitOk c F tr cr m b = true) : bitVal c F w m = mval c F w tr cr b := by
  cases b with
  | const b =>
    simp only [mbitOk, beq_iff_eq] at h
    subst h
    cases b <;> rfl
  | stream k =>
    simp only [mbitOk, Bool.and_eq_true] at h
    obtain ⟨_, h⟩ := h
    cases m with
    | v u =>
      show F.val c w u = _
      rw [← linAll_val hok hw, linEq_eval h, LinForm.eval_atom]; rfl
    | zero => cases h
    | one => cases h
  | free e q =>
    simp only [mbitOk] at h
    cases m with
    | v u =>
      show F.val c w u = _
      rw [← linAll_val hok hw, linEq_eval h, LinForm.eval_atom]; rfl
    | zero => cases h
    | one => cases h
  | forward id =>
    simp only [mbitOk] at h
    cases m with
    | v u =>
      show F.val c w u = _
      rw [← linAll_val hok hw, linEq_eval h, LinForm.eval_atom]; rfl
    | zero => cases h
    | one => cases h

/-- Byte `p < 24` of an element's bytes: byte `p mod 8` of its limb `2 − p / 8`, big-endian. -/
theorem scalarBytes_bit (x : E) {q : Nat} (hq : q < 192) :
    bitOf (scalarBytes x) q =
      (if q / 64 = 0 then x.c2 else if q / 64 = 1 then x.c1 else x.c0).toBitVec.getLsbD (freeExp q) := by
  unfold bitOf scalarBytes freeExp
  have hl : ∀ y : UInt64, (wordBe y).length = 8 := fun y ↦ by simp [wordBe]
  by_cases h0 : q / 64 = 0
  · rw [ite_eq_left h0, List.getD_append _ _ _ _ (by simp [hl]; omega), List.getD_append _ _ _ _ (by simp [hl]; omega),
      wordBe_getD _ (by omega), shift_byte_bit _ (by omega) (Nat.mod_lt _ (by decide))]
    congr 2; omega
  · by_cases h1 : q / 64 = 1
    · rw [ite_eq_right h0, ite_eq_left h1, List.getD_append _ _ _ _ (by simp [hl]; omega),
        List.getD_append_right _ _ _ _ (by simp [hl]; omega), hl, wordBe_getD _ (by omega),
        shift_byte_bit _ (by omega) (Nat.mod_lt _ (by decide))]
      congr 2; omega
    · rw [ite_eq_right h0, ite_eq_right h1, List.getD_append_right _ _ _ _ (by simp [hl]; omega),
        List.length_append, hl, hl,
        wordBe_getD _ (by omega), shift_byte_bit _ (by omega) (Nat.mod_lt _ (by decide))]
      congr 2; omega

theorem freeExp_lt (q : Nat) : freeExp q < 64 := by unfold freeExp; omega

theorem mono_ofBool_bit {e : Nat} (he : e < 64) (β : Bool) (j : Nat) :
    (mono e * ofBool β).toBitVec.getLsbD j = (decide (j = e) && β) := by
  cases β <;> simp [mono_bit he]

/-- A limb's packing of its 64 free bits, bit by bit. -/
theorem freePack_bit (b : Nat → Bool) {q : Nat} (hq : q < 192) :
    ((((List.range 192).filter fun q' ↦ 2 - q' / 64 = 2 - q / 64).map fun q' ↦
      mono (freeExp q') * ofBool (b q')).sum).toBitVec.getLsbD (freeExp q) = b q := by
  rw [toBitVec_sum, List.foldr_map]
  have := foldr_xor_single (fun q' ↦ (mono (freeExp q') * ofBool (b q')).toBitVec.getLsbD (freeExp q)) q
    ((List.range 192).filter fun q' ↦ 2 - q' / 64 = 2 - q / 64) (List.nodup_range.filter _) (fun q' hq' hne ↦ by
      simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hq'
      rw [mono_ofBool_bit (freeExp_lt q')]
      have : freeExp q ≠ freeExp q' := by unfold freeExp; omega
      simp [this])
  rw [this, mono_ofBool_bit (freeExp_lt q)]
  simp [hq]

/-- **A free element's bits are its element's**: on a satisfying witness whose zero ports carry zeros, the free bits
of a checked free element spell the element its limbs hold. -/
theorem free_bits (hok : F.ok c = true) (hw : Satisfied c w) {stop : Nat → Bool} {fe : FreeElem} {x : Nat}
    (h : freeOk c F tr stop fe x = true) (hz : ZeroPorts c w) (hW : width c ≤ 64) {v : E}
    (hv : ElemOk (F.val c w) (limbsOf tr x) v) :
    ∀ q < 192, F.val c w (fe.bits.getD q 0) = ofBool (bitOf (scalarBytes v) q) := by
  unfold freeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true, and_assoc] at h
  obtain ⟨_, hL3, _, _, _, hb192, hs3, hbits, hsum, J, hJ, hsrc, hpl⟩ := h
  have hbit : ∀ q < 192, F.val c w (fe.bits.getD q 0) = ofBool (toBool (F.val c w (fe.bits.getD q 0))) :=
    fun q hq ↦ val_ofBool_toBool hok hw (hbits q hq) hW
  -- Each limb is the packing of its free bits.
  have hlimb : ∀ li < 3, F.val c w ((limbsOf tr x).getD li 0) =
      ((((List.range 192).filter fun q ↦ 2 - q / 64 = li).map fun q ↦
        mono (freeExp q) * F.val c w (fe.bits.getD q 0))).sum := by
    intro li hli
    have h0 : F.val c w (fe.sum.getD li 0) = 0 := by
      have := portLimbsOk_val hok hw hpl li (by simp only [Array.length_toList, hs3]; exact hli)
      rw [← arr_getD_toList, hz J hJ li hli (Or.inl hsrc)] at this
      exact this.symm
    have e := linEq_eval (hsum li hli) (F.val c w)
    rw [linE_val hok hw, h0, LinForm.eval_add, LinForm.eval_atom, LinForm.eval_sum, List.map_map] at e
    have e2 := congrArg (· + F.val c w ((limbsOf tr x).getD li 0)) e
    simp only [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at e2
    rw [e2]
    congr 1
    apply List.map_congr_left
    intro q _
    simp
  intro q hq
  rw [hbit q hq]
  congr 1
  rw [scalarBytes_bit v hq, ← hv.2]
  have hsum' : ∀ li < 3, F.val c w ((limbsOf tr x).getD li 0) =
      ((((List.range 192).filter fun q' ↦ 2 - q' / 64 = li).map fun q' ↦
        mono (freeExp q') * ofBool (toBool (F.val c w (fe.bits.getD q' 0))))).sum := by
    intro li hli
    rw [hlimb li hli]
    congr 1
    apply List.map_congr_left
    intro q' hq'
    simp only [List.mem_filter, List.mem_range] at hq'
    rw [← hbit q' hq'.1]
  have key : ∀ li < 3, 2 - q / 64 = li →
      (F.val c w ((limbsOf tr x).getD li 0)).toBitVec.getLsbD (freeExp q) = toBool (F.val c w (fe.bits.getD q 0)) := by
    intro li hli hqli
    rw [hsum' li hli, ← hqli]
    exact freePack_bit (fun q' ↦ toBool (F.val c w (fe.bits.getD q' 0))) hq
  split
  next h0 => exact (key 2 (by decide) (by omega)).symm
  · split
    next _ h1 => exact (key 1 (by decide) (by omega)).symm
    next h0 h1 => exact (key 0 (by decide) (by omega)).symm

/-! ## Chunks' bits -/

/-- Two bytes with the same eight bits are equal. -/
theorem uint8_ext_bits {a b : UInt8} (h : ∀ t < 8, a.toNat.testBit t = b.toNat.testBit t) : a = b := by
  apply UInt8.toNat_inj.mp
  apply Nat.eq_of_testBit_eq
  intro t
  by_cases ht : t < 8
  · exact h t ht
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le a.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le b.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- A constant element's word, past its first 8 bytes, is its bytes. -/
theorem elementWord_drop (x : E) : (elementWord x).drop 8 = scalarBytes x := by
  unfold elementWord scalarBytes
  simp only [List.drop_left' (by simp : (List.replicate 8 (0 : UInt8)).length = 8), List.append_assoc,
    beBytes_eq_wordBe, UInt64.ofNat_toNat]

theorem constMBits_ok {cr : ClaimRec} (b : Spec.Bytes) :
    (constMBits b).length = 8 * b.length ∧
      ∀ j < (constMBits b).length, mval c F w tr cr ((constMBits b).getD j default) = ofBool (bitOf b j) := by
  refine ⟨by simp [constMBits], fun j hj ↦ ?_⟩
  simp only [constMBits, List.length_map, List.length_range] at hj
  simp [constMBits, List.getD_eq_getElem?_getD, List.getElem?_range hj, mval]

theorem getD_true_lt {a : Array Bool} {i : Nat} (h : a.getD i false = true) : i < a.size := by
  by_contra hc
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h
  cases h

theorem streamMBits_ok (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true)
    {cr : ClaimRec} (a len : Nat) (hh : ∀ k < 8 * len, tr.hashed.getD ((8 * a + k) / 8) false = true) :
    (streamMBits a len).length = 8 * ((streamOf c F tr w).drop a |>.take len).length ∧
      ∀ j < (streamMBits a len).length, mval c F w tr cr ((streamMBits a len).getD j default) =
        ofBool (bitOf ((streamOf c F tr w).drop a |>.take len) j) := by
  have hS : len = 0 ∨ a + len ≤ (streamOf c F tr w).length := by
    rcases Nat.eq_zero_or_pos len with h | h
    · exact Or.inl h
    · right
      have := getD_true_lt (hh (8 * (len - 1)) (by omega))
      rw [streamOf_length]; omega
  refine ⟨by simp only [streamMBits, List.length_map, List.length_range, List.length_take, List.length_drop]; omega,
    fun j hj ↦ ?_⟩
  simp only [streamMBits, List.length_map, List.length_range] at hj
  simp only [streamMBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
    Option.getD_some, mval]
  have hi := hh j hj
  have := streamOf_bit hok hw hb (i := (8 * a + j) / 8) (j := (8 * a + j) % 8) (getD_true_lt hi) hi
    (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at this
  rw [this]
  congr 1
  unfold bitOf
  rw [getD_take_drop' _ (by omega), show (8 * a + j) / 8 = a + j / 8 by omega, show (8 * a + j) % 8 = j % 8 by omega]

/-- The bit that a limb packs is at the same index of the state or the rate as the forwarded bit. -/
theorem beBits_index (k : Nat) {q : Nat} (hq : q < 192) :
    let i := 2 - q / 64
    let e := freeExp q
    8 * (24 * k + 32 - 8 * i + 8 - 1 - e / 8) + e % 8 = 8 * (16 + 24 * k) + q := by
  unfold freeExp
  dsimp only
  omega

theorem challengeSlice_size {src : Array Nat} {k : Nat} (h : 8 * (40 + 24 * k) ≤ src.size) :
    (challengeSlice src k).size = 192 := by
  rw [challengeSlice, Array.size_extract]
  omega

theorem challengeSlice_get {src : Array Nat} {k q : Nat} (h : 8 * (40 + 24 * k) ≤ src.size) (hq : q < 192) :
    (challengeSlice src k).getD q 0 = src.getD (8 * (16 + 24 * k) + q) 0 := by
  have hl : q < (challengeSlice src k).size := by rw [challengeSlice_size h]; exact hq
  have hi : 8 * (16 + 24 * k) + q < src.size := by omega
  simp only [Array.getD, hl, hi, ↓reduceDIte]
  change (challengeSlice src k)[q] = src[8 * (16 + 24 * k) + q]
  simp only [challengeSlice, Array.getElem_extract]

/-- The forwarded bits of a challenge are the bits that its limbs pack. -/
theorem beBits_forward (src : Array Nat) {k q : Nat} (h : 8 * (40 + 24 * k) ≤ src.size) (hq : q < 192) :
    (beBits (src.getD · 0) (24 * k + 32 - 8 * (2 - q / 64)) 8).getD (freeExp q) (0, 0) =
      (freeExp q, (challengeSlice src k).getD q 0) := by
  have he : freeExp q < 8 * 8 := freeExp_lt q
  rw [challengeSlice_get h hq]
  simp only [beBits, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range he, Option.map_some,
    Option.getD_some, beBits_index k hq]

/-- The bits of a state or a rate that hold its bytes spell the 24 bytes of its challenge `k`. -/
theorem forwardedBits_ok {cr : ClaimRec} {src : Array Nat} {k : Nat} {bytes : Spec.Bytes}
    (hlen : 40 + 24 * k ≤ bytes.length) (h : 8 * (40 + 24 * k) ≤ src.size)
    (hb : ∀ i < src.size, F.val c w (src.getD i 0) = ofBool (bitOf bytes i)) :
    (forwardedBits src k).length = 8 * (scalarBytes (Spec.Chain.challengeAt bytes k)).length ∧
      ∀ j < (forwardedBits src k).length, mval c F w tr cr ((forwardedBits src k).getD j default) =
        ofBool (bitOf (scalarBytes (Spec.Chain.challengeAt bytes k)) j) := by
  have hs : scalarBytes (Spec.Chain.challengeAt bytes k) = (bytes.drop (16 + 24 * k)).take 24 := by
    unfold Spec.Chain.challengeAt
    rw [show Spec.Chain.stateBytes - 24 = 16 from rfl]
    exact PcsUse.ChainBytes.scalarBytes_scalarOfBytes (by simp; omega)
  have hn : (forwardedBits src k).length = 192 := by simp [forwardedBits, challengeSlice_size h]
  rw [hs, hn]
  refine ⟨by simp; omega, fun j hj ↦ ?_⟩
  have hu : j < (challengeSlice src k).size := by rwa [challengeSlice_size h]
  have hg : (forwardedBits src k).getD j default = .forward ((challengeSlice src k).getD j 0) := by
    rw [List.getD_eq_getElem _ _ (by rw [hn]; exact hj)]
    simp [forwardedBits, Array.getD, hu]
  rw [hg, mval, challengeSlice_get h hj, hb _ (by omega)]
  unfold bitOf
  rw [getD_take_drop' _ (by omega), show (8 * (16 + 24 * k) + j) / 8 = 16 + 24 * k + j / 8 by omega,
    show (8 * (16 + 24 * k) + j) % 8 = j % 8 by omega]

theorem hashed_range {i len : Nat} (hh : ∀ k < len, tr.hashed.getD (i + k) false = true) (hl : 0 < len) :
    i + len ≤ tr.hashed.size := by
  have := getD_true_lt (hh (len - 1) (by omega)); omega

/-- An element chunk's five cases. -/
theorem chunkBits_elem (tr : Trace) (e x : Nat) :
    (∃ c0 c1 c2, tr.nodes.getD x default = .const c0 c1 c2 ∧
      chunkBits tr e (.elem x) = (constMBits ((elementWord ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩).drop 8), [])) ∨
    (∃ o, tr.nodes.getD x default = .input o 24 ∧ (∀ i < 24, tr.hashed.getD (o + i) false = true) ∧
      chunkBits tr e (.elem x) = (streamMBits o 24, [])) ∨
    (∃ h, tr.nodes.getD x default = .low h ∧
      chunkBits tr e (.elem x) = (forwardedBits (tr.digests.getD h #[]) 0, [])) ∨
    (∃ h k, tr.nodes.getD x default = .wide h k ∧
      chunkBits tr e (.elem x) = (forwardedBits (tr.rates.getD h #[]) k, [])) ∨
    chunkBits tr e (.elem x) = ((List.range 192).map (.free e ·), [x]) := by
  simp only [chunkBits]
  split
  next c0 c1 c2 h => exact Or.inl ⟨c0, c1, c2, h, rfl⟩
  next o h =>
    split
    next hall =>
      simp only [List.all_eq_true, List.mem_range] at hall
      exact Or.inr (Or.inl ⟨o, h, hall, rfl⟩)
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  next h he => exact Or.inr (Or.inr (Or.inl ⟨h, he, rfl⟩))
  next h k he => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, k, he, rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

/-- **A chunk's bits hold its bytes.** -/
theorem chunk_bits (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {cr : ClaimRec}
    {iv P : Spec.Bytes} {X : Array Value} {e : Nat} (ch : Chunk)
    (hXc : ∀ x < tr.nodes.size, (∀ j ∈ operandsOf (tr.nodes.getD x default), j < x) →
      X[x]! = Id.run ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P (streamOf c F tr w) X))
    (hnodes : ∀ x < tr.nodes.size, tr.live.getD x false = true → NodeOk (F.val c w) tr X x)
    (hx : ∀ x, ch = .elem x → x < tr.nodes.size ∧ sourceOk tr x = true)
    (hfree : ∀ e' < (chunkBits tr e ch).2.length, ∀ q < 192, mval c F w tr cr (.free (e + e') q) =
      ofBool (bitOf (scalarBytes (X[(chunkBits tr e ch).2.getD e' 0]!).toE) q))
    (hstream : ∀ k, MBit.stream k ∈ (chunkBits tr e ch).1 → tr.hashed.getD (k / 8) false = true) :
    (chunkBits tr e ch).1.length = 8 * (chunkBytes (streamOf c F tr w) X ch).length ∧
      ∀ j < (chunkBits tr e ch).1.length, mval c F w tr cr ((chunkBits tr e ch).1.getD j default) =
        ofBool (bitOf (chunkBytes (streamOf c F tr w) X ch) j) := by
  have hsl : ∀ y : E, (scalarBytes y).length = 24 := fun y ↦ by simp [scalarBytes, wordBe]
  have hst : ∀ a len, chunkBits tr e ch = (streamMBits a len, []) → ∀ k < 8 * len,
      tr.hashed.getD ((8 * a + k) / 8) false = true := fun a len h k hk ↦
    hstream _ (by rw [h]; simp only [streamMBits, List.mem_map, List.mem_range]; exact ⟨k, hk, rfl⟩)
  cases ch with
  | bytes b => exact constMBits_ok b
  | stream a len => exact streamMBits_ok hok hw hb a len (hst a len rfl)
  | elem x =>
    obtain ⟨hxs, hsrc⟩ := hx x rfl
    rcases chunkBits_elem tr e x with ⟨c0, c1, c2, hN, hcb⟩ | ⟨o, hN, hall, hcb⟩ |
        ⟨h, hN, hcb⟩ | ⟨h, k, hN, hcb⟩ | hcb
    · have hX : X[x]! = .elem ⟨⟨c0⟩, ⟨c1⟩, ⟨c2⟩⟩ := by rw [hXc x hxs (by simp [hN, operandsOf]), hN]; rfl
      rw [hcb]
      simp only [chunkBytes, hX]
      rw [elementWord_drop]
      exact constMBits_ok _
    · have hlen := hashed_range hall (by decide)
      have hX : X[x]! = .elem (inputOf (Spec.bytesAt (streamOf c F tr w) o 24) 24) := by
        rw [hXc x hxs (by simp [hN, operandsOf]), hN]; rfl
      have hB : scalarBytes (inputOf (Spec.bytesAt (streamOf c F tr w) o 24) 24) =
          ((streamOf c F tr w).drop o).take 24 := by
        rw [Base.Evm.bytesAt_eq (by rw [streamOf_length]; exact hlen)]
        exact PcsUse.ChainBytes.scalarBytes_scalarOfBytes (by simp [streamOf_length]; omega)
      rw [hcb]
      simp only [chunkBytes, hX, Value.toE, hB]
      exact streamMBits_ok hok hw hb o 24 (hst o 24 (by rw [hcb]))
    · simp only [sourceOk, hN, Bool.and_eq_true, decide_eq_true_eq] at hsrc
      obtain ⟨⟨hlt, hlive⟩, hhash⟩ := hsrc
      obtain ⟨hlen, hd, hbits, _⟩ := (hnodes h (hlt.trans hxs) hlive).hash hhash
      have hX : X[x]! = .elem (Spec.Chain.challengeAt (X[h]!).bytes 0) := by
        rw [hXc x hxs (by simp [hN, operandsOf, hlt]), hN]; rfl
      rw [hcb]
      simp only [chunkBytes, hX, Value.toE]
      exact forwardedBits_ok (by omega) (by omega) (fun i hi ↦ hbits i (by omega))
    · simp only [sourceOk, hN, Bool.and_eq_true, decide_eq_true_eq] at hsrc
      obtain ⟨⟨⟨hlt, hlive⟩, hhash⟩, _, hk, hrate⟩ := hsrc
      obtain ⟨hlen, _, _, _, hbits⟩ := (hnodes h (hlt.trans hxs) hlive).hash hhash
      have hX : X[x]! = .elem (Spec.Chain.challengeAt (X[h]!).bytes k) := by
        rw [hXc x hxs (by simp [hN, operandsOf, hlt]), hN]; rfl
      rw [hcb]
      simp only [chunkBytes, hX, Value.toE]
      exact forwardedBits_ok (by omega) hrate hbits
    · rw [hcb] at hfree ⊢
      refine ⟨by simp [chunkBytes, hsl], fun j hj ↦ ?_⟩
      simp only [List.length_map, List.length_range] at hj
      have := hfree 0 (by simp) j hj
      simp only [Nat.add_zero, List.getD_cons_zero] at this
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
        Option.getD_some, chunkBytes]
      exact this

theorem chunksBits_cons (tr : Trace) (ch : Chunk) (rest : List Chunk) (e : Nat) :
    chunksBits tr (ch :: rest) e =
      ((chunkBits tr e ch).1 ++ (chunksBits tr rest (e + (chunkBits tr e ch).2.length)).1,
        (chunkBits tr e ch).2 ++ (chunksBits tr rest (e + (chunkBits tr e ch).2.length)).2) := by
  simp only [chunksBits]

theorem list_getD_append_left {α : Type} (l l' : List α) (d : α) {j : Nat} (h : j < l.length) :
    (l ++ l').getD j d = l.getD j d := List.getD_append _ _ _ _ h

/-- **The chunks' bits hold their bytes.** -/
theorem chunks_bits (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {cr : ClaimRec}
    {iv P : Spec.Bytes} {X : Array Value}
    (hXc : ∀ x < tr.nodes.size, (∀ j ∈ operandsOf (tr.nodes.getD x default), j < x) →
      X[x]! = Id.run ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P (streamOf c F tr w) X))
    (hnodes : ∀ x < tr.nodes.size, tr.live.getD x false = true → NodeOk (F.val c w) tr X x) :
    ∀ (chunks : List Chunk) (e : Nat), (∀ x, Chunk.elem x ∈ chunks → x < tr.nodes.size ∧ sourceOk tr x = true) →
      (∀ e' < (chunksBits tr chunks e).2.length, ∀ q < 192, mval c F w tr cr (.free (e + e') q) =
        ofBool (bitOf (scalarBytes (X[(chunksBits tr chunks e).2.getD e' 0]!).toE) q)) →
      (∀ k, MBit.stream k ∈ (chunksBits tr chunks e).1 → tr.hashed.getD (k / 8) false = true) →
      (chunksBits tr chunks e).1.length = 8 * (chunks.flatMap (chunkBytes (streamOf c F tr w) X)).length ∧
        ∀ j < (chunksBits tr chunks e).1.length, mval c F w tr cr ((chunksBits tr chunks e).1.getD j default) =
          ofBool (bitOf (chunks.flatMap (chunkBytes (streamOf c F tr w) X)) j) := by
  intro chunks
  induction chunks with
  | nil => intro e _ _ _; simp [chunksBits]
  | cons ch rest ih =>
    intro e hx hfree hstream
    rw [chunksBits_cons] at hfree hstream ⊢
    simp only [List.length_append] at hfree
    obtain ⟨h1, h2⟩ := chunk_bits hok hw hb (cr := cr) (e := e) ch hXc hnodes (fun x hch ↦ hx x (by rw [hch]; simp))
      (fun e' he' q hq ↦ by
        have := hfree e' (by omega) q hq
        rwa [list_getD_append_left _ _ _ he'] at this)
      (fun k hk ↦ hstream k (List.mem_append_left _ hk))
    obtain ⟨h3, h4⟩ := ih (e + (chunkBits tr e ch).2.length) (fun x hxr ↦ hx x (List.mem_cons_of_mem _ hxr))
      (fun e' he' q hq ↦ by
        have := hfree ((chunkBits tr e ch).2.length + e') (by omega) q hq
        rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, ← Nat.add_assoc] at this)
      (fun k hk ↦ hstream k (List.mem_append_right _ hk))
    rw [List.flatMap_cons]
    refine ⟨by rw [List.length_append, List.length_append, h1, h3]; ring, fun j hj ↦ ?_⟩
    rw [Base.Keccak.bitOf_append]
    by_cases hj1 : j < (chunkBits tr e ch).1.length
    · rw [list_getD_append_left _ _ _ hj1, ite_eq_left (by omega)]
      exact h2 j hj1
    · rw [List.getD_append_right _ _ _ _ (by omega), ite_eq_right (by omega), ← h1]
      exact h4 _ (by simp at hj; omega)

/-- **A claim's free elements' bits hold their elements' bytes**: free element `e'`'s bit `q < 192` is bit `q` of the
bytes of node `frees[e']`'s element, on a satisfying witness whose zero ports carry zeros, each free check holding
and each live node its value. -/
theorem claimFree_bits (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {stop : Nat → Bool}
    {cr : ClaimRec} {frees : List Nat} (hfl : cr.free.length = frees.length)
    (hfr : ∀ p ∈ cr.free.zip frees, freeOk c F tr stop p.1 p.2 = true) (hz : ZeroPorts c w) {X : Array Value}
    (hnodes : ∀ x < tr.nodes.size, tr.live.getD x false = true → NodeOk (F.val c w) tr X x) :
    ∀ e' < frees.length, ∀ q < 192, mval c F w tr cr (.free (0 + e') q) =
      ofBool (bitOf (scalarBytes (X[frees.getD e' 0]!).toE) q) := by
  obtain ⟨hW, -⟩ := bitsCheck_spec hb
  intro e' he' q hq
  have hfe := hfr (cr.free[e']'(by omega), frees[e']) (List.mem_iff_getElem.mpr ⟨e', by simp; omega, by simp⟩)
  have hfo := hfe
  unfold freeOk at hfo
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, and_assoc] at hfo
  obtain ⟨_, _, hnh, hlv, hxs, _, _, _, _, _⟩ := hfo
  have := free_bits hok hw hfe hz hW ((hnodes _ hxs hlv).elem hnh) q hq
  simp only [mval, Nat.zero_add]
  rw [List.getD_eq_getElem _ _ he', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega),
    Option.getD_some]
  exact this

/-- **A claim's stream root is in the stream**: if the claim's first word reads the stream at `a`, its 40 bytes are
there, the last bit of the root being a message bit of the claim, and every such bit hashed. -/
theorem claimRoot_le {words : List Spec.Record.Word} {chunks : List Chunk}
    (hch : claimChunks tr.map words = some chunks)
    (hstream : ∀ k, MBit.stream k ∈ (chunksBits tr chunks 0).1 → tr.hashed.getD (k / 8) false = true) :
    ∀ a, words.head? = some (.stream a) → a + 40 ≤ (streamOf c F tr w).length := by
  intro a ha
  have hmem : MBit.stream (8 * a + 319) ∈ (chunksBits tr chunks 0).1 := by
    unfold claimChunks at hch
    split at hch
    next a' b rest =>
      simp only [List.head?_cons, Option.some.injEq, Spec.Record.Word.stream.injEq] at ha
      subst ha
      split at hch
      · simp only [Option.map_eq_some_iff] at hch
        obtain ⟨cs, _, rfl⟩ := hch
        rw [chunksBits_cons, chunksBits_cons]
        simp only [chunkBits, streamMBits, List.mem_append, List.mem_map, List.mem_range]
        exact Or.inr (Or.inl ⟨319, by decide, rfl⟩)
      · cases hch
    · simp at ha
    · cases hch
  have := getD_true_lt (hstream _ hmem)
  rw [streamOf_length]
  omega

/-- The bytes a hashed claim's message spells: `tag32("leanPCS-claim") ‖ claim`, the claim the graph run encodes. -/
def claimData (graph : Graph) (S : Spec.Bytes) (V : Array Value) (cr : ClaimRec) : Spec.Bytes :=
  Spec.Frame.tag32 Spec.Frame.claimTag ++ claimOfWords ((graph.calls.getD cr.call []).map (Word.bytes S V))

/-- **A hashed claim's message spells its claim**, on a satisfying witness whose zero ports carry zeros. -/
theorem claim_msg (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {insts : Array InstIO}
    {stop : Nat → Bool} {graph : Graph} {i : Nat} {cr : ClaimRec} (h : claimOk c F tr insts stop graph i cr = true)
    (hz : ZeroPorts c w) {iv P : Spec.Bytes} {X V : Array Value}
    (hXc : ∀ x < tr.nodes.size, (∀ j ∈ operandsOf (tr.nodes.getD x default), j < x) →
      X[x]! = Id.run ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P (streamOf c F tr w) X))
    (hnodes : ∀ x < tr.nodes.size, tr.live.getD x false = true → NodeOk (F.val c w) tr X x)
    (hXV : ∀ id, Spec.Record.Word.node id ∈ graph.calls.getD cr.call [] → X[tr.map.getD id 0]! = V[id]!) :
    cr.message.size = 8 * (claimData graph (streamOf c F tr w) V cr).length ∧
      ∀ j < cr.message.size, bitVal c F w (cr.message.getD j .zero) =
        ofBool (bitOf (claimData graph (streamOf c F tr w) V cr) j) := by
  unfold claimOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h4, _⟩, h⟩ := h
  split at h
  · cases h
  next chunks hch =>
    generalize hbf : chunksBits tr chunks 0 = bf at h
    obtain ⟨bits, frees⟩ := bf
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, and_assoc] at h
    obtain ⟨hsz, hfl, hmb, hfr, hel, _⟩ := h
    have hmb' : ∀ j < bits.length, mbitOk c F tr cr (cr.message.getD j .zero) (bits.getD j default) = true := by
      intro j hj
      have := hmb (bits[j], j) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hj]))
      rwa [List.getD_eq_getElem _ _ hj]
    have hstream : ∀ k, MBit.stream k ∈ bits → tr.hashed.getD (k / 8) false = true := by
      intro k hk
      obtain ⟨j, hj, hjk⟩ := List.getElem_of_mem hk
      have := hmb' j hj
      rw [List.getD_eq_getElem _ _ hj, hjk] at this
      simp only [mbitOk, Bool.and_eq_true] at this
      exact this.1
    have hfree := claimFree_bits hok hw hb hfl hfr hz hnodes
    have hx : ∀ x, Chunk.elem x ∈ chunks → x < tr.nodes.size ∧ sourceOk tr x = true := fun x hx ↦ by
      have := hel _ hx; simpa using this
    have hcb := chunks_bits hok hw hb (cr := cr) hXc hnodes chunks 0 hx (by rw [hbf]; exact hfree)
      (by rw [hbf]; exact hstream)
    rw [hbf] at hcb
    obtain ⟨hl, hbitsv⟩ := hcb
    have hroot := claimRoot_le (c := c) (F := F) (w := w) hch (by rw [hbf]; exact hstream)
    have hD := chunks_bytes tr.map (streamOf c F tr w) X V hXV h4 hch hroot
    rw [hD] at hl hbitsv
    refine ⟨by rw [hsz, hl]; rfl, fun j hj ↦ ?_⟩
    have hj' : j < bits.length := by rw [← hsz]; exact hj
    rw [mbitOk_val hok hw (hmb' j hj'), hbitsv j hj']
    rfl

end Pi2.Circuit

end
