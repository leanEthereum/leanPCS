module

public import Pi2.Circuit.Ports

/-!
# π2's compiled circuit: a hashed claim's message spells its claim

The chunks of a hashed claim (`claimChunks`) spell `tag32("leanPCS-claim") ‖ claim`, the claim as π1's graph run
encodes it (`chunks_bytes`: `Spec.Pi1.claimOfWords` of its words' bytes), the elements' values the expanded graph's;
and the message the circuit hashes holds those bytes' bits (`claim_msg`), chunk by chunk (`chunk_bits`): constant
bits, stream bits, an element's bits (constant, a hashed read's stream bits, or free bits whose packings its limbs
equal, `free_bits`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay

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

theorem restChunks_bytes (map : Array Nat) (S : Spec.Bytes) (X : Array Value) (V : Array Value)
    (hXV : ∀ id, X[map.getD id 0]! = V[id]!) :
    ∀ (rest : List Spec.Pi1.Word) (chunks : List Chunk), restChunks map rest = some chunks →
      chunks.flatMap (chunkBytes S X) = (rest.map (Word.bytes S V)).flatMap (·.drop 8) := by
  intro rest
  induction rest with
  | nil => intro chunks h; simp [restChunks] at h; subst h; rfl
  | cons w rest ih =>
    intro chunks h
    cases w with
    | const x =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih cs hcs]
      rfl
    | node id =>
      simp only [restChunks, Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, List.map_cons, ih cs hcs, chunkBytes, Word.bytes, hXV]
      simp
    | stream a => simp [restChunks] at h

/-- **A claim's chunks spell `tag32 ‖ claim`**, the claim π1's graph run encodes. -/
theorem chunks_bytes (map : Array Nat) (S : Spec.Bytes) (X V : Array Value) (hXV : ∀ id, X[map.getD id 0]! = V[id]!)
    {words : List Spec.Pi1.Word} (hw : 4 ≤ words.length) {chunks : List Chunk}
    (h : claimChunks map words = some chunks)
    (hroot : ∀ a, words.head? = some (.stream a) → a + 40 ≤ S.length) :
    chunks.flatMap (chunkBytes S X) =
      Spec.Frame.tag32 Spec.Frame.claimTag ++ claimOfWords (words.map (Word.bytes S V)) := by
  match words, hw, h, hroot with
  | w0 :: w1 :: w2 :: rest, hw, h, hroot =>
    have hn : (w0 :: w1 :: w2 :: rest).length - 4 = (rest.map (Word.bytes S V)).dropLast.length := by simp
    unfold claimChunks at h
    simp only [List.map_cons, claimOfWords]
    rw [List.append_assoc _ ((rest.map (Word.bytes S V)).dropLast.flatMap _), flatMap_drop_last]
    rw [hn] at h
    split at h
    · rename_i a b rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      split at h
      · rename_i hb
        subst hb
        simp only [Option.map_eq_some_iff] at h
        obtain ⟨cs, hcs, rfl⟩ := h
        have ha := hroot a rfl
        simp only [List.flatMap_cons, chunkBytes, restChunks_bytes map S X V hXV _ cs hcs, Word.bytes]
        have e1 : Spec.bytesAt S a 32 = (S.drop a).take 32 := bytesAt_eq S (by omega)
        have e2 : (Spec.bytesAt S (a + 32) 32).take 8 = (S.drop (a + 32)).take 8 := by
          unfold Spec.bytesAt
          rw [List.take_append_of_le_length (by simp; omega), List.take_take, Nat.min_eq_left (by omega)]
        have e3 : (S.drop a).take 40 = (S.drop a).take 32 ++ (S.drop (a + 32)).take 8 := by
          rw [show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop, Nat.add_comm]
        simp only [List.append_assoc, e1, e2, e3, List.map_cons, List.flatMap_cons]
        rfl
      · cases h
    · rename_i x y rest' heq
      simp only [List.cons.injEq] at heq
      obtain ⟨rfl, rfl, rfl⟩ := heq
      simp only [Option.map_eq_some_iff] at h
      obtain ⟨cs, hcs, rfl⟩ := h
      simp only [List.flatMap_cons, chunkBytes, restChunks_bytes map S X V hXV _ cs hcs, Word.bytes]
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

/-- Byte `p < 24` of an element's bytes: byte `p mod 8` of its limb `2 − p / 8`, big-endian. -/
theorem scalarBytes_bit (x : E) {q : Nat} (hq : q < 192) :
    msgBit (scalarBytes x) q =
      (if q / 64 = 0 then x.c2 else if q / 64 = 1 then x.c1 else x.c0).toBitVec.getLsbD (freeExp q) := by
  unfold msgBit scalarBytes freeExp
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
    · rw [ite_eq_right h0, ite_eq_right h1, List.getD_append_right _ _ _ _ (by simp [hl]; omega), List.length_append, hl, hl,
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
    ∀ q < 192, F.val c w (fe.bits.getD q 0) = ofBool (msgBit (scalarBytes v) q) := by
  unfold freeOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq, List.all_eq_true, List.mem_range,
    List.any_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hL3⟩, _⟩, _⟩, _⟩, hb192⟩, hs3⟩, hbits⟩, hsum⟩, J, hJ, hsrc, hpl⟩ := h
  have hbit : ∀ q < 192, F.val c w (fe.bits.getD q 0) = ofBool (toBool (F.val c w (fe.bits.getD q 0))) :=
    fun q hq ↦ val_ofBool_toBool hok hw (hbits q hq) hW
  -- Each limb is the packing of its free bits.
  have hlimb : ∀ li < 3, F.val c w ((limbsOf tr x).getD li 0) =
      ((((List.range 192).filter fun q ↦ 2 - q / 64 = li).map fun q ↦
        mono (freeExp q) * F.val c w (fe.bits.getD q 0))).sum := by
    intro li hli
    have h0 : F.val c w (fe.sum.getD li 0) = 0 := by
      have := portLimbsOk_val hok hw hpl li (by simp [hs3]; exact hli)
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
  · rename_i h0; exact (key 2 (by decide) (by omega)).symm
  · split
    · rename_i _ h1; exact (key 1 (by decide) (by omega)).symm
    · rename_i h0 h1; exact (key 0 (by decide) (by omega)).symm

end Pi2.Circuit

end
