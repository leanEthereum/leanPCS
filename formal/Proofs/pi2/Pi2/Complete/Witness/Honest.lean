module

public import Pi2.Complete.Witness.Sat

/-!
# π2's honest witness: what it holds

On the honest witness (`hwOf`), which satisfies the compiled circuit (`satisfied`), the flow's word of a value
(`Pi2.Circuit.Flow.val`) is the plan's word of it, for a value placed where the flow puts it or produced where it says
(`placed_val`, `produced_val`). So the statement port spells the public input (`statementBytes_honest`) and the
witness spells π1's stream (`streamOf_honest`), from the given words' checks.
-/

@[expose] public section

namespace Pi2.Complete

open LeanVM.Parameters Spec Spec.Pi2 Spec.Pi2.Compile Pi2.Circuit Lay

/-- **The plan's checks**, read. -/
structure PlanFacts (p : Plan) (F : Flow) (tr : Trace) (graph : Spec.Pi1.Graph) : Prop where
  rows : rowsOk p (rowsP p) (invRowP p) = true
  words : wordsOk p (givenMap p) = true
  slots : slotsOk p (rowsP p) (invRowP p) (endsP p) (givenMap p) = true
  reach : reachOk p (invRowP p) (endsP p) (sinvOf p.layout) = true
  stream : givensStreamOk p (invRowP p) (endsP p) (givenMap p) F tr = true
  public_ : givensPublicOk p (invRowP p) (endsP p) (givenMap p) F tr = true
  free : givensFreeOk p (rowsP p) (invRowP p) (endsP p) (givenMap p) F tr = true
  ports : portsKindOk p F tr graph = true
  one : oneOk p (invRowP p) (endsP p) (givenMap p) = true

/-- A plan passing `planCheck` has the plan's facts. -/
theorem planFacts_of {p : Plan} {F : Flow} {tr : Trace} {graph : Spec.Pi1.Graph} (h : planCheck p F tr graph = true) :
    PlanFacts p F tr graph := by
  unfold planCheck givensOk at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, ⟨⟨h5, h6⟩, h7⟩⟩, h8⟩, h9⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

section Honest

variable {p : Plan} {P S : Bytes} {F : Flow} {tr : Trace} {graph : Spec.Pi1.Graph}

/-- **A placed value's flow word is its plan word.** -/
theorem placed_val (hf : PlanFacts p F tr graph) (hok : F.ok p.layout = true) {u : Nat}
    (h : placedHere p (invRowP p) (endsP p) F u = true) : F.val p.layout (hwOf p P S) u = (p.words P S).getD u 0 := by
  have hsat := satisfied (P := P) (S := S) hf.rows hf.words hf.slots
  unfold placedHere Pi2.Sound.placedOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨-, ⟨hlt, hcell⟩, hu⟩, hpull⟩ := h
  rw [← hcell, ← F.val_holds p.layout hok hsat _ hlt (by rw [hcell]; exact hu), hcell]
  exact hwOf_some hf.rows hlt hpull hu

/-- **A produced value's flow word is its plan word.** -/
theorem produced_val (hf : PlanFacts p F tr graph) {u : Nat}
    (h : producedHere p (rowsP p) (invRowP p) (endsP p) (givenMap p) F u = true) :
    F.val p.layout (hwOf p P S) u = (p.words P S).getD u 0 := by
  unfold producedHere at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, bne_iff_ne] at h
  obtain ⟨⟨⟨hpr, hne⟩, hlt⟩, hm⟩ := h
  split at hm
  · rename_i Pl hfo
    unfold Flow.val
    rw [ite_eq_right (by simpa using hne), hpr]
    exact (produces_push hf.rows hf.words hlt hfo hm).symm
  · cases hm

/-- A given value's plan word. -/
theorem given_word {u : Nat} {g : Given} (hg : (givenMap p).get? u = some g) (hu : u < p.state.producer.size) :
    (p.words P S).getD u 0 = g.word P.toArray S.toArray (pushFold (stepWord p P.toArray S.toArray) u) := by
  rw [words_getD p P S hu, stepWord_some hg]

/-! ## Bits and bytes -/

theorem toArray_getD (B : Bytes) (i : Nat) : B.toArray.getD i 0 = B.getD i 0 := by
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getD_eq_getElem?_getD]

/-- The word of bit `i` of `n` is `ofBool (n.testBit i)`. -/
theorem ofBits_div_mod (n i : Nat) : K.ofBits (n / 2 ^ i % 2) = ofBool (n.testBit i) := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ i) with h | h <;> rw [h] <;> decide

/-- **A stream or public bit's word** is the bit. -/
theorem bitWord_eq (B : Bytes) (k : Nat) : bitWord B.toArray k = ofBool (msgBit B k) := by
  unfold bitWord msgBit
  rw [toArray_getD, ofBits_div_mod]

/-- Two byte strings of one length with the same bits are equal. -/
theorem bytes_eq_of_msgBit {X Y : Bytes} (hl : X.length = Y.length) (h : ∀ j < 8 * X.length, msgBit X j = msgBit Y j) :
    X = Y := by
  refine List.ext_getElem hl fun b h1 h2 ↦ uint8_ext_bits fun t ht ↦ ?_
  have := h (8 * b + t) (by omega)
  unfold msgBit at this
  rwa [show (8 * b + t) / 8 = b by omega, show (8 * b + t) % 8 = t by omega, List.getD_eq_getElem _ _ h1,
    List.getD_eq_getElem _ _ h2] at this

/-! ## The given words' checks, read -/

theorem givensPublicOk_spec (h : givensPublicOk p (invRowP p) (endsP p) (givenMap p) F tr = true) :
    ∀ j < 256, (givenMap p).get? (tr.publicSelf.getD j 0) = some (.publicBit j) ∧
      placedHere p (invRowP p) (endsP p) F (tr.publicSelf.getD j 0) = true := by
  unfold givensPublicOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  exact fun j hj ↦ h.2 j hj

theorem givensStreamOk_spec (h : givensStreamOk p (invRowP p) (endsP p) (givenMap p) F tr = true) :
    ∀ i < tr.hashed.size,
      (tr.hashed.getD i false = true → ∀ j < 8,
        (givenMap p).get? (tr.bitSelf.getD (8 * i + j) 0) = some (.streamBit (8 * i + j)) ∧
        placedHere p (invRowP p) (endsP p) F (tr.bitSelf.getD (8 * i + j) 0) = true) ∧
      (tr.hashed.getD i false = false → ∃ o, tr.nodes.getD ((freeOwner tr).getD i noneV) default = .input o 24 ∧
        o ≤ i ∧ i < o + 24 ∧ ∀ l < 3,
          (givenMap p).get? ((limbsOf tr ((freeOwner tr).getD i noneV)).getD l 0) = some (.limb o l) ∧
          placedHere p (invRowP p) (endsP p) F ((limbsOf tr ((freeOwner tr).getD i noneV)).getD l 0) = true) := by
  unfold givensStreamOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  intro i hi
  have hi' := h.2 i hi
  refine ⟨fun hh j hj ↦ ?_, fun hh ↦ ?_⟩
  · rw [ite_eq_left hh] at hi'
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at hi'
    exact hi' j hj
  · rw [ite_eq_right (by simp [hh])] at hi'
    split at hi'
    · rename_i o hn
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hi'
      exact ⟨o, hn, hi'.1.1.1, hi'.1.1.2, hi'.2⟩
    · cases hi'

/-! ## The statement and the stream -/

/-- **The statement port spells the public input** on the honest witness. -/
theorem statementBytes_honest (hf : PlanFacts p F tr graph) (hok : F.ok p.layout = true)
    (hb : bitsCheck p.layout F tr = true) (hstmt : stmtPortOk p.layout F tr = true) (hP : P.length = 32) :
    statementBytes p.layout (hwOf p P S) = P := by
  have hsat := satisfied (P := P) (S := S) hf.rows hf.words hf.slots
  have hpo := stmtPort_public hok hsat hb hstmt
  refine bytes_eq_of_msgBit (by rw [hpo.len, hP]) fun j hj ↦ ?_
  rw [hpo.len] at hj
  obtain ⟨hg, hpl⟩ := givensPublicOk_spec hf.public_ j (by omega)
  have e := hpo.bits j (by omega)
  have hu : tr.publicSelf.getD j 0 < p.state.producer.size := by
    unfold placedHere at hpl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl; exact hpl.1.1
  rw [placed_val hf hok hpl, given_word hg hu] at e
  change bitWord P.toArray j = _ at e
  rw [bitWord_eq] at e
  exact (ofBool_injective e).symm

/-- **The witness spells π1's stream**, a stream of the trace's length. -/
theorem streamOf_honest (hf : PlanFacts p F tr graph) (hok : F.ok p.layout = true) (hlen : S.length = tr.hashed.size) :
    streamOf p.layout F tr (hwOf p P S) = S := by
  have hspec := givensStreamOk_spec hf.stream
  refine List.ext_getElem (by rw [streamOf_length, hlen]) fun i h1 h2 ↦ ?_
  have hi : i < tr.hashed.size := by rwa [streamOf_length] at h1
  rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, streamOf_getD tr hi]
  unfold streamByte
  cases hh : tr.hashed.getD i false
  · obtain ⟨o, hn, hoi, hio, hl⟩ := (hspec i hi).2 hh
    simp only [Bool.false_eq_true, ↓reduceIte, hn]
    obtain ⟨hg, hpl⟩ := hl (2 - (i - o) / 8) (by omega)
    have hu : (limbsOf tr ((freeOwner tr).getD i noneV)).getD (2 - (i - o) / 8) 0 < p.state.producer.size := by
      unfold placedHere at hpl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl; exact hpl.1.1
    rw [placed_val hf hok hpl, given_word hg hu]
    change ((K.ofBits (beNat _)).lane >>> _).toUInt8 = _
    set B := (List.range 8).map fun j ↦ S.toArray.getD (o + 16 - 8 * (2 - (i - o) / 8) + j) 0
    have hB : B.length = 8 := by simp [B]
    have hx : (K.ofBits (beNat B)).lane = UInt64.ofNat (beNat B) := rfl
    rw [hx, ← wordBe_getD _ (Nat.mod_lt _ (by norm_num)), ← beBytes_eq_wordBe, Base.Evm.beBytes_beNat hB,
      List.getD_eq_getElem _ _ (by rw [hB]; exact Nat.mod_lt _ (by norm_num))]
    simp only [B, List.getElem_map, List.getElem_range, toArray_getD]
    congr 1
    omega
  · obtain hb := (hspec i hi).1 hh
    simp only [↓reduceIte]
    refine uint8_ext_bits fun t ht ↦ ?_
    rw [byteOf_testBit _ ht]
    obtain ⟨hg, hpl⟩ := hb t ht
    have hu : tr.bitSelf.getD (8 * i + t) 0 < p.state.producer.size := by
      unfold placedHere at hpl; simp only [Bool.and_eq_true, decide_eq_true_eq] at hpl; exact hpl.1.1
    rw [placed_val hf hok hpl, given_word hg hu]
    change toBool (bitWord S.toArray (8 * i + t)) = _
    rw [bitWord_eq, toBool_ofBool]
    unfold msgBit
    rw [show (8 * i + t) / 8 = i by omega, show (8 * i + t) % 8 = t by omega]

end Honest

end Pi2.Complete

end

/-- info: 'Pi2.Complete.placed_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.placed_val

/-- info: 'Pi2.Complete.produced_val' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.produced_val

/-- info: 'Pi2.Complete.statementBytes_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.statementBytes_honest

/-- info: 'Pi2.Complete.streamOf_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Complete.streamOf_honest
