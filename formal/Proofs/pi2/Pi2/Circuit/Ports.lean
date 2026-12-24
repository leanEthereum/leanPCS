module

public import Pi2.Circuit.Claims

/-!
# π2's compiled circuit: what the ports carry

On a satisfying witness: a port's limbs are its values' words (`portLimbsOk_val`); the statement port spells the
public input whose words are the statement limbs' and whose bits are the public bits (`stmtPort_public`).
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters Spec.Pi2 Spec.Pi2.Compile Lay

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K} {tr : Trace}

/-- **A port's limbs are its values' words.** -/
theorem portLimbsOk_val (hok : F.ok c = true) (hw : Satisfied c w) {J : Nat} {L : List Nat}
    (h : portLimbsOk c F J L = true) : ∀ l < L.length, portLimb c w J l = F.val c w (L.getD l 0) := by
  intro l hl
  unfold portLimbsOk at h
  rw [List.all_eq_true] at h
  have := h (L[l], l) (List.mem_zipIdx_iff_getElem?.mpr (by simp [List.getElem?_eq_getElem hl]))
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq] at this
  obtain ⟨⟨hq, hn⟩, hc⟩ := this
  unfold portLimb
  rw [show (c.ports.getD J default).position / width c * width c = portRow c J from rfl,
    F.val_holds c hok hw _ hq (by rw [hc]; exact hn), hc, List.getD_eq_getElem _ _ hl]

/-- Byte `q` of concatenated 8-byte chunks is byte `q % 8` of chunk `q / 8`. -/
theorem flatMap_chunk_getD (f : Nat → Spec.Bytes) (hf : ∀ l, (f l).length = 8) :
    ∀ (n q : Nat), q < 8 * n → ((List.range n).flatMap f).getD q 0 = (f (q / 8)).getD (q % 8) 0 := by
  intro n
  induction n with
  | zero => intro q hq; omega
  | succ n ih =>
    intro q hq
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    have hl : ((List.range n).flatMap f).length = 8 * n := by
      rw [List.length_flatMap]; simp [hf]; ring
    by_cases h : q < 8 * n
    · rw [List.getD_append _ _ _ _ (by omega), ih q h]
    · rw [List.getD_append_right _ _ _ _ (by omega), hl, show q / 8 = n by omega, show q - 8 * n = q % 8 by omega]

theorem flatMap_chunk_take (f : Nat → Spec.Bytes) (hf : ∀ l, (f l).length = 8) {n k : Nat} (hk : k < n) :
    (((List.range n).flatMap f).drop (8 * k)).take 8 = f k := by
  apply List.ext_getElem
  · simp [List.length_flatMap, hf]; omega
  · intro q h1 h2
    have hq : q < 8 := by simp at h1; omega
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, getD_take_drop' _ hq,
      flatMap_chunk_getD f hf n _ (by omega), show (8 * k + q) / 8 = k by omega, show (8 * k + q) % 8 = q by omega]

/-- `beBytes 8 n` has 8 bytes. -/
theorem beBytes8_length (n : Nat) : (Spec.beBytes 8 n).length = 8 := by simp [Spec.beBytes]

/-- Bit `t` of byte `q` of a word's 8 big-endian bytes is the word's bit `8 (7 − q) + t`. -/
theorem beBytes8_bit (x : K) {q t : Nat} (hq : q < 8) (ht : t < 8) :
    ((Spec.beBytes 8 x.lane.toNat).getD q 0).toNat.testBit t = x.toBitVec.getLsbD (8 * (7 - q) + t) := by
  rw [beBytes_eq_wordBe, UInt64.ofNat_toNat, wordBe_getD _ hq, shift_byte_bit _ (by omega) ht]
  rfl

/-- **The statement port spells a public input** whose words are the statement limbs' and whose bits are the public
bits. -/
theorem stmtPort_public (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true)
    (h : stmtPortOk c F tr = true) : PublicOk (F.val c w) tr (statementBytes c w) := by
  unfold stmtPortOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨⟨_, hs4⟩, hports⟩, hpack⟩ := h
  have hlimb : ∀ l < 4, portLimb c w (portOf c .statement) l = F.val c w (tr.statementLimb.getD l 0) := by
    intro l hl
    rw [portLimbsOk_val hok hw hports l (by simp only [Array.length_toList, hs4]; exact hl)]
    simp [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD]
  have hP : statementBytes c w = (List.range 4).flatMap fun l ↦
      Spec.beBytes 8 (F.val c w (tr.statementLimb.getD l 0)).lane.toNat := by
    unfold statementBytes
    apply List.flatMap_congr
    intro l hl
    rw [hlimb l (List.mem_range.mp hl)]
  have hf : ∀ l, (Spec.beBytes 8 (F.val c w (tr.statementLimb.getD l 0)).lane.toNat).length = 8 :=
    fun _ ↦ beBytes8_length _
  obtain ⟨hW, _, hps, _, _, hpub⟩ := bitsCheck_spec hb
  refine ⟨by rw [hP, List.length_flatMap]; simp [beBytes8_length], fun k hk ↦ by rw [hP, flatMap_chunk_take _ hf hk], ?_⟩
  intro j hj
  -- The limb's bits are the public bits.
  have hbit : ∀ k < 4, ∀ e < 64, (F.val c w (tr.statementLimb.getD k 0)).toBitVec.getLsbD e =
      toBool (F.val c w (tr.publicSelf.getD (8 * (8 * k + 8 - 1 - e / 8) + e % 8) 0)) := by
    intro k hk e he
    rw [packEq_val hok hw (hpack k hk), beBits_eq, List.map_map]
    have : ((List.range (8 * 8)).map ((fun t ↦ mono t.1 * F.val c w t.2) ∘
        fun e ↦ (e, tr.publicSelf.getD (8 * (8 * k + 8 - 1 - e / 8) + e % 8) 0))) =
        (List.range 64).map fun e ↦ mono e *
          ofBool (toBool (F.val c w (tr.publicSelf.getD (8 * (8 * k + 8 - 1 - e / 8) + e % 8) 0))) := by
      apply List.map_congr_left
      intro e he'
      simp only [Function.comp_apply]
      rw [← val_ofBool_toBool hok hw (hpub _ (by simp at he'; omega)).1 hW]
    rw [this, sum_bits_bit _ (le_refl 64), decide_eq_true he, Bool.true_and]
  rw [val_ofBool_toBool hok hw (hpub j hj).1 hW, hP]
  congr 1
  unfold msgBit
  rw [flatMap_chunk_getD _ hf 4 _ (by omega), beBytes8_bit _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
    hbit (j / 8 / 8) (by omega) _ (by omega)]
  congr 3
  omega

/-- The ports' hypothesis of the end fact: zero and padding ports carry zero limbs. -/
def ZeroPorts (c : Layout.Circuit) (w : Nat → K) : Prop :=
  ∀ J < c.ports.length, ∀ l < 3, ((c.ports.getD J default).source = .zero ∨ (c.ports.getD J default).source = .pad) →
    portLimb c w J l = 0

/-- **π1's zero checks hold** on the expanded graph's values: each zero check's image is `0`, given the zero ports
zero and every live node holding its value. -/
theorem zeroPorts_sound (hok : F.ok c = true) (hw : Satisfied c w) {graph : Spec.Pi1.Graph}
    (hz : zeroPortsOk c F tr graph = true) (hzp : ZeroPorts c w) {iv P S : Spec.Bytes} {X : Array Spec.Pi1.Value}
    (hX : ∀ x < tr.nodes.size, operandsOf (tr.nodes.getD x default) = [] → X[x]! = Id.run
      ((tr.nodes.getD x default).evalWith Spec.keccakPerm default iv P S X))
    (hn : ∀ x < tr.nodes.size, tr.live.getD x false = true → NodeOk (F.val c w) tr X x) :
    ∀ id ∈ graph.zero, (X[tr.map.getD id 0]!).toE = 0 := by
  intro id hid
  unfold zeroPortsOk at hz
  rw [List.all_eq_true] at hz
  have h := hz id hid
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨_, h⟩ := h
  generalize hx : tr.map.getD id 0 = x at h
  generalize hN : tr.nodes.getD x default = n at h
  cases n with
  | const a b c' =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hxs⟩ := h
    rw [hX x hxs (by rw [hN]; rfl), hN, ha, hb, hc]
    rfl
  | _ =>
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, List.mem_range,
      beq_iff_eq] at h
    obtain ⟨⟨⟨hnh, hlive⟩, hxs⟩, J, hJ, hsrc, hpl⟩ := h
    have hok' := hn x hxs hlive
    unfold NodeOk at hok'
    rw [hN, hnh] at hok'
    simp only [Bool.false_eq_true, ↓reduceIte] at hok'
    obtain ⟨hL, hE⟩ := hok'
    have hv := portLimbsOk_val hok hw hpl
    have h0 : ∀ l < 3, F.val c w ((limbsOf tr x).getD l 0) = 0 := fun l hl ↦ by
      have := hv l (by simp only [Array.length_toList, hL]; exact hl)
      rw [← arr_getD_toList, hzp J hJ l hl (Or.inl hsrc)] at this
      exact this.symm
    rw [← hE, h0 0 (by decide), h0 1 (by decide), h0 2 (by decide)]
    rfl

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.stmtPort_public' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.stmtPort_public

/-- info: 'Pi2.Circuit.zeroPorts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.zeroPorts_sound
