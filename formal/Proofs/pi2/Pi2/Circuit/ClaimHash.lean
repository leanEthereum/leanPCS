module

public import Pi2.Circuit.ClaimSound

/-!
# π2's compiled circuit: a hashed claim's port carries `h40("leanPCS-claim", claim)`

`K320` in the circuit (`crates/leanvm/rec/src/circuit/keccak.rs`, `Sponge::k320`: two Keccak-256 chains on the message
and `0x00`, `0x01`) holds Spec's `K320` (`hash_bits`), and the claim's port packs its 40 bytes into five big-endian
words (`claimPort_limbs`): Spec's `h40("leanPCS-claim", claim)`, limb `l` its bytes `8l .. 8l + 8`.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Protocol.KeccakGkr
  Spec.Pi2 Spec.Pi2.Compile Lay

/-- **Keccak-256's digest bits** are the sponge's last state's. -/
theorem keccak256_bit (data : Spec.Bytes) {p : Nat} (hp : p < 256) :
    msgBit (Spec.keccak256 data) p = sbit (spongeAfter data (data.length / 136)) p := by
  rw [← keccakStateWith_eq]
  have e : Spec.keccak256 data = (List.range 4).flatMap fun i ↦
      wordBytes (Keccak.lane (Id.run (Spec.keccakStateWith Spec.keccakPerm data)) i) := rfl
  rw [e]
  unfold msgBit
  rw [flatMap_chunk_getD _ (fun _ ↦ rfl) 4 _ (by omega), wordBytes_bit _ (by omega) (Nat.mod_lt _ (by decide)), sbit_eq,
    show p / 8 / 8 = p / 64 by omega, show 8 * (p / 8 % 8) + p % 8 = p % 64 by omega]

theorem beWord_toNat_aux (B : Spec.Bytes) :
    ∀ acc : UInt64, acc.toNat < 2 ^ (64 - 8 * B.length) → B.length ≤ 8 →
      (B.foldl (fun (acc : UInt64) (b : UInt8) ↦ (acc <<< 8) ||| b.toUInt64) acc).toNat =
        B.foldl (fun acc b ↦ acc * 256 + b.toNat) acc.toNat := by
  induction B with
  | nil => intro acc _ _; rfl
  | cons b B ih =>
    intro acc hacc hlen
    simp only [List.length_cons] at hacc hlen
    rw [List.foldl_cons, List.foldl_cons]
    have hb := b.toNat_lt
    have hval : ((acc <<< 8) ||| b.toUInt64).toNat = acc.toNat * 256 + b.toNat := by
      rw [UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64,
        show (8 : UInt64).toNat % 64 = 8 from rfl, Nat.shiftLeft_eq,
        Nat.mod_eq_of_lt (by
          have : 2 ^ (64 - 8 * (B.length + 1)) * 2 ^ 8 ≤ 2 ^ 64 := by
            rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
          have := Nat.mul_lt_mul_of_pos_right hacc (by decide : 0 < 2 ^ 8)
          omega)]
      rw [Nat.or_comm, LeanVM.RpmVcv.or_mul_two_pow _ (by simpa using hb)]
      ring
    have hlt : ((acc <<< 8) ||| b.toUInt64).toNat < 2 ^ (64 - 8 * B.length) := by
      rw [hval]
      have h2 : 2 ^ (64 - 8 * (B.length + 1)) * 256 = 2 ^ (64 - 8 * B.length) := by
        rw [show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]; congr 1; omega
      have hb' : b.toNat < 256 := by simpa using hb
      calc acc.toNat * 256 + b.toNat < (acc.toNat + 1) * 256 := by rw [Nat.add_mul, Nat.one_mul]; omega
        _ ≤ 2 ^ (64 - 8 * (B.length + 1)) * 256 := Nat.mul_le_mul_right _ hacc
        _ = 2 ^ (64 - 8 * B.length) := h2
    rw [ih _ hlt (by omega), hval]

/-- **A big-endian word of at most 8 bytes is its number.** -/
theorem ofLane_beWord (B : Spec.Bytes) (hB : B.length ≤ 8) : K.ofLane (Spec.Pi1.beWord B) = K.ofBits (Spec.beNat B) := by
  unfold Spec.Pi1.beWord Spec.beNat K.ofBits
  congr 1
  apply UInt64.toNat_inj.mp
  rw [beWord_toNat_aux B 0 (by simp) hB, UInt64.toNat_ofNat']
  have gen : ∀ (L : List UInt8) (a : Nat),
      L.foldl (fun acc b ↦ acc * 256 + b.toNat) a < (a + 1) * 2 ^ (8 * L.length) := by
    intro L
    induction L with
    | nil => intro a; simp
    | cons b L ih =>
      intro a
      rw [List.foldl_cons]
      have h1 := ih (a * 256 + b.toNat)
      have hb := b.toNat_lt
      have h2 : (a * 256 + b.toNat + 1) * 2 ^ (8 * L.length) ≤ (a + 1) * 2 ^ (8 * (L.length + 1)) := by
        rw [show 8 * (L.length + 1) = 8 + 8 * L.length by ring, Nat.pow_add]
        have : a * 256 + b.toNat + 1 ≤ (a + 1) * 2 ^ 8 := by simp at hb ⊢; omega
        calc (a * 256 + b.toNat + 1) * 2 ^ (8 * L.length) ≤ (a + 1) * 2 ^ 8 * 2 ^ (8 * L.length) :=
              Nat.mul_le_mul_right _ this
          _ = (a + 1) * (2 ^ 8 * 2 ^ (8 * L.length)) := by ring
      simp only [List.length_cons]
      omega
  have hlt : B.foldl (fun acc b ↦ acc * 256 + b.toNat) 0 < 2 ^ 64 := by
    have := gen B 0
    have h3 : 2 ^ (8 * B.length) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Nat.mod_eq_of_lt hlt]
  rfl

theorem keccak256_length (data : Spec.Bytes) : (Spec.keccak256 data).length = 32 := rfl

/-- `k320 D` is `keccak256 (D ++ [0])` followed by 8 bytes of `keccak256 (D ++ [1])`. -/
theorem k320_eq (D : Spec.Bytes) :
    Spec.Frame.k320 D = Spec.keccak256 (D ++ [0]) ++ (Spec.keccak256 (D ++ [1])).take 8 := rfl

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K}

theorem getLast_getD (l : List Nat) {T : Nat} (hT : l.length = T) :
    l.getLast?.getD 0 = l.getD (T - 1) 0 := by
  rw [List.getLast?_eq_getElem?, hT, List.getD_eq_getElem?_getD]

/-- One `K320` chain's last outputs: the digest bits of Keccak-256 on its message. -/
theorem chain_digest (hok : F.ok c = true) (hw : Satisfied c w) {insts : Array InstIO}
    (hI : ∀ I ∈ insts, I.Sound c w) {ks : List Nat} {m : Array Bit} {D : Spec.Bytes}
    (hc : chainOk c F insts ks m 4 = true) (hsz : m.size = 8 * D.length)
    (hm : ∀ j < m.size, bitVal c F w (m.getD j .zero) = ofBool (msgBit D j)) :
    ∀ p < 256, push c w ((insts.getD (ks.getLast?.getD 0) default).outPos (p / 64) (p % 64)) =
      ofBool (msgBit (Spec.keccak256 D) p) := by
  intro p hp
  have hlen : ks.length = m.size / 1088 + 1 := by
    unfold chainOk at hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.1.1.1
  rw [getLast_getD ks hlen, Nat.add_sub_cancel,
    chain_sound hok hw hc hI hsz hm _ (by omega) (p / 64) (by omega) (fun _ ↦ by omega) (p % 64)
      (Nat.mod_lt _ (by decide)), keccak256_bit _ hp, show m.size / 1088 = D.length / 136 by omega, wordsOf,
    show 64 * (p / 64) + p % 64 = p by omega]

/-- **A hashed claim's hash bits are `K320`'s**, its message spelling `D`. -/
theorem hash_bits (hok : F.ok c = true) (hw : Satisfied c w) {insts : Array InstIO} (hI : ∀ I ∈ insts, I.Sound c w)
    {i : Nat} {cr : ClaimRec} (hh : hashOk c F insts i cr = true) {D : Spec.Bytes}
    (hsz : cr.message.size = 8 * D.length)
    (hm : ∀ j < cr.message.size, bitVal c F w (cr.message.getD j .zero) = ofBool (msgBit D j)) :
    ∀ p < 320, F.val c w (cr.hash.getD p 0) = ofBool (msgBit (Spec.Frame.k320 D) p) := by
  unfold hashOk at hh
  generalize k320Chains cr.perm cr.message.size = kk at hh
  obtain ⟨ks0, ks1⟩ := kk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, bne_iff_ne, ne_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, _⟩, hprod⟩, _⟩, _⟩, _⟩, _⟩ := hh
  have hmsg : ∀ (b : UInt8), (cr.message ++ constantBits [b]).size = 8 * (D ++ [b]).length ∧
      ∀ j < (cr.message ++ constantBits [b]).size, bitVal c F w ((cr.message ++ constantBits [b]).getD j .zero) =
        ofBool (msgBit (D ++ [b]) j) := fun b ↦
    msg_append hsz (constantBits_size _) hm (fun j hj ↦ constantBits_val _ (by rwa [constantBits_size] at hj))
  have d0 := chain_digest hok hw hI hc0 (hmsg 0).1 (hmsg 0).2
  have d1 := chain_digest hok hw hI hc1 (hmsg 1).1 (hmsg 1).2
  intro p hp
  obtain ⟨hpn, hpe⟩ := hprod p hp
  rw [val_of_producer hpe (by rw [← hpe]; exact hpn), k320_eq, msgBit_append, keccak256_length]
  by_cases h256 : p < 256
  · rw [ite_eq_left h256, ite_eq_left (show p < 8 * 32 by omega), d0 p h256]
  · rw [ite_eq_right h256, ite_eq_right (show ¬ p < 8 * 32 by omega), d1 (p - 256) (by omega)]
    unfold msgBit
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]

/-- **A hashed claim's port carries `K320`'s five big-endian words**, limb `l` its bytes `8l .. 8l + 8`. -/
theorem claimPort_limbs (hok : F.ok c = true) (hw : Satisfied c w) {insts : Array InstIO}
    {i : Nat} {cr : ClaimRec} (hh : hashOk c F insts i cr = true) {H : Spec.Bytes} (hH : H.length = 40)
    (hbits : ∀ p < 320, F.val c w (cr.hash.getD p 0) = ofBool (msgBit H p)) :
    ∀ l < 5, portLimb c w (portOf c (.claimHash i)) l = K.ofBits (Spec.beNat ((H.drop (8 * l)).take 8)) := by
  unfold hashOk at hh
  generalize k320Chains cr.perm cr.message.size = kk at hh
  obtain ⟨ks0, ks1⟩ := kk
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hl5⟩, hpack⟩, _⟩, hport⟩ := hh
  intro l hl
  rw [portLimbsOk_val hok hw hport l (by simp only [Array.length_toList, hl5]; exact hl), ← arr_getD_toList,
    packBytes_val hok hw (hpack l hl) (by omega) (fun p _ hp ↦ hbits p (by omega)),
    ofLane_beWord _ (by simp)]

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.hash_bits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.hash_bits

/-- info: 'Pi2.Circuit.claimPort_limbs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.claimPort_limbs
