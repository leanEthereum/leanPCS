module

public import Pi2.Circuit.Words
import Pi1.Complete.Sync
import Base.Evm.Words

/-!
# π2's compiled circuit: every live node holds its value

`nodes_ok`: on a satisfying witness, every live node of the expanded graph holds its value on the public input `P`
and the stream the witness spells (`streamOf`): an element node's limbs its element's limbs, a seed's or a hash's
digest (and rate) bits its rate's bits (`NodeOk`). By induction over the nodes, each case a lemma below; the public
input's facts (`P`'s words are the statement limbs', its bits the public bits') are the statement port's, proved where
the ports are.
-/

@[expose] public section

namespace Pi2.Circuit

open LeanVM.Parameters LeanVM.Semantics Spec.Pi1 Spec.Pi2 Spec.Pi2.Compile Lay

/-- **An element held by three limbs.** -/
def ElemOk (bv : Nat → K) (L : Array Nat) (x : E) : Prop :=
  L.size = 3 ∧ (⟨bv (L.getD 0 0), bv (L.getD 1 0), bv (L.getD 2 0)⟩ : E) = x

/-- **A rate held by digest (and rate) bits**: 136 bytes; 256 digest bits, as many rate bits as there are. -/
def HashOk (bv : Nat → K) (d r : Array Nat) (bytes : Spec.Bytes) : Prop :=
  bytes.length = 136 ∧ d.size = 256 ∧ (∀ i < 256, bv (d.getD i 0) = ofBool (msgBit bytes i)) ∧
    r.size ≤ 1088 ∧ (∀ i < r.size, bv (r.getD i 0) = ofBool (msgBit bytes i))

/-- **Node `id` holds its value** `X[id]`. -/
def NodeOk (bv : Nat → K) (tr : Trace) (X : Array Value) (id : Nat) : Prop :=
  if isHashNode (tr.nodes.getD id default) then
    HashOk bv (tr.digests.getD id #[]) (tr.rates.getD id #[]) (X[id]!).bytes
  else ElemOk bv (limbsOf tr id) (X[id]!).toE

/-- In the default graph (no kernels), a node reads exactly its operands. -/
theorem nodeReads_default (n : Spec.Pi1.Node) : nodeReads default n = operandsOf n := by
  cases n <;> rfl

variable {c : Layout.Circuit} {F : Flow} {w : Nat → K}

/-! ## Element cases -/

/-- `linAll` of a value evaluates to that value's word. -/
theorem linAll_val (hok : F.ok c = true) (hw : Satisfied c w) (u : Nat) :
    (linAll c F u).eval (F.val c w) = F.val c w u := Flow.linOf_eval hok hw _ _ _

/-- A value recognised by `zeroVal` has word `0`. -/
theorem zeroVal_val (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} (h : zeroVal c F u = true) :
    F.val c w u = 0 := by
  unfold zeroVal at h
  rw [← linAll_val hok hw, linEq_eval h, LinForm.eval_ofConst]

theorem linEq_const (hok : F.ok c = true) (hw : Satisfied c w) {u : Nat} {k : K}
    (h : linEq (linAll c F u) (.ofConst k) = true) : F.val c w u = k := by
  rw [← linAll_val hok hw, linEq_eval h, LinForm.eval_ofConst]

/-- `linE` of a value, with any stop set, evaluates to that value's word. -/
theorem linE_val (hok : F.ok c = true) (hw : Satisfied c w) (stop : Nat → Bool) (u : Nat) :
    (linE c F stop u).eval (F.val c w) = F.val c w u := Flow.linOf_eval hok hw _ _ _

theorem linR_val (hok : F.ok c = true) (hw : Satisfied c w) (stop : Nat → Bool) (u : Nat) :
    (linR c F stop u).eval (F.val c w) = F.val c w u := by
  unfold linR
  split
  · simp
  · exact linE_val hok hw stop u

/-- A sum's limbs. -/
theorem add_limbs (hok : F.ok c = true) (hw : Satisfied c w) {stop : Nat → Bool} {L A B : Array Nat}
    (h : ∀ l < 3, linEq (linE c F stop (L.getD l 0)) ((LinForm.atom (A.getD l 0)).add (.atom (B.getD l 0))) = true)
    {x y : E} (hx : ElemOk (F.val c w) A x) (hy : ElemOk (F.val c w) B y) (hL : L.size = 3) :
    ElemOk (F.val c w) L (x + y) := by
  have e : ∀ l < 3, F.val c w (L.getD l 0) = F.val c w (A.getD l 0) + F.val c w (B.getD l 0) := fun l hl ↦ by
    rw [← linE_val hok hw stop, linEq_eval (h l hl), LinForm.eval_add, LinForm.eval_atom, LinForm.eval_atom]
  refine ⟨hL, ?_⟩
  rw [← hx.2, ← hy.2, e 0 (by decide), e 1 (by decide), e 2 (by decide)]
  rfl

theorem mulPoly_sem (l b : Nat) (hb : b + 6 ≤ 64) (f : Nat → K) :
    (mulPoly l b).sem f = match l with
      | 0 => f b * f (b + 3) + f (b + 1) * f (b + 5) + f (b + 2) * f (b + 4)
      | 1 => f b * f (b + 4) + f (b + 1) * f (b + 3) + f (b + 1) * f (b + 5) + f (b + 2) * f (b + 4) +
          f (b + 2) * f (b + 5)
      | _ => f b * f (b + 5) + f (b + 1) * f (b + 4) + f (b + 2) * f (b + 3) + f (b + 2) * f (b + 5) := by
  have hq : ∀ (p : PolyBuilder) (i j : Nat), i < 3 → j < 3 →
      (p.quadratic (b + i) (b + 3 + j) 1).sem f = p.sem f + f (b + i) * f (b + 3 + j) := by
    intro p i j hi hj
    rw [sem_quadratic _ _ _ _ _ (by unfold linearKey; omega), ofLane_one, one_mul]
  match l with
  | 0 =>
    simp only [mulPoly]
    rw [hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide)]
    show (PolyBuilder.mk []).sem f + _ + _ + _ = _
    rw [sem_empty, zero_add]
    ring_nf
  | 1 =>
    simp only [mulPoly]
    rw [hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide),
      hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide)]
    show (PolyBuilder.mk []).sem f + _ + _ + _ + _ + _ = _
    rw [sem_empty, zero_add]
    ring_nf
  | l + 2 =>
    simp only [mulPoly]
    rw [hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide), hq _ _ _ (by decide) (by decide),
      hq _ _ _ (by decide) (by decide)]
    show (PolyBuilder.mk []).sem f + _ + _ + _ + _ = _
    rw [sem_empty, zero_add]
    ring_nf

/-- `E`'s product on limbs. -/
theorem eMul_limbs (a0 a1 a2 b0 b1 b2 : K) :
    (⟨a0, a1, a2⟩ * ⟨b0, b1, b2⟩ : E) =
      ⟨a0 * b0 + a1 * b2 + a2 * b1, a0 * b1 + a1 * b0 + a1 * b2 + a2 * b1 + a2 * b2,
        a0 * b2 + a1 * b1 + a2 * b0 + a2 * b2⟩ := by
  show E.mul _ _ = _
  unfold E.mul
  simp only
  congr 1 <;> ring

/-- A product's limbs: an `e-mul` unit's. -/
theorem mul_limbs (hok : F.ok c = true) (hw : Satisfied c w) {stop : Nat → Bool} {L A B : Array Nat}
    (h : eMulOk c F stop L A B = true) {x y : E} (hx : ElemOk (F.val c w) A x) (hy : ElemOk (F.val c w) B y)
    (hL : L.size = 3) : ElemOk (F.val c w) L (x * y) := by
  unfold eMulOk at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp, hb6⟩, hW⟩, hl⟩, hcells⟩ := h
  generalize hP : F.producerOf (L.getD 0 0) = p at *
  have hwpos := width_pos c
  -- Each cell of the unit holds its operand's limb.
  have hcell : ∀ i < 6, F.val c w (F.cellAt (p - p % width c + (p % width c + i))) =
      F.val c w (if i < 3 then A.getD i 0 else B.getD (i - 3) 0) := by
    intro i hi
    obtain ⟨⟨_, _⟩, he⟩ := hcells i hi
    rw [← Nat.add_assoc, ← linR_val hok hw stop, linEq_eval he, LinForm.eval_atom]
  have hval : ∀ l < 3, F.val c w (L.getD l 0) =
      (mulPoly l (p % width c)).sem (fun r ↦ F.val c w (F.cellAt (p - p % width c + r))) := by
    intro l hl3
    obtain ⟨⟨⟨⟨hpl, hps⟩, hf⟩, hk⟩, hr⟩ := hl l hl3
    have hpn : F.producerOf (L.getD l 0) ≠ noneV := by
      rw [hpl]; intro h0
      have := ((F.ok_iff c).mp hok).1
      omega
    have hrow' : (p + l) / width c * width c = p - p % width c := by
      have hd := Nat.div_add_mod p (width c)
      have h1 : (p + l) / width c = p / width c := by
        apply Nat.div_eq_of_lt_le
        · rw [Nat.mul_comm]; omega
        · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
      rw [h1, Nat.mul_comm]; omega
    have hrow : F.producerOf (L.getD l 0) / width c * width c = p - p % width c := by rw [hpl, hrow']
    have hv := F.val_produced c hok hw hpn (by rw [hpl]; exact hf) (fun r hr' ↦ by
      obtain ⟨h1, h2⟩ := hr r hr'
      obtain ⟨⟨hs, hne⟩, _⟩ := hcells (r - p % width c) (by omega)
      rw [hrow]
      refine ⟨by rw [show p - p % width c + r = p - p % width c + p % width c + (r - p % width c) by omega]; exact hs,
        by rw [show p - p % width c + r = p - p % width c + p % width c + (r - p % width c) by omega]; exact hne⟩)
    rw [hv, hpl, hk, add_zero, build_eval, hrow']
  have hb : p % width c + 6 ≤ 64 := by omega
  have f0 : F.val c w (F.cellAt (p - p % width c + p % width c)) = F.val c w (A.getD 0 0) := by
    have := hcell 0 (by decide); simpa using this
  have f := fun i (hi : i < 6) ↦ hcell i hi
  refine ⟨hL, ?_⟩
  rw [← hx.2, ← hy.2, eMul_limbs, hval 0 (by decide), hval 1 (by decide), hval 2 (by decide),
    mulPoly_sem _ _ hb, mulPoly_sem _ _ hb, mulPoly_sem _ _ hb]
  simp only [f0, f 1 (by decide), f 2 (by decide), f 3 (by decide), f 4 (by decide), f 5 (by decide)]
  simp

/-! ## Reads, statement words, challenges -/

theorem sub_slice (S : Spec.Bytes) (o a n m : Nat) (h : a + n ≤ m) :
    (((S.drop o).take m).drop a).take n = (S.drop (o + a)).take n := by
  rw [List.drop_take, List.take_take, List.drop_drop, Nat.min_eq_left (by omega), Nat.add_comm]

/-- Within bounds, `bytesAt S o n` is `S` with `o` bytes dropped and `n` taken. -/
theorem bytesAt_eq (S : Spec.Bytes) {o n : Nat} (h : o + n ≤ S.length) : Spec.bytesAt S o n = (S.drop o).take n := by
  unfold Spec.bytesAt
  rw [show n - (S.length - o) = 0 by omega, List.replicate_zero, List.append_nil]

variable {tr : Trace}

/-- **A packing of the stream's hashed bytes is their word.** -/
theorem pack_stream (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {u first n : Nat}
    (h : packBytes c F u tr.bitSelf first n = true)
    (hr : ∀ i, first ≤ i → i < first + n → i < tr.hashed.size ∧ tr.hashed.getD i false = true)
    (hn : first + n ≤ tr.hashed.size) :
    F.val c w u = K.ofLane (Spec.Pi1.beWord (((streamOf c F tr w).drop first).take n)) :=
  packBytes_val hok hw h (by rw [streamOf_length]; exact hn) fun p hp1 hp2 ↦ by
    have := streamOf_bit hok hw hb (hr (p / 8) (by omega) (by omega)).1 (hr (p / 8) (by omega) (by omega)).2
      (j := p % 8) (Nat.mod_lt _ (by decide))
    rwa [Nat.div_add_mod] at this

/-- **A hashed read's limbs hold its element.** -/
theorem input_hashed (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {L : Array Nat}
    {offset len : Nat} (hlen : offset + len ≤ tr.hashed.size)
    (hh : ∀ i < len, tr.hashed.getD (offset + i) false = true) (hL : L.size = 3)
    (hpack : (if len = 24 then
          packBytes c F (L.getD 0 0) tr.bitSelf (offset + 16) 8 && packBytes c F (L.getD 1 0) tr.bitSelf (offset + 8) 8 &&
            packBytes c F (L.getD 2 0) tr.bitSelf offset 8
        else if len = 16 then
          packBytes c F (L.getD 0 0) tr.bitSelf (offset + 8) 8 && packBytes c F (L.getD 1 0) tr.bitSelf offset 8 &&
            zeroVal c F (L.getD 2 0)
        else
          decide (1 ≤ len) && packBytes c F (L.getD 0 0) tr.bitSelf offset len && zeroVal c F (L.getD 1 0) &&
            zeroVal c F (L.getD 2 0)) = true) :
    ElemOk (F.val c w) L (inputOf (Spec.bytesAt (streamOf c F tr w) offset len) len) := by
  have hS : offset + len ≤ (streamOf c F tr w).length := by rw [streamOf_length]; exact hlen
  have hr : ∀ a n, offset ≤ a → a + n ≤ offset + len → ∀ i, a ≤ i → i < a + n →
      i < tr.hashed.size ∧ tr.hashed.getD i false = true := fun a n h1 h2 i hi1 hi2 ↦
    ⟨by omega, by have := hh (i - offset) (by omega); rwa [Nat.add_sub_cancel' (by omega)] at this⟩
  rw [bytesAt_eq _ hS]
  unfold inputOf
  refine ⟨hL, ?_⟩
  split
  · rename_i h24
    subst h24
    simp only [ite_true, Bool.and_eq_true] at hpack
    obtain ⟨⟨h0, h1⟩, h2⟩ := hpack
    rw [pack_stream hok hw hb h0 (hr _ _ (by omega) (by omega)) (by omega),
      pack_stream hok hw hb h1 (hr _ _ (by omega) (by omega)) (by omega),
      pack_stream hok hw hb h2 (hr _ _ (by omega) (by omega)) (by omega)]
    unfold scalarOfBytes eNew
    rw [sub_slice _ _ _ _ _ (by omega), sub_slice _ _ _ _ _ (by omega), List.take_take, Nat.min_eq_left (by omega)]
  · rename_i h24
    rw [ite_eq_right h24] at hpack
    split
    · rename_i h16
      subst h16
      simp only [ite_true, Bool.and_eq_true] at hpack
      obtain ⟨⟨h0, h1⟩, h2⟩ := hpack
      rw [pack_stream hok hw hb h0 (hr _ _ (by omega) (by omega)) (by omega),
        pack_stream hok hw hb h1 (hr _ _ (by omega) (by omega)) (by omega), zeroVal_val hok hw h2]
      unfold rootHeadOfBytes eNew
      rw [sub_slice _ _ _ _ _ (by omega), List.take_take, Nat.min_eq_left (by omega)]
      rfl
    · rename_i h16
      rw [ite_eq_right h16] at hpack
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpack
      obtain ⟨⟨⟨_, h0⟩, h1⟩, h2⟩ := hpack
      rw [pack_stream hok hw hb h0 (hr _ _ (by omega) (by omega)) (by omega), zeroVal_val hok hw h1,
        zeroVal_val hok hw h2]
      rfl

theorem take8_wordBe (S : Spec.Bytes) {a : Nat} (x : UInt64) (ha : a + 8 ≤ S.length)
    (h : ∀ q < 8, S.getD (a + q) 0 = (x >>> (8 * (7 - q)).toUInt64).toUInt8) :
    (S.drop a).take 8 = Spec.Pi1.wordBe x := by
  apply List.ext_getElem
  · simp [Spec.Pi1.wordBe]; omega
  · intro q h1 h2
    have hq : q < 8 := by simp at h1; omega
    rw [← List.getD_eq_getElem _ 0 h1, ← List.getD_eq_getElem _ 0 h2, getD_take_drop' _ hq, h q hq,
      wordBe_getD _ hq]

/-- **A read never hashed holds the element its free limbs spell** (the stream owns its bytes from them). -/
theorem input_free {id offset : Nat} (hlen : offset + 24 ≤ tr.hashed.size)
    (hq : ∀ q < 24, tr.hashed.getD (offset + q) false = false ∧ (freeOwner tr).getD (offset + q) noneV = id)
    (hn : tr.nodes.getD id default = .input offset 24) (hL : (limbsOf tr id).size = 3) :
    ElemOk (F.val c w) (limbsOf tr id) (inputOf (Spec.bytesAt (streamOf c F tr w) offset 24) 24) := by
  have hS : offset + 24 ≤ (streamOf c F tr w).length := by rw [streamOf_length]; exact hlen
  have hbyte : ∀ q < 24, (streamOf c F tr w).getD (offset + q) 0 =
      ((F.val c w ((limbsOf tr id).getD (2 - q / 8) 0)).lane >>> (8 * (7 - q % 8)).toUInt64).toUInt8 := by
    intro q hq'
    rw [streamOf_getD tr (by omega)]
    unfold streamByte
    rw [(hq q hq').1, (hq q hq').2]
    simp only [Bool.false_eq_true, ↓reduceIte, hn, Nat.add_sub_cancel_left]
  have hw0 := take8_wordBe (streamOf c F tr w) (a := offset + 16) (F.val c w ((limbsOf tr id).getD 0 0)).lane
    (by omega) fun q hq' ↦ by
      rw [Nat.add_assoc, hbyte _ (by omega), show (16 + q) / 8 = 2 by omega, show (16 + q) % 8 = q by omega]
  have hw1 := take8_wordBe (streamOf c F tr w) (a := offset + 8) (F.val c w ((limbsOf tr id).getD 1 0)).lane
    (by omega) fun q hq' ↦ by
      rw [Nat.add_assoc, hbyte _ (by omega), show (8 + q) / 8 = 1 by omega, show (8 + q) % 8 = q by omega]
  have hw2 := take8_wordBe (streamOf c F tr w) (a := offset) (F.val c w ((limbsOf tr id).getD 2 0)).lane
    (by omega) fun q hq' ↦ by
      rw [hbyte _ (by omega), show q / 8 = 0 by omega, show q % 8 = q by omega]
  rw [bytesAt_eq _ hS]
  refine ⟨hL, ?_⟩
  unfold inputOf scalarOfBytes eNew
  simp only [ite_true]
  rw [sub_slice _ _ _ _ _ (by omega), sub_slice _ _ _ _ _ (by omega), List.take_take, Nat.min_eq_left (by omega),
    hw0, hw1, hw2, Pi1.Complete.beWord_wordBe, Pi1.Complete.beWord_wordBe, Pi1.Complete.beWord_wordBe]

/-- **A statement word's limbs hold it**, the public input's words being the statement limbs'. -/
theorem statement_ok (hok : F.ok c = true) (hw : Satisfied c w) {L : Array Nat} {k : Nat} (hk : k < 4)
    (hL : L.size = 3) (h0 : L.getD 0 0 = tr.statementLimb.getD k 0) (h1 : zeroVal c F (L.getD 1 0) = true)
    (h2 : zeroVal c F (L.getD 2 0) = true) {P : Spec.Bytes}
    (hP : (P.drop (8 * k)).take 8 = Spec.beBytes 8 (F.val c w (tr.statementLimb.getD k 0)).lane.toNat) :
    ElemOk (F.val c w) L ((publicWords P).toArray[k]!) := by
  refine ⟨hL, ?_⟩
  have e : (publicWords P).toArray[k]! = eK (beWord ((P.drop (8 * k)).take 8)) := by
    unfold publicWords
    rw [getElem!_pos _ k (by simp; omega)]
    simp
  rw [e, hP, beBytes_eq_wordBe, UInt64.ofNat_toNat, Pi1.Complete.beWord_wordBe, h0, zeroVal_val hok hw h1, zeroVal_val hok hw h2]
  rfl

/-- **A challenge's limbs hold it**: bytes `8 + 24k .. 32 + 24k` of its rate, packed from the bits holding them. -/
theorem challenge_ok (hok : F.ok c = true) (hw : Satisfied c w) {L bits : Array Nat} {bytes : Spec.Bytes} {k : Nat}
    (hL : L.size = 3) (hlen : 32 + 24 * k ≤ bytes.length)
    (hbits : ∀ p < 8 * (32 + 24 * k), F.val c w (bits.getD p 0) = ofBool (msgBit bytes p))
    (h : ∀ i < 3, packBytes c F (L.getD i 0) bits (24 * k + 24 - 8 * i) 8 = true) :
    ElemOk (F.val c w) L (challengeAt bytes k) := by
  have hv : ∀ i < 3, F.val c w (L.getD i 0) =
      K.ofLane (beWord ((bytes.drop (24 * k + 24 - 8 * i)).take 8)) := fun i hi ↦
    packBytes_val hok hw (h i hi) (by omega) fun p _ hp ↦ hbits p (by omega)
  refine ⟨hL, ?_⟩
  rw [hv 0 (by decide), hv 1 (by decide), hv 2 (by decide)]
  unfold challengeAt scalarOfBytes eNew
  rw [sub_slice _ _ _ _ _ (by omega), sub_slice _ _ _ _ _ (by omega), List.take_take, Nat.min_eq_left (by omega),
    show 24 * k + 24 - 8 * 0 = 8 + 24 * k + 16 by omega, show 24 * k + 24 - 8 * 1 = 8 + 24 * k + 8 by omega,
    show 24 * k + 24 - 8 * 2 = 8 + 24 * k by omega]

theorem mask32_bit (j : Nat) : (0xFFFFFFFF : UInt64).toBitVec.getLsbD j = decide (j < 32) := by
  rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec, show (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 from rfl,
    Nat.testBit_two_pow_sub_one]

/-- **A narrow challenge's limbs hold it**: its top limb the digest's bytes `12 .. 16`. -/
theorem narrow_ok (hok : F.ok c = true) (hw : Satisfied c w) {L bits : Array Nat} {bytes : Spec.Bytes}
    (hL : L.size = 3) (hlen : 32 ≤ bytes.length)
    (hbits : ∀ p < 256, F.val c w (bits.getD p 0) = ofBool (msgBit bytes p))
    (h0 : packBytes c F (L.getD 0 0) bits 24 8 = true) (h1 : packBytes c F (L.getD 1 0) bits 16 8 = true)
    (h2 : packBytes c F (L.getD 2 0) bits 12 4 = true) :
    ElemOk (F.val c w) L (narrow (challengeAt bytes 0)) := by
  have v0 := packBytes_val hok hw h0 (by omega) fun p _ hp ↦ hbits p (by omega)
  have v1 := packBytes_val hok hw h1 (by omega) fun p _ hp ↦ hbits p (by omega)
  have v2 := packBytes_val hok hw h2 (by omega) fun p _ hp ↦ hbits p (by omega)
  refine ⟨hL, ?_⟩
  rw [v0, v1, v2]
  unfold narrow challengeAt scalarOfBytes eNew
  simp only
  rw [sub_slice _ _ _ _ _ (by omega), sub_slice _ _ _ _ _ (by omega), List.take_take, Nat.min_eq_left (by omega)]
  congr 2
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [UInt64.toBitVec_and, BitVec.getLsbD_and, mask32_bit j, beWord_bit _ hj, beWord_bit _ hj]
  have l1 : ((bytes.drop 12).take 4).length = 4 := by simp; omega
  have l2 : ((bytes.drop (8 + 0)).take 8).length = 8 := by simp; omega
  rw [l1, l2]
  by_cases hj32 : j < 32
  · simp only [hj32, decide_true, show j < 8 * 8 by omega, Bool.true_and, Bool.and_true]
    unfold byteBit
    rw [getD_take_drop' _ (by omega), getD_take_drop' _ (by omega),
      show 12 + (4 - 1 - j / 8) = 8 + 0 + (8 - 1 - j / 8) by omega]
  · simp [hj32]

/-! ## Bit fields -/

/-- If `f` is false on the list away from `e0`, the XOR of `f` over a duplicate-free list is `f e0` when `e0` is in it,
  false otherwise. -/
theorem foldr_xor_single (f : Nat → Bool) (e0 : Nat) :
    ∀ l : List Nat, l.Nodup → (∀ e ∈ l, e ≠ e0 → f e = false) →
      l.foldr (fun e acc ↦ f e ^^ acc) false = (decide (e0 ∈ l) && f e0) := by
  intro l
  induction l with
  | nil => simp
  | cons x rest ih =>
    intro hnd hf
    rw [List.foldr_cons, ih (List.nodup_cons.mp hnd).2 (fun e he ↦ hf e (List.mem_cons_of_mem _ he))]
    by_cases hx : x = e0
    · subst hx
      have : x ∉ rest := (List.nodup_cons.mp hnd).1
      simp [this]
    · rw [hf x (List.mem_cons_self) hx]
      simp [List.mem_cons, Ne.symm hx]

theorem mask_bit (width : Nat) {j : Nat} (hj : j < 64) :
    (if width ≥ 64 then (0 : UInt64) - 1 else ((1 : UInt64) <<< width.toUInt64) - 1).toBitVec.getLsbD j =
      (decide (64 ≤ width) || decide (j < width)) := by
  split
  · rename_i h
    rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec, show ((0 : UInt64) - 1).toNat = 2 ^ 64 - 1 from rfl,
      Nat.testBit_two_pow_sub_one]
    simp [h, hj]
  · rename_i h
    have hw' : (width.toUInt64).toNat = width := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
    have h1 : ((1 : UInt64) <<< width.toUInt64).toNat = 2 ^ width := by
      rw [UInt64.toNat_shiftLeft, hw', Nat.mod_eq_of_lt (by omega : width < 64), UInt64.toNat_one, Nat.one_shiftLeft,
        Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    rw [← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_sub_of_le _ _ (by
      rw [UInt64.le_iff_toNat_le, h1, UInt64.toNat_one]; exact Nat.one_le_two_pow), h1, UInt64.toNat_one,
      Nat.testBit_two_pow_sub_one]
    simp [show ¬ 64 ≤ width by omega]

theorem inputOf_c0_bit (b : Spec.Bytes) (len : Nat) (hb : b.length = len) {j : Nat} (hj : j < 64) :
    (inputOf b len).c0.toBitVec.getLsbD j = (decide (j < 8 * len) && byteBit b (len - 1 - j / 8) (j % 8)) := by
  unfold inputOf
  split
  · rename_i h24
    subst h24
    unfold scalarOfBytes eNew
    simp only [K.toBitVec_ofLane]
    rw [beWord_bit _ hj]
    have hl : ((b.drop 16).take 8).length = 8 := by simp; omega
    rw [hl]
    simp only [show j < 8 * 8 by omega, show j < 8 * 24 by omega, decide_true, Bool.true_and]
    unfold byteBit
    rw [getD_take_drop' _ (by omega), show 16 + (8 - 1 - j / 8) = 24 - 1 - j / 8 by omega]
  · split
    · rename_i _ h16
      subst h16
      unfold rootHeadOfBytes eNew
      simp only [K.toBitVec_ofLane]
      rw [beWord_bit _ hj]
      have hl : ((b.drop 8).take 8).length = 8 := by simp; omega
      rw [hl]
      simp only [show j < 8 * 8 by omega, show j < 8 * 16 by omega, decide_true, Bool.true_and]
      unfold byteBit
      rw [getD_take_drop' _ (by omega), show 8 + (8 - 1 - j / 8) = 16 - 1 - j / 8 by omega]
    · unfold eK eNew
      simp only [K.toBitVec_ofLane]
      rw [beWord_bit _ hj, hb]

theorem shiftRight_bit (x : UInt64) {s : Nat} (hs : s < 64) (j : Nat) :
    (x >>> s.toUInt64).toBitVec.getLsbD j = x.toBitVec.getLsbD (s + j) := by
  have h' : (s.toUInt64).toNat = s := UInt64.toNat_ofNat_of_lt' (by unfold UInt64.size; omega)
  rw [← BitVec.testBit_toNat, ← BitVec.testBit_toNat, UInt64.toNat_toBitVec, UInt64.toNat_toBitVec,
    UInt64.toNat_shiftRight, h', Nat.mod_eq_of_lt hs, Nat.testBit_shiftRight]

/-- A term `x^k · b` (or `0`), bit `j`. -/
theorem term_bit (P : Prop) [Decidable P] {k : Nat} (hk : P → k < 64) (β : Bool) (j : Nat) :
    (if P then mono k * ofBool β else 0).toBitVec.getLsbD j = (decide P && decide (j = k) && β) := by
  split
  · rename_i hp
    cases β
    · simp
    · simp [mono_bit (hk hp) j, hp]
  · rename_i hp
    simp [hp]

/-- **A bit field's limb holds it**: the packed bits of the field, of a hashed read. -/
theorem bits_ok (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {L : Array Nat}
    {offset len shift width : Nat} (hL : L.size = 3) (h1 : zeroVal c F (L.getD 1 0) = true)
    (h2 : zeroVal c F (L.getD 2 0) = true) (hlen : offset + len ≤ tr.hashed.size)
    (hh : ∀ i < len, tr.hashed.getD (offset + i) false = true) (hs : shift < 64)
    (hc : shift + width ≤ 64 ∨ 8 * len ≤ 64)
    (hp : packEq c F (L.getD 0 0) (fieldBits tr offset len shift width) = true) :
    ElemOk (F.val c w) L (eBits (inputOf (Spec.bytesAt (streamOf c F tr w) offset len) len) shift width) := by
  have hS : offset + len ≤ (streamOf c F tr w).length := by rw [streamOf_length]; exact hlen
  set_option linter.unusedVariables false in
  have hβ : ∀ e < 8 * len, F.val c w (tr.bitSelf.getD (8 * (offset + len - 1 - e / 8) + e % 8) 0) =
      ofBool (byteBit ((streamOf c F tr w).drop offset |>.take len) (len - 1 - e / 8) (e % 8)) := by
    intro e he
    have hi := hh (len - 1 - e / 8) (by omega)
    rw [show offset + (len - 1 - e / 8) = offset + len - 1 - e / 8 by omega] at hi
    rw [streamOf_bit hok hw hb (by omega) hi (Nat.mod_lt _ (by decide))]
    unfold msgBit byteBit
    rw [getD_take_drop' _ (by omega), show (8 * (offset + len - 1 - e / 8) + e % 8) / 8 = offset + (len - 1 - e / 8) by omega,
      show (8 * (offset + len - 1 - e / 8) + e % 8) % 8 = e % 8 by omega]
  rw [bytesAt_eq _ hS]
  generalize hB : ((streamOf c F tr w).drop offset).take len = B at hβ
  have hBl : B.length = len := by rw [← hB]; simp; omega
  -- The limb as a sum over the read's exponents.
  have hv0 : F.val c w (L.getD 0 0) = ((List.range (8 * len)).map fun e ↦
      if shift ≤ e ∧ e < shift + width then
        mono (e - shift) * F.val c w (tr.bitSelf.getD (8 * (offset + len - 1 - e / 8) + e % 8) 0)
      else 0).sum := by
    rw [packEq_val hok hw hp]
    unfold fieldBits
    rw [beBits_eq, List.filterMap_map]
    apply sum_filterMap
    intro e
    simp only [Function.comp_apply]
    split
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [Option.elim, hcond]
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      simp [Option.elim, hcond]
  have hv : F.val c w (L.getD 0 0) = ((List.range (8 * len)).map fun e ↦
      if shift ≤ e ∧ e < shift + width then mono (e - shift) * ofBool (byteBit B (len - 1 - e / 8) (e % 8))
      else 0).sum := by
    rw [hv0]
    congr 1
    apply List.map_congr_left
    intro e he
    rw [List.mem_range] at he
    split
    · rw [hβ e he]
    · rfl
  refine ⟨hL, ?_⟩
  unfold eBits eK eNew
  rw [zeroVal_val hok hw h1, zeroVal_val hok hw h2]
  congr 1
  rw [hv]
  apply K.eq_of_bits
  intro j hj
  have hk : ∀ e < 8 * len, shift ≤ e ∧ e < shift + width → e - shift < 64 := fun e he hc' ↦ by omega
  rw [toBitVec_sum, List.foldr_map, K.toBitVec_ofLane, UInt64.toBitVec_and, BitVec.getLsbD_and, mask_bit _ hj,
    shiftRight_bit _ hs]
  rw [foldr_xor_single (fun e ↦ (if shift ≤ e ∧ e < shift + width then
      mono (e - shift) * ofBool (byteBit B (len - 1 - e / 8) (e % 8)) else 0).toBitVec.getLsbD j) (shift + j) _
      List.nodup_range (fun e he hne ↦ by
        rw [List.mem_range] at he
        rw [term_bit _ (hk e he)]
        by_cases hP : shift ≤ e ∧ e < shift + width
        · simp [hP, show ¬ j = e - shift by omega]
        · simp [hP])]
  rw [term_bit _ (fun _ ↦ by omega)]
  simp only [List.mem_range, Nat.add_sub_cancel_left]
  by_cases h64 : shift + j < 64
  · rw [show (inputOf B len).c0.lane.toBitVec = (inputOf B len).c0.toBitVec from rfl, inputOf_c0_bit B len hBl h64]
    by_cases hA : shift + j < 8 * len <;> by_cases hW : j < width <;> by_cases hW64 : 64 ≤ width <;>
      first | (exfalso; omega) | simp [hA, hW, hW64]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]
    by_cases hA : shift + j < 8 * len <;> by_cases hW : j < width <;>
      first | (exfalso; omega) | simp [hA, hW]

/-! ## Keccak-256 calls -/

/-- A value with producer slot `p` holds the push of `p`. -/
theorem val_of_producer {u p : Nat} (h1 : F.producerOf u = p) (h2 : p ≠ noneV) : F.val c w u = push c w p := by
  unfold Flow.val
  rw [h1, ite_eq_right (by simpa using h2)]

variable {insts : Array InstIO}

/-- **A checked Keccak-256 call holds its rate**: on a satisfying witness whose message values hold `data`'s bits,
the call's digest (and rate) bits are those of Spec's sponge's rate on `data`. -/
theorem call_ok (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w) {id : Nat}
    {msg : Array Bit} (h : callOk c F tr insts id msg = true) {data : Spec.Bytes} (hlen : msg.size = 8 * data.length)
    (hmsg : ∀ j < msg.size, bitVal c F w (msg.getD j .zero) = ofBool (msgBit data j)) :
    HashOk (F.val c w) (tr.digests.getD id #[]) (tr.rates.getD id #[])
      (Spec.rateBytes (Id.run (Spec.keccakStateWith Spec.keccakPerm data))) := by
  unfold callOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, List.mem_range, bne_iff_ne,
    ne_eq] at h
  obtain ⟨⟨⟨⟨⟨hchain, hd⟩, hr⟩, hr64⟩, hdp⟩, hrp⟩ := h
  have hcs := chain_sound hok hw hchain hI hlen hmsg
  have hT : msg.size / 1088 = data.length / 136 := by omega
  rw [keccakStateWith_eq]
  -- The last instance's outputs.
  have hout : ∀ i, i / 64 < max 4 ((tr.rates.getD id #[]).size / 64) → i < 1088 →
      push c w ((insts.getD (tr.perm.getD id 0 + (msg.size / 1088 + 1) - 1) default).outPos (i / 64) (i % 64)) =
        ofBool (msgBit (Spec.rateBytes (spongeAfter data (data.length / 136))) i) := by
    intro i hi hi'
    have := hcs (msg.size / 1088) (by omega) (i / 64) (by omega) (fun _ ↦ hi) (i % 64) (Nat.mod_lt _ (by decide))
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega), Option.map_some,
      Option.getD_some] at this
    rw [show tr.perm.getD id 0 + (msg.size / 1088 + 1) - 1 = tr.perm.getD id 0 + msg.size / 1088 by omega, this,
      hT, msgBit_rateBytes _ hi', wordsOf, show 64 * (i / 64) + i % 64 = i by omega]
  refine ⟨Base.Evm.length_rateBytes _, hd, fun i hi ↦ ?_, by omega, fun i hi ↦ ?_⟩
  · rw [val_of_producer (hdp i hi).2 (by rw [← (hdp i hi).2]; exact (hdp i hi).1)]
    exact hout i (by omega) (by omega)
  · rw [val_of_producer (hrp i hi).2 (by rw [← (hrp i hi).2]; exact (hrp i hi).1)]
    exact hout i (by have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_of_mod_eq_zero hr64) hi; omega) (by omega)

/-! ## Messages -/

theorem array_getD_append {α : Type} (A B : Array α) (j : Nat) (d : α) :
    (A ++ B).getD j d = if j < A.size then A.getD j d else B.getD (j - A.size) d := by
  simp only [Array.getD_eq_getD_getElem?]
  split
  · rw [Array.getElem?_append_left (by omega)]
  · rw [Array.getElem?_append_right (by omega)]

/-- `constantBits B` holds `8` bits a byte of `B`. -/
theorem constantBits_size (B : Spec.Bytes) : (constantBits B).size = 8 * B.length := by
  unfold constantBits
  simp only [List.size_toArray, List.length_flatMap]
  have : ∀ b : UInt8, (byteBits b).length = 8 := fun b ↦ by simp [byteBits]
  simp only [this, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- Bit `i` of `constantBits B` has the value of bit `i` of `B`. -/
theorem constantBits_val (B : Spec.Bytes) {i : Nat} (hi : i < 8 * B.length) :
    bitVal c F w ((constantBits B).getD i .zero) = ofBool (msgBit B i) := by
  rw [constantBits_getD B hi]
  cases msgBit B i <;> rfl

/-- **Messages concatenate**: two messages holding two byte strings' bits hold their concatenation's. -/
theorem msg_append {A B : Array Bit} {DA DB : Spec.Bytes} (hA : A.size = 8 * DA.length)
    (hB : B.size = 8 * DB.length)
    (hA' : ∀ j < A.size, bitVal c F w (A.getD j .zero) = ofBool (msgBit DA j))
    (hB' : ∀ j < B.size, bitVal c F w (B.getD j .zero) = ofBool (msgBit DB j)) :
    (A ++ B).size = 8 * (DA ++ DB).length ∧
      ∀ j < (A ++ B).size, bitVal c F w ((A ++ B).getD j .zero) = ofBool (msgBit (DA ++ DB) j) := by
  refine ⟨by simp [hA, hB]; ring, fun j hj ↦ ?_⟩
  rw [array_getD_append, msgBit_append]
  rw [Array.size_append] at hj
  by_cases h1 : j < A.size
  · rw [ite_eq_left h1, ite_eq_left (by omega)]
    exact hA' j h1
  · rw [ite_eq_right h1, ite_eq_right (by omega), hA]
    exact hB' _ (by omega)

/-- **The public input's facts the statement port gives**: 32 bytes, its words the statement limbs', its bits the
public bits'. -/
structure PublicOk (bv : Nat → K) (tr : Trace) (P : Spec.Bytes) : Prop where
  len : P.length = 32
  words : ∀ k < 4, (P.drop (8 * k)).take 8 = Spec.beBytes 8 (bv (tr.statementLimb.getD k 0)).lane.toNat
  bits : ∀ j < 256, bv (tr.publicSelf.getD j 0) = ofBool (msgBit P j)

/-! ## Hash nodes -/

/-- **A digest's bits hold its rate's first 32 bytes**: `256` bits, each that of the 32 bytes. -/
theorem digest_msgBits {d : Array Nat} {B : Spec.Bytes} (hl : B.length = 136) (hd : d.size = 256)
    (hdig : ∀ i < 256, F.val c w (d.getD i 0) = ofBool (msgBit B i)) :
    (d.map Bit.v).size = 8 * (B.take 32).length ∧
      ∀ j < (d.map Bit.v).size, bitVal c F w ((d.map Bit.v).getD j .zero) = ofBool (msgBit (B.take 32) j) := by
  refine ⟨by simp [hd, hl], fun j hj ↦ ?_⟩
  rw [Array.size_map, hd] at hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some,
    Option.getD_some]
  show F.val c w _ = _
  have := hdig j hj
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at this
  rw [this]
  unfold msgBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]

/-- **The stream's message bits hold its bytes `f .. t`**: `8 (t - f)` bits, each that of the stream's bytes there,
every byte of them hashed. -/
theorem stream_msgBits (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {f t : Nat}
    (htn : t ≤ tr.hashed.size) (hhash : ∀ i < t - f, tr.hashed.getD (f + i) false = true) :
    (((List.range (8 * (t - f))).map fun k ↦ streamMsgBit tr (8 * f + k)).toArray).size =
        8 * (((streamOf c F tr w).drop f).take (t - f)).length ∧
      ∀ j < (((List.range (8 * (t - f))).map fun k ↦ streamMsgBit tr (8 * f + k)).toArray).size,
        bitVal c F w ((((List.range (8 * (t - f))).map fun k ↦ streamMsgBit tr (8 * f + k)).toArray).getD j .zero) =
          ofBool (msgBit (((streamOf c F tr w).drop f).take (t - f)) j) := by
  refine ⟨by simp [streamOf_length]; omega, fun j hj ↦ ?_⟩
  simp only [List.size_toArray, List.length_map, List.length_range] at hj
  rw [Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range hj,
    Option.map_some, Option.getD_some]
  have := streamMsgBit_val hok hw hb (i := f + j / 8) (j := j % 8) (by omega) (hhash (j / 8) (by omega))
    (Nat.mod_lt _ (by decide))
  rw [show 8 * (f + j / 8) + j % 8 = 8 * f + j by omega] at this
  rw [this]
  unfold msgBit
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega),
    List.getElem?_drop, show (8 * f + j) / 8 = f + j / 8 by omega, show (8 * f + j) % 8 = j % 8 by omega]

/-- **The seed holds its rate**: Keccak-256's on `π1`'s name, the IV and the public input `P`, the call's message being
the name's and the IV's constant bits and the copies of the public bits. -/
theorem seed_ok (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w)
    (hb : bitsCheck c F tr = true) {id : Nat} {iv P : Spec.Bytes} (hP : PublicOk (F.val c w) tr P)
    (hpc : tr.publicCopy.size = 256)
    (hcall : callOk c F tr insts id (constantBits pi1Name ++ constantBits iv ++ tr.publicCopy.map Bit.v) = true) :
    HashOk (F.val c w) (tr.digests.getD id #[]) (tr.rates.getD id #[])
      (Spec.rateBytes (Id.run (Spec.keccakStateWith Spec.keccakPerm (Spec.Pi1.name ++ iv ++ P)))) := by
  obtain ⟨_, _, _, _, _, hpub⟩ := bitsCheck_spec hb
  have hC : ∀ j < (tr.publicCopy.map Bit.v).size, bitVal c F w ((tr.publicCopy.map Bit.v).getD j .zero) =
      ofBool (msgBit P j) := by
    intro j hj
    rw [Array.size_map, hpc] at hj
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_eq_getElem (by omega), Option.map_some,
      Option.getD_some, ← hP.bits j hj]
    have e : tr.publicCopy[j]'(by omega) = tr.publicCopy.getD j 0 := by
      simp [Array.getD, show j < tr.publicCopy.size by omega]
    show F.val c w _ = _
    rw [e, ← linAll_val hok hw, linEq_eval (hpub j hj).2, LinForm.eval_atom]
  obtain ⟨h12s, h12⟩ := msg_append (c := c) (F := F) (w := w) (constantBits_size _) (constantBits_size _)
    (fun j hj ↦ constantBits_val _ (by rwa [constantBits_size] at hj))
    (fun j hj ↦ constantBits_val _ (by rwa [constantBits_size] at hj)) (DA := pi1Name) (DB := iv)
  obtain ⟨hs, hm⟩ := msg_append h12s (by rw [Array.size_map, hpc, hP.len]) h12 hC
  exact call_ok hok hw hI hcall hs hm

/-- **A hash node holds its rate**: Keccak-256's on its state node's first 32 bytes `B.take 32` and the stream's bytes
`f .. t`, the call's message being the state's digest bits and the stream's bits there, all hashed. -/
theorem hash_ok (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w)
    (hb : bitsCheck c F tr = true) {id st f t : Nat} {r : Array Nat} {B : Spec.Bytes}
    (hst : HashOk (F.val c w) (tr.digests.getD st #[]) r B) (htn : t ≤ tr.hashed.size)
    (hhash : ∀ i < t - f, tr.hashed.getD (f + i) false = true)
    (hcall : callOk c F tr insts id ((tr.digests.getD st #[]).map Bit.v ++
      ((List.range (8 * (t - f))).map fun k ↦ streamMsgBit tr (8 * f + k)).toArray) = true) :
    HashOk (F.val c w) (tr.digests.getD id #[]) (tr.rates.getD id #[])
      (Spec.rateBytes (Id.run (Spec.keccakStateWith Spec.keccakPerm
        (B.take 32 ++ ((streamOf c F tr w).drop f).take (t - f))))) := by
  obtain ⟨hl, hd, hdig, -⟩ := hst
  obtain ⟨hA, hA'⟩ := digest_msgBits hl hd hdig
  obtain ⟨hB, hB'⟩ := stream_msgBits hok hw hb htn hhash
  obtain ⟨hs, hm⟩ := msg_append hA hB hA' hB'
  exact call_ok hok hw hI hcall hs hm

/-! ## Every live node holds its value -/

/-- Inside bounds, an array's `getD` with the default is its entry. -/
theorem getD_eq_getElem' {α : Type} [Inhabited α] (A : Array α) {i : Nat} (h : i < A.size) :
    A.getD i default = A[i] := by
  simp [Array.getD, h]

/-- **A node's value is its evaluation** on the nodes' values, its operands being before it. -/
theorem valuesOf_getD {iv P S : Spec.Bytes} {id : Nat} (hid : id < tr.nodes.size)
    (hops : ∀ j ∈ operandsOf (tr.nodes.getD id default), j < id) :
    (valuesOf default tr.nodes iv P S)[id]! =
      Id.run ((tr.nodes.getD id default).evalWith Spec.keccakPerm default iv P S (valuesOf default tr.nodes iv P S)) := by
  rw [getD_eq_getElem' _ hid]
  refine valuesOf_get _ _ _ _ _ hid fun a ha ↦ ?_
  rw [nodeReads_default, ← getD_eq_getElem' _ hid] at ha
  exact hops a ha

/-- A checked node's operands are before it and live. -/
theorem nodeCheck_operands {stop : Nat → Bool} {iv : Spec.Bytes} {id : Nat}
    (hc : nodeCheck c F tr insts stop iv id = true) :
    ∀ j ∈ operandsOf (tr.nodes.getD id default), j < id ∧ tr.live.getD j false = true := by
  dsimp only [nodeCheck] at hc
  rw [Bool.and_eq_true, List.all_eq_true] at hc
  intro j hj
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hc.1 j hj

/-- An operand that is a hash node holds its rate (`NodeOk` there is `HashOk`). -/
theorem NodeOk.hash {bv : Nat → K} {X : Array Value} {j : Nat} (h : NodeOk bv tr X j)
    (hj : isHashNode (tr.nodes.getD j default) = true) :
    HashOk bv (tr.digests.getD j #[]) (tr.rates.getD j #[]) (X[j]!).bytes := by
  unfold NodeOk at h
  rwa [hj, ite_eq_left rfl] at h

/-- An operand that is not a hash node holds its element (`NodeOk` there is `ElemOk`). -/
theorem NodeOk.elem {bv : Nat → K} {X : Array Value} {j : Nat} (h : NodeOk bv tr X j)
    (hj : isHashNode (tr.nodes.getD j default) = false) : ElemOk bv (limbsOf tr j) (X[j]!).toE := by
  unfold NodeOk at h
  rw [hj] at h
  simpa only [Bool.false_eq_true, ↓reduceIte] using h

/-- **A live hash node holds its rate**, the step of `nodes_ok` at the seed or a hash: given its check and its
operands holding their values. -/
theorem hashNode_ok (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w)
    (hb : bitsCheck c F tr = true) {stop : Nat → Bool} {iv P : Spec.Bytes} (hP : PublicOk (F.val c w) tr P)
    {id : Nat} (hc : nodeCheck c F tr insts stop iv id = true) (hn : isHashNode (tr.nodes.getD id default) = true)
    (hops : ∀ j ∈ operandsOf (tr.nodes.getD id default),
      NodeOk (F.val c w) tr (valuesOf default tr.nodes iv P (streamOf c F tr w)) j) :
    HashOk (F.val c w) (tr.digests.getD id #[]) (tr.rates.getD id #[])
      (Id.run ((tr.nodes.getD id default).evalWith Spec.keccakPerm default iv P (streamOf c F tr w)
        (valuesOf default tr.nodes iv P (streamOf c F tr w)))).bytes := by
  dsimp only [nodeCheck] at hc
  rw [Bool.and_eq_true] at hc
  replace hc := hc.2
  generalize tr.nodes.getD id default = n at hc hn hops ⊢
  cases n with
  | seed =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact seed_ok hok hw hI hb hP hc.1 hc.2
  | hash st f t =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨⟨⟨⟨hst, -⟩, htn⟩, -⟩, hhash⟩, hcall⟩ := hc
    exact hash_ok hok hw hI hb ((hops st (by simp [operandsOf])).hash hst) htn hhash hcall
  | _ => cases hn

/-- **A live bit-field node holds its value**: bits `shift .. shift + width` of the read `v` it takes them from, packed
into its first limb, given its check. -/
theorem bitsNode_ok (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {stop : Nat → Bool}
    {iv P : Spec.Bytes} {id v shift width : Nat} (hc : nodeCheck c F tr insts stop iv id = true)
    (hN : tr.nodes.getD id default = .bits v shift width) (hv : v < tr.nodes.size) :
    ElemOk (F.val c w) (limbsOf tr id)
      (eBits ((valuesOf default tr.nodes iv P (streamOf c F tr w))[v]!).toE shift width) := by
  dsimp only [nodeCheck] at hc
  rw [hN] at hc
  simp only [Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨-, ⟨⟨hL, h1⟩, h2⟩, hc⟩ := hc
  split at hc
  · rename_i offset len hvn
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨hlen, hall⟩, hs⟩, hwd⟩, -⟩, hp⟩ := hc
    rw [valuesOf_getD hv (by rw [hvn]; simp [operandsOf]), hvn]
    exact bits_ok hok hw hb hL h1 h2 hlen hall hs (by simpa using hwd) hp
  · cases hc

/-- **A live element node holds its value**, the step of `nodes_ok` at a node that is not a hash: given its check and
its operands, each before it, holding their values. -/
theorem elemNode_ok (hok : F.ok c = true) (hw : Satisfied c w) (hb : bitsCheck c F tr = true) {stop : Nat → Bool}
    {iv P : Spec.Bytes} (hP : PublicOk (F.val c w) tr P) {id : Nat} (hid : id < tr.nodes.size)
    (hc : nodeCheck c F tr insts stop iv id = true) (hn : isHashNode (tr.nodes.getD id default) = false)
    (hops : ∀ j ∈ operandsOf (tr.nodes.getD id default),
      j < id ∧ NodeOk (F.val c w) tr (valuesOf default tr.nodes iv P (streamOf c F tr w)) j) :
    ElemOk (F.val c w) (limbsOf tr id)
      (Id.run ((tr.nodes.getD id default).evalWith Spec.keccakPerm default iv P (streamOf c F tr w)
        (valuesOf default tr.nodes iv P (streamOf c F tr w)))).toE := by
  have hchk := hc
  dsimp only [nodeCheck] at hc
  rw [Bool.and_eq_true] at hc
  replace hc := hc.2
  generalize hX : valuesOf default tr.nodes iv P (streamOf c F tr w) = X at hops ⊢
  generalize hN : tr.nodes.getD id default = n at hc hn hops ⊢
  cases n with
  | const c0 c1 c2 =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨hL, h0⟩, h1⟩, h2⟩ := hc
    exact ⟨hL, by rw [linEq_const hok hw h0, linEq_const hok hw h1, linEq_const hok hw h2]; rfl⟩
  | statement k =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨⟨⟨hL, hk⟩, h0⟩, h1⟩, h2⟩ := hc
    exact statement_ok hok hw hk hL h0 h1 h2 (hP.words k hk)
  | input offset len =>
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    obtain ⟨⟨hL, hlen⟩, hc⟩ := hc
    show ElemOk _ _ (inputOf (Spec.bytesAt (streamOf c F tr w) offset len) len)
    split at hc
    · rename_i hall
      simp only [List.all_eq_true, List.mem_range] at hall
      exact input_hashed hok hw hb hlen hall hL hc
    · simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hc
      obtain ⟨rfl, hq⟩ := hc
      exact input_free hlen (fun q hq' ↦ hq q hq') hN hL
  | add a b =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨⟨⟨⟨ha, hb'⟩, hL⟩, -⟩, -⟩, hl⟩ := hc
    exact add_limbs hok hw hl ((hops a (by simp [operandsOf])).2.elem ha)
      ((hops b (by simp [operandsOf])).2.elem hb') hL
  | mul a b =>
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨ha, hb'⟩, hL⟩, -⟩, -⟩, hm⟩ := hc
    have IHa := (hops a (by simp [operandsOf])).2.elem ha
    have IHb := (hops b (by simp [operandsOf])).2.elem hb'
    show ElemOk _ _ ((X[a]!).toE * (X[b]!).toE)
    rcases hm with hm | hm
    · exact mul_limbs hok hw hm IHa IHb hL
    · rw [mul_comm]; exact mul_limbs hok hw hm IHb IHa hL
  | low h =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨hL, hh⟩, hp⟩ := hc
    obtain ⟨hl136, -, hdig, -⟩ := (hops h (by simp [operandsOf])).2.hash hh
    exact challenge_ok (k := 0) hok hw hL (by omega) (fun p hp' ↦ hdig p (by omega)) (fun i hi ↦ by
      simpa using hp i hi)
  | wide h k =>
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hc
    obtain ⟨⟨hL, hh⟩, hp⟩ := hc
    obtain ⟨hl136, -, -, hr, hrate⟩ := (hops h (by simp [operandsOf])).2.hash hh
    have hp0 := hp 0 (by decide)
    unfold packBytes at hp0
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp0
    exact challenge_ok hok hw hL (by omega) (fun p hp' ↦ hrate p (by omega)) hp
  | narrow h =>
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨⟨hL, hh⟩, h0⟩, h1⟩, h2⟩ := hc
    obtain ⟨hl136, -, hdig, -⟩ := (hops h (by simp [operandsOf])).2.hash hh
    exact narrow_ok hok hw hL (by omega) hdig h0 h1 h2
  | bits v shift width =>
    rw [← hX]
    exact bitsNode_ok hok hw hb hchk hN (by have := (hops v (by simp [operandsOf])).1; omega)
  | seed => cases hn
  | hash _ _ _ => cases hn
  | ringWeight k n => simp at hc

/-- **Every live node of the expanded graph holds its value** on the public input `P` and the stream the witness
spells, given the node checks and the free bits' checks. -/
theorem nodes_ok (hok : F.ok c = true) (hw : Satisfied c w) (hI : ∀ I ∈ insts, I.Sound c w)
    (hb : bitsCheck c F tr = true) {stop : Nat → Bool} {iv P : Spec.Bytes} (hP : PublicOk (F.val c w) tr P)
    (hchk : ∀ id < tr.nodes.size, tr.live.getD id false = true → nodeCheck c F tr insts stop iv id = true) :
    ∀ id < tr.nodes.size, tr.live.getD id false = true →
      NodeOk (F.val c w) tr (valuesOf default tr.nodes iv P (streamOf c F tr w)) id := by
  intro id
  induction id using Nat.strong_induction_on with
  | _ id ih =>
  intro hid hlive
  have hc := hchk id hid hlive
  have hops := nodeCheck_operands hc
  have IH : ∀ j ∈ operandsOf (tr.nodes.getD id default),
      j < id ∧ NodeOk (F.val c w) tr (valuesOf default tr.nodes iv P (streamOf c F tr w)) j :=
    fun j hj ↦ ⟨(hops j hj).1, ih j (hops j hj).1 (by have := (hops j hj).1; omega) (hops j hj).2⟩
  unfold NodeOk
  rw [valuesOf_getD hid fun j hj ↦ (hops j hj).1]
  by_cases hn : isHashNode (tr.nodes.getD id default) = true
  · rw [ite_eq_left hn]
    exact hashNode_ok hok hw hI hb hP hc hn fun j hj ↦ (IH j hj).2
  · rw [ite_eq_right hn]
    exact elemNode_ok hok hw hb hP hid hc (Bool.eq_false_iff.2 hn) IH

end Pi2.Circuit

end

/-- info: 'Pi2.Circuit.nodes_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Pi2.Circuit.nodes_ok
