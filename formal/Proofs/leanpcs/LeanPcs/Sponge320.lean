module

public import Common.Keccak
public import Common.Lemmas
public import Spec.LeanPcs.Prover

/-!
# SHAKE256 and the chain's hash as one sponge, read to 320 bits

leanPCS hashes with SHAKE256-320, and the PIOPs' Fiat–Shamir chain with the sponge of the domain
byte `0x02` (`Spec.Chain`): two sponges over one permutation that differ by the suffix byte of
their paddings (`0x1F`, `0x02`). The proofs of the random-oracle model answer both by one function
on byte strings, the suffix byte kept as the last byte of the input, with answers of 320 bits. Here
is that function's sponge:

* `tagPadBytes`: the padding of an input. An input `x ++ [0x1F]` pads as SHAKE256 pads `x`, an
  input `x ++ [0x02]` as the chain pads `x`, and any other input `m` as `m` with the suffix byte
  `0x06`; the three families are disjoint, and `tagStrip` inverts the padding.
* `KState320`: the Keccak state split into a digest part of 40 bytes, 96 more bytes of the rate and
  the capacity, the regrouping `regroup` of the bytes of `KState`'s rate.
* `padding320`: the lawful padding into blocks of `KState320`, whose last blocks are final
  (`not_keccakNF320_of_pad`).
* `transfer2_320`: the two-oracle transfer for this sponge, at the cost `q² / 2^508`.
-/

@[expose] public section

open OracleComp OracleSpec
open scoped ENNReal

namespace Common

section ShakePadding

/-- The padded message with the suffix byte `suffix`: `msg ‖ suffix ‖ 0^* ‖ 0x80`, with `suffix`
and `0x80` merged into `suffix ^^^ 0x80` when `msg` leaves one byte in its last block; the length is
the next multiple of 136. Keccak-256's padding is at `0x01` (`keccakPadBytes`), SHAKE's at
`0x1F`. -/
def padBytesWith (suffix : UInt8) (msg : List UInt8) : List UInt8 :=
  if msg.length % 136 = 135 then msg ++ [suffix ^^^ 0x80]
  else msg ++ [suffix] ++ List.replicate (134 - msg.length % 136) 0 ++ [0x80]

/-- Undo `padBytesWith` at a nonzero suffix byte: the message and the suffix byte (arbitrary on
other inputs). -/
def stripPadWith (bs : List UInt8) : List UInt8 × UInt8 :=
  match bs.reverse with
  | [] => ([], 0)
  | b :: rest =>
    if b = 0x80 then
      (((rest.dropWhile (· = 0)).drop 1).reverse, (rest.dropWhile (· = 0)).headD 0)
    else (rest.reverse, b ^^^ 0x80)

/-- **A padding into blocks from a padding into bytes** with a left inverse `strip`: the decoder
strips the bytes of the blocks, and accepts when the message pads back. -/
def bytesPadding {Msg : Type} (pad : Msg → List UInt8) (strip : List UInt8 → Msg) :
    Padding Msg KBlock where
  pad m := toBlocks (pad m)
  unpad β :=
    let m := strip (blocksToBytes β)
    if toBlocks (pad m) = β then some m else none

/-- A padding read through a bijection of the blocks. -/
def Padding.mapEquiv {Msg Blk Blk' : Type} (P : Padding Msg Blk) (e : Blk ≃ Blk') :
    Padding Msg Blk' :=
  ⟨fun m ↦ (P.pad m).map e, fun β ↦ P.unpad (β.map e.symm)⟩

/-- A state read through a bijection of its rate. -/
def SpState.mapRate {Dg E Dg' E' C : Type} (e : (Dg × E) ≃ (Dg' × E')) :
    SpState Dg E C ≃ SpState Dg' E' C :=
  e.prodCongr (Equiv.refl C)

namespace Padding

variable {Msg Blk : Type} (P : Padding Msg Blk) [P.Lawful]

/-- A lawful padding read through a bijection of the blocks is lawful. -/
instance {Blk' : Type} (e : Blk ≃ Blk') : (P.mapEquiv e).Lawful where
  unpad_eq_some_iff β m := by
    change P.unpad (β.map e.symm) = some m ↔ (P.pad m).map e = β
    rw [P.unpad_eq_some_iff]
    constructor
    · intro h
      rw [h, List.map_map]
      simp
    · intro h
      rw [← h, List.map_map]
      simp
  pad_ne_nil m := by
    change (P.pad m).map e ≠ []
    simpa using P.pad_ne_nil m

end Padding

variable {Dg E C : Type} [XorOp Dg] [XorOp E]

/-- Absorbing commutes with a bijection of the rate that commutes with XOR. -/
theorem absorb_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (s : SpState Dg E C) (B : Dg × E) :
    absorb (SpState.mapRate e s) (e B) = SpState.mapRate e (absorb s B) :=
  Prod.ext (he s.1 B).symm rfl

/-- The block between two states, through a bijection of the rate that commutes with XOR. -/
theorem blockTo_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (s x : SpState Dg E C) :
    blockTo (SpState.mapRate e s) (SpState.mapRate e x) = e (blockTo s x) :=
  (he s.1 x.1).symm

/-- **Absorbing through a bijection of the rate** that commutes with XOR: the blocks and the
permutation read through it give the states read through it. -/
theorem absorbAll_mapRate {Dg' E' : Type} [XorOp Dg'] [XorOp E'] {m : Type → Type} [Monad m]
    [LawfulMonad m] (e : (Dg × E) ≃ (Dg' × E'))
    (he : ∀ a b, e (rxor a b) = rxor (e a) (e b)) (π : SpState Dg E C → m (SpState Dg E C)) :
    ∀ (s : SpState Dg E C) (bs : List (Dg × E)),
      absorbAll (fun y ↦ SpState.mapRate e <$> π ((SpState.mapRate e).symm y))
          (SpState.mapRate e s) (bs.map e) =
        SpState.mapRate e <$> absorbAll π s bs
  | s, [] => by simp
  | s, B :: bs => by
    rw [List.map_cons, absorbAll_cons, absorbAll_cons, absorb_mapRate e he,
      Equiv.symm_apply_apply, bind_map_left, map_bind]
    exact bind_congr fun y ↦ absorbAll_mapRate e he π y bs

/-- The bytes padded with a suffix byte have a length that is a positive multiple of 136. -/
theorem padBytesWith_length (suffix : UInt8) (msg : List UInt8) :
    (padBytesWith suffix msg).length = 136 * (msg.length / 136 + 1) := by
  unfold padBytesWith
  split_ifs with h
  · simp; omega
  · simp; omega

/-- Stripping the padding of a nonzero suffix byte recovers the message and the suffix byte. -/
theorem stripPadWith_padBytesWith {suffix : UInt8} (hs : suffix ≠ 0) (msg : List UInt8) :
    stripPadWith (padBytesWith suffix msg) = (msg, suffix) := by
  have hz : ∀ (k : ℕ) (l : List UInt8),
      List.dropWhile (· = (0 : UInt8)) (List.replicate k 0 ++ (suffix :: l)) = suffix :: l := by
    intro k l
    induction k with
    | zero => simp [hs]
    | succ k ih => simp [List.replicate_succ, ih]
  unfold padBytesWith
  split_ifs with h
  · have hne : suffix ^^^ 0x80 ≠ 0x80 := fun e ↦ hs (by
      have h2 := congrArg (· ^^^ (0x80 : UInt8)) e
      simpa only [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero] using h2)
    simp [stripPadWith, hne, UInt8.xor_assoc]
  · simp only [stripPadWith, List.append_assoc, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil, List.reverse_replicate]
    simp [hz]

/-- **The laws of a padding into bytes**: lawful when the padded bytes are a positive number of
whole blocks and `strip` inverts the padding. -/
theorem bytesPadding_lawful {Msg : Type} (pad : Msg → List UInt8) (strip : List UInt8 → Msg)
    (hlen : ∀ m, (pad m).length % 136 = 0 ∧ pad m ≠ []) (hstrip : ∀ m, strip (pad m) = m) :
    (bytesPadding pad strip).Lawful where
  unpad_eq_some_iff β m := by
    constructor
    · intro h
      simp only [bytesPadding] at h
      split_ifs at h with hp
      cases h
      exact hp
    · rintro rfl
      simp only [bytesPadding, blocksToBytes_toBlocks _ (hlen m).1, hstrip, ↓reduceIte]
  pad_ne_nil m := by
    obtain ⟨-, hne⟩ := hlen m
    change toBlocks (pad m) ≠ []
    cases h : pad m with
    | nil => exact absurd h hne
    | cons b bs => rw [toBlocks]; exact List.cons_ne_nil _ _

/-- **The bound for a state of 1600 bits and a capacity of 512 bits**:
`q² / 2^1600 + (q (2q + 1) + q (q + 1)) / 2^512 ≤ q² / 2^509`. -/
theorem indiffBound_le_pow509 {nS nC : ℕ} (hS : nS = 2 ^ 1600) (hC : nC = 2 ^ 512) (q : ℕ) :
    indiffBound nS nC q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
  rw [indiffBound, hS, hC]
  have hq : q ≤ q ^ 2 := by nlinarith
  have hN : ((2 ^ 512 : ℕ) : ℝ≥0∞) = 2 ^ 509 * 8 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (8 : ℝ≥0∞) = 2 ^ 3 by norm_num, ← pow_add]
  have hNS : ((2 ^ 512 : ℕ) : ℝ≥0∞) ≤ ((2 ^ 1600 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by norm_num)
  calc (q : ℝ≥0∞) * (q / ((2 ^ 1600 : ℕ) : ℝ≥0∞)) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞)
      ≤ ((q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) +
        ((q * (2 * q + 1) + q * (q + 1) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        rw [mul_div_assoc', ← Nat.cast_mul, ← pow_two]
        exact ENNReal.div_le_div_left hNS _
    _ = ((q ^ 2 + (q * (2 * q + 1) + q * (q + 1)) : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        rw [Nat.cast_add (q ^ 2), ENNReal.add_div]
    _ ≤ ((8 * q ^ 2 : ℕ) : ℝ≥0∞) / ((2 ^ 512 : ℕ) : ℝ≥0∞) := by
        gcongr
        nlinarith
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
        rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (2 ^ 509 : ℝ≥0∞),
          ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]

/-- The last block of a message padded with a suffix byte whose top bit is clear is final: its
last byte is `0x80` or the suffix byte with its top bit set. -/
theorem not_keccakNF_of_padBytesWith {suffix : UInt8} (hs : ¬ (suffix ^^^ 0x80 < 0x80))
    (m : List UInt8) (β : List KBlock) (B : KBlock)
    (h : toBlocks (padBytesWith suffix m) = β ++ [B]) : ¬ keccakNF B := by
  have hb : blocksToBytes (toBlocks (padBytesWith suffix m)) = padBytesWith suffix m :=
    blocksToBytes_toBlocks _ (by rw [padBytesWith_length]; omega)
  have h1 : (padBytesWith suffix m).getLast? = some B.2[103] := by
    rw [← hb, h]
    simp [blocksToBytes, KBlock.toBytes, List.getLast?_eq_getElem?]
  obtain ⟨l, b, hl, hb'⟩ :
      ∃ l b, padBytesWith suffix m = l ++ [b] ∧ (b = suffix ^^^ 0x80 ∨ b = 0x80) := by
    unfold padBytesWith
    split_ifs
    · exact ⟨m, _, rfl, Or.inl rfl⟩
    · exact ⟨m ++ [suffix] ++ List.replicate (134 - m.length % 136) 0, 0x80, rfl, Or.inr rfl⟩
  rw [hl, List.getLast?_concat, Option.some_inj] at h1
  unfold keccakNF
  rw [← h1]
  rcases hb' with rfl | rfl
  · exact hs
  · decide

/-- **The two-oracle bound for a state of 1600 bits and a capacity of 512 bits**:
`indiffBound2 ≤ q² / 2^508`. -/
theorem indiffBound2_le_pow508 {nS nC : ℕ} (hS : nS = 2 ^ 1600) (hC : nC = 2 ^ 512) (q : ℕ) :
    indiffBound2 nS nC q ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  rw [indiffBound2]
  have h2 : (q : ℝ≥0∞) * (q / (nC : ℝ≥0∞)) ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 := by
    rw [hC, mul_div_assoc', ← pow_two, Nat.cast_pow, Nat.cast_ofNat]
    exact ENNReal.div_le_div_left (pow_le_pow_right₀ (by norm_num) (by norm_num)) _
  calc _ ≤ (q ^ 2 : ℝ≥0∞) / 2 ^ 509 + (q ^ 2 : ℝ≥0∞) / 2 ^ 509 :=
        add_le_add (indiffBound_le_pow509 hS hC q) h2
    _ = (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
        rw [← ENNReal.add_div, ← two_mul, show (2 : ℝ≥0∞) ^ 509 = 2 * 2 ^ 508 by
          rw [← pow_succ']]
        exact ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)

end ShakePadding

section Transfer

variable {Dg E C Msg : Type}
  [XorOp Dg] [XorOp E] [XorCancel Dg] [XorCancel E]
  [DecidableEq Dg] [DecidableEq E] [DecidableEq C] [DecidableEq Msg]
  [Fintype Dg] [Fintype E] [Fintype C]
  [SampleableType Dg] [SampleableType E] [SampleableType C]

/-- **The two-oracle ROM-to-RPM transfer for a sponge of 1600 bits with a capacity of 512**
(`transfer2` with its bound evaluated): for a lawful padding `P` whose last blocks are not `NF`, a
game with an honest part hashing through `H`, an adversary with `H`, `π` and `π⁻¹`, and an honest
part hashing through `H` and calling `F = π` in a duplex (`Duplex iv NF`), of cost `q` in all, has
every event's probabilities in the RPM and in the two-oracle ROM against `advS2 P iv A` within
`q² / 2^508`. -/
theorem transfer2_pow508 (P : Padding Msg (Dg × E)) [P.Lawful] (iv : SpState Dg E C)
    (NF : (Dg × E) → Prop) [DecidablePred NF]
    (hNF : ∀ m β B, P.pad m = β ++ [B] → ¬ NF B)
    (hS : Fintype.card (SpState Dg E C) = 2 ^ 1600) (hC : Fintype.card C = 2 ^ 512)
    {β γ δ : Type} (pre : OracleComp (unifSpec + roSpec Msg Dg) β)
    (A : β → OracleComp (dSpec Msg Dg (SpState Dg E C)) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec Msg Dg (SpState Dg E C)) δ)
    (hpost : ∀ x a, Duplex iv NF (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post) (queryCost2 (Dg := Dg) P) q) (p : δ → Prop) :
    Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] + (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ (hInF (E := E) (C := C)) pre >>= fun x ↦
          advS2 P iv (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 P iv (rpmGame2 pre A post)}[p a] + (q ^ 2 : ℝ≥0∞) / 2 ^ 508 := by
  obtain ⟨h1, h2⟩ := transfer2 P iv NF hNF pre A post hpost q hq p
  exact ⟨h1.trans (by gcongr; exact indiffBound2_le_pow508 hS hC q),
    h2.trans (by gcongr; exact indiffBound2_le_pow508 hS hC q)⟩

end Transfer


/-! ## An input: a message and its suffix byte -/

/-- The suffix byte of the inputs that end with neither `0x1F` nor `0x02`. -/
def otherSuffix : UInt8 := 0x06

/-- A suffix byte of a hash: SHAKE's `0x1F` or the chain's `0x02`. -/
def isHashSuffix (t : UInt8) : Bool := t == 0x1F || t == 0x02

/-- **The message and the suffix byte of an input**: an input that ends with a hash's suffix byte
is the message before it with that byte; any other input is a message with the suffix byte
`otherSuffix`. -/
def tagSplit (m : List UInt8) : List UInt8 × UInt8 :=
  match m.getLast? with
  | some t => if isHashSuffix t then (m.dropLast, t) else (m, otherSuffix)
  | none => (m, otherSuffix)

/-- The input of a message and a suffix byte, the inverse of `tagSplit`. -/
def tagJoin (p : List UInt8 × UInt8) : List UInt8 :=
  if isHashSuffix p.2 then p.1 ++ [p.2] else p.1

theorem tagJoin_tagSplit (m : List UInt8) : tagJoin (tagSplit m) = m := by
  unfold tagSplit
  rcases h : m.getLast? with _ | t
  · simp [tagJoin, isHashSuffix, otherSuffix]
  · by_cases ht : isHashSuffix t = true
    · simp only [ht, ↓reduceIte, tagJoin]
      exact List.dropLast_append_getLast? t (by simp [h])
    · have h6 : isHashSuffix otherSuffix = false := by decide
      simp only [ht, ↓reduceIte, tagJoin, h6, Bool.false_eq_true]

/-- An input that ends with a hash's suffix byte is the message before it. -/
theorem tagSplit_concat {t : UInt8} (ht : isHashSuffix t = true) (x : List UInt8) :
    tagSplit (x ++ [t]) = (x, t) := by
  simp [tagSplit, ht]

/-- The suffix byte of an input is one of three. -/
theorem tagSplit_suffix (m : List UInt8) :
    (tagSplit m).2 = 0x1F ∨ (tagSplit m).2 = 0x02 ∨ (tagSplit m).2 = 0x06 := by
  unfold tagSplit
  rcases m.getLast? with _ | t
  · exact Or.inr (Or.inr rfl)
  · by_cases ht : isHashSuffix t = true
    · simp only [ht, ↓reduceIte]
      rcases (by simpa [isHashSuffix] using ht : t = 0x1F ∨ t = 0x02) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
    · simp only [ht]
      exact Or.inr (Or.inr rfl)

/-- **The padded bytes of an input**: its message padded with its suffix byte. -/
def tagPadBytes (m : List UInt8) : List UInt8 := padBytesWith (tagSplit m).2 (tagSplit m).1

/-- The input whose padded bytes are given (arbitrary on other byte strings). -/
def tagStrip (bs : List UInt8) : List UInt8 := tagJoin (stripPadWith bs)

theorem tagStrip_tagPadBytes (m : List UInt8) : tagStrip (tagPadBytes m) = m := by
  have hs : (tagSplit m).2 ≠ 0 := by
    rcases tagSplit_suffix m with h | h | h <;> rw [h] <;> decide
  rw [tagStrip, tagPadBytes, stripPadWith_padBytesWith hs]
  exact tagJoin_tagSplit m

theorem tagPadBytes_length (m : List UInt8) :
    (tagPadBytes m).length = 136 * ((tagSplit m).1.length / 136 + 1) :=
  padBytesWith_length _ _

/-- The padding of the inputs into blocks of Keccak-256's state. -/
instance : (bytesPadding tagPadBytes tagStrip).Lawful :=
  bytesPadding_lawful tagPadBytes tagStrip
    (fun m ↦ ⟨by rw [tagPadBytes_length]; omega, fun h ↦ by
      have := tagPadBytes_length m
      rw [h] at this
      simp at this⟩) tagStrip_tagPadBytes

/-! ## The state with a digest part of 40 bytes -/

/-- A digest of 320 bits as 40 bytes. -/
abbrev DigestBytes320 := Vector UInt8 40

/-- The rate bytes after a digest of 40 bytes: bytes 40 to 135. -/
abbrev KRest320 := Vector UInt8 96

/-- A block read as a digest part of 40 bytes and 96 more bytes. -/
abbrev KBlock320 := DigestBytes320 × KRest320

/-- The Keccak-f[1600] state split into a digest part of 40 bytes, the rest of the rate and the
capacity. -/
abbrev KState320 := SpState DigestBytes320 KRest320 KCap

/-- XOR of byte vectors is bytewise. -/
theorem getElem_xor_vector {n : ℕ} (a b : Vector UInt8 n) (i : ℕ) (hi : i < n) :
    (a ^^^ b)[i] = a[i] ^^^ b[i] :=
  Vector.getElem_zipWith ..

/-- **The 136 bytes of a block, regrouped** from `32 + 104` to `40 + 96`. -/
def regroup : KBlock ≃ KBlock320 where
  toFun B :=
    (Vector.ofFn fun i : Fin 40 ↦ if h : i.val < 32 then B.1[i.val] else B.2[i.val - 32],
      Vector.ofFn fun i : Fin 96 ↦ B.2[i.val + 8])
  invFun B :=
    (Vector.ofFn fun i : Fin 32 ↦ B.1[i.val],
      Vector.ofFn fun i : Fin 104 ↦ if h : i.val < 8 then B.1[i.val + 32] else B.2[i.val - 8])
  left_inv B := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [Vector.getElem_ofFn, hi, ↓reduceDIte]
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1 h2
      · omega
      · exact getElem_congr_idx (by omega)
      · exact getElem_congr_idx (by omega)
  right_inv B := by
    refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1 h2
      · rfl
      · exact getElem_congr_idx (by omega)
      · omega
    · simp only [Vector.getElem_ofFn]
      split_ifs with h1
      · omega
      · exact getElem_congr_idx (by omega)

/-- Regrouping commutes with XOR. -/
theorem regroup_rxor (a b : KBlock) : regroup (rxor a b) = rxor (regroup a) (regroup b) := by
  refine Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)
  · simp only [regroup, rxor, Equiv.coe_fn_mk, Vector.getElem_ofFn, getElem_xor_vector]
    split_ifs <;> rfl
  · simp only [regroup, rxor, Equiv.coe_fn_mk, Vector.getElem_ofFn, getElem_xor_vector]

/-- A Keccak state with its rate regrouped. -/
abbrev stateRegroup : KState ≃ KState320 := SpState.mapRate regroup

/-- The all-zero initial state. -/
def KState320.zero : KState320 :=
  ((Vector.replicate 40 0, Vector.replicate 96 0), Vector.replicate 64 0)

theorem stateRegroup_zero : stateRegroup KState.zero = KState320.zero := by
  refine Prod.ext (Prod.ext (Vector.ext fun i hi ↦ ?_) (Vector.ext fun i hi ↦ ?_)) rfl
  · simp [SpState.mapRate, regroup, KState.zero, KState320.zero]
  · simp [SpState.mapRate, regroup, KState.zero, KState320.zero]

/-- The state has `2^1600` values. -/
theorem card_kState320 : Fintype.card KState320 = 2 ^ 1600 := by
  rw [← card_kState]
  exact Fintype.card_congr stateRegroup.symm

/-! ## The padding and the non-final blocks -/

/-- **The padding of the inputs** of SHAKE256 and the chain read as one hash of 320 bits: the
padded bytes of the input (`tagPadBytes`) in blocks of 136 bytes, each a digest part of 40 bytes
and 96 more. -/
def padding320 : Padding (List UInt8) KBlock320 :=
  (bytesPadding tagPadBytes tagStrip).mapEquiv regroup

instance : padding320.Lawful :=
  inferInstanceAs ((bytesPadding tagPadBytes tagStrip).mapEquiv regroup).Lawful

theorem padding320_pad (m : List UInt8) :
    padding320.pad m = (toBlocks (tagPadBytes m)).map regroup := rfl

/-- **An input costs the blocks of its padding**: one more than the whole blocks of its
message. -/
theorem padding320_pad_length (m : List UInt8) :
    (padding320.pad m).length = (tagSplit m).1.length / 136 + 1 := by
  rw [padding320_pad, List.length_map, toBlocks_length _ (by rw [tagPadBytes_length]; omega),
    tagPadBytes_length]
  omega

/-- A **non-final** block: its last byte (byte 135 of the state) has its top bit clear. -/
def keccakNF320 (B : KBlock320) : Prop := B.2[95] < 0x80

instance : DecidablePred keccakNF320 := fun B ↦ by unfold keccakNF320; infer_instance

theorem keccakNF320_regroup (B : KBlock) : keccakNF320 (regroup B) ↔ keccakNF B := by
  simp only [keccakNF320, keccakNF, regroup, Equiv.coe_fn_mk, Vector.getElem_ofFn]

/-- The last block of a padded input is final. -/
theorem not_keccakNF320_of_pad (m : List UInt8) (β : List KBlock320) (B : KBlock320)
    (h : padding320.pad m = β ++ [B]) : ¬ keccakNF320 B := by
  have h' : toBlocks (tagPadBytes m) = β.map regroup.symm ++ [regroup.symm B] := by
    have := congrArg (List.map regroup.symm) h
    simpa [padding320_pad, List.map_map] using this
  have hs : ¬ ((tagSplit m).2 ^^^ 0x80 < 0x80) := by
    rcases tagSplit_suffix m with e | e | e <;> rw [e] <;> decide
  have := not_keccakNF_of_padBytesWith hs _ _ _ h'
  rwa [← keccakNF320_regroup, Equiv.apply_symm_apply] at this

/-- A duplexing that keeps byte 135 and the capacity absorbs a non-final block. -/
theorem keccakNF320_blockTo (y x : KState320) (h : x.1.2[95] = y.1.2[95]) :
    keccakNF320 (blockTo y x) := by
  simp only [keccakNF320, blockTo, rxor]
  rw [getElem_xor_vector, h, UInt8.xor_self]
  decide

/-! ## The transfer -/

/-- **The two-oracle ROM-to-RPM transfer for SHAKE256 and the chain read as one hash of 320
bits**: for a game with an honest part hashing through `H`, an adversary with `H`, `π` and `π⁻¹`,
and an honest part hashing through `H` and calling `F = π` in a duplex (`Duplex keccakNF320`), of
cost `q` in all, every event has probabilities in the RPM and in the two-oracle ROM against
`advS2 padding320 KState320.zero A` within `q² / 2^508`. -/
theorem transfer2_320 {β γ δ : Type}
    (pre : OracleComp (unifSpec + roSpec (List UInt8) DigestBytes320) β)
    (A : β → OracleComp (dSpec (List UInt8) DigestBytes320 KState320) γ)
    (post : β → γ → OracleComp (unifSpec + hfSpec (List UInt8) DigestBytes320 KState320) δ)
    (hpost : ∀ x a, Duplex KState320.zero keccakNF320 (post x a) []) (q : ℕ)
    (hq : QueryCostAtMost (rpmGame2 pre A post)
      (queryCost2 (Dg := DigestBytes320) padding320) q) (p : δ → Prop) :
    Pr{let a ← realGame2 padding320 KState320.zero (rpmGame2 pre A post)}[p a] ≤
        Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 padding320 KState320.zero (A x) >>= fun a ↦ post x a)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 ∧
      Pr{let a ← romRun2 (simulateQ hInF pre >>= fun x ↦
          advS2 padding320 KState320.zero (A x) >>= fun a ↦ post x a)}[p a] ≤
        Pr{let a ← realGame2 padding320 KState320.zero (rpmGame2 pre A post)}[p a] +
          (q ^ 2 : ℝ≥0∞) / 2 ^ 508 :=
  transfer2_pow508 padding320 KState320.zero keccakNF320 not_keccakNF320_of_pad card_kState320
    card_kCap pre A post hpost q hq p

end Common

namespace Spec.LeanPcs

open LeanVM.Protocol.KeccakHash LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile

variable {M : Type → Type} [Monad M] (π : KeccakState → M KeccakState)

/-- SHAKE256's state after the last block of `data`: its first bytes are SHAKE256's output. -/
def shakeStateWith (data : Bytes) : M KeccakState :=
  shakeAbsorbWith π (data.length / rate) (Vector.replicate 25 0) data

/-- SHAKE256-320's digest of a sponge's state: its first five lanes. -/
abbrev digest320Of (state : KeccakState) : Digest320 :=
  #v[Keccak.lane state 0, Keccak.lane state 1, Keccak.lane state 2, Keccak.lane state 3, Keccak.lane state 4]

/-- SHAKE256-320 is the digest of SHAKE256's state. -/
theorem shake256_320With_eq (data : Bytes) :
    shake256_320With π data = (do let state ← shakeStateWith π data; pure (digest320Of state)) :=
  rfl

end Spec.LeanPcs

end
