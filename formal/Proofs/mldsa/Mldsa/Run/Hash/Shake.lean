-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Shake
public import Mldsa.Link.Exp
public import Mldsa.Wire.Sound
public import Mldsa.Ball.Gadgets
public import Membership.F0.Circ.Bytes
import Base.Facts

/-!
# The circuit's three SHAKE256 calls on the builder, and its public words

`Spec.Mldsa.Circuit.Gb.run` calls `Gb.shake256` three times: `c̃ = H(μ ‖ w1)` read to `512` bits, the stream
`H(c̃)` read to its first block (`1088` bits), and the frame's message `h40("mldsa87-msg", μ)` (`320` bits), whose
wires `public_words` packs into the five public words `run` returns. `Mldsa.Link.spec_shake256` states the
SHAKE256 rows on valuations satisfying the rows (`ForcedR`, a message in the form `MsgForcedR`); here the same with
messages whose meaning is forced by every satisfying valuation (`Forced`, asserted equalities included):

- `Spell g msg M L`: the wires `msg` are bits under the rows (`AllBits`) and, under every valuation satisfying `g`,
  spell the `L` bytes `M val` (wire `p` bit `p % 8` of byte `p / 8`). From bits alone the wires spell the bytes they
  read, `readBytes msg L val` (`msgForcedR_readBytes`), and any `M` they spell is that (`Spell.readBytes_eq`,
  `bytes_ext_of_length`); so `Mldsa.Link`'s statement on `readBytes` carries over (`spec_shake256_spell`).
- **`spec_ctilde`**: the `512` wires of `c̃` spell `Mldsa.Shake.shake256 (Mu val ++ W val) 64` when `μ`'s wires spell
  `Mu val` and `w1`'s spell `W val` (another part proves that `w1`'s wires spell `w1Encode (w1Of h w)`);
- **`spec_stream`**: the `1088` wires of the stream spell `Mldsa.Shake.shake256 (C val) 136` from `c̃`'s spelling `C`;
- **`spec_msg`**: the `320` wires of the message spell `Spec.Frame.h40 "mldsa87-msg" (Mu val)` (`Mldsa.Shake`'s
  `bitOf_h40`);
- **`spec_msgWords`**: `run`'s last step (the message, then `publicWordWires`) returns public wires whose packed words
  (`Mldsa.Wire.packedWord`) are `Spec.wordsOf 5 (h40 "mldsa87-msg" (Mu val))` (`Mldsa.Wire.packedWord_bytes`, whose
  hypothesis on the wires is proved here: `run`'s public wires are `publicWordWires` of the message's);
-/

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link
open Membership.F0.PcsCircuit (h40_length)

/-! ## Bytes read from bits -/

/-- **The `L` bytes the wires `msg` read** under `val`: bit `p` set iff wire `p` reads `1`. -/
def readBytes (msg : Array Src) (L : Nat) (val : Src → K) : Spec.Bytes :=
  Membership.F0.PcsCircuit.bytesOfBits L fun p => decide (val (msg.getD p .zero) = 1)

/-- `readBytes msg L val` has `L` bytes. -/
theorem readBytes_length (msg : Array Src) (L : Nat) (val : Src → K) : (readBytes msg L val).length = L :=
  Membership.F0.PcsCircuit.bytesOfBits_length _ _

/-- A bit's value (`v² = v`) is `bitF` of whether it is `1`. -/
theorem bitF_decide {v : K} (h : v * v = v) : Mldsa.Bits.bitF (R := K) (decide (v = 1)) = v := by
  obtain ⟨b, rfl⟩ := (Mldsa.Bits.isBit_of_mul_self h).exists_bool
  cases b <;> decide

/-- `bitF b` is a bit. -/
theorem bitF_mul_self (b : Bool) : (Mldsa.Bits.bitF b : K) * Mldsa.Bits.bitF b = Mldsa.Bits.bitF b := by
  cases b <;> simp [Mldsa.Bits.bitF]

/-- Whether `bitF b` is `1` is `b`. -/
theorem decide_bitF (b : Bool) : decide (Mldsa.Bits.bitF (R := K) b = 1) = b := by
  cases b <;> decide

/-- Entry `p < size` of an array is a member. -/
theorem getD_mem {xs : Array Src} {p : Nat} (hp : p < xs.size) : xs.getD p .zero ∈ xs := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hp, Option.getD_some]
  exact Array.getElem_mem hp

/-- Wires each forced to a bit by the rows are bits. -/
theorem allBits_of_getD {g : Gb} {xs : Array Src}
    (h : ∀ k < xs.size, ∀ val, RSat val g →
      val (xs.getD k .zero) * val (xs.getD k .zero) = val (xs.getD k .zero)) :
    AllBits g xs := fun val hv x hx => by
  obtain ⟨k, hk, rfl⟩ := Array.mem_iff_getElem.1 hx
  have := h k hk val hv
  rwa [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk, Option.getD_some] at this

/-- **Two byte strings of one length with the same bits are equal.** -/
theorem bytes_ext_of_length {a b : Spec.Bytes} {L : Nat} (ha : a.length = L) (hb : b.length = L)
    (h : ∀ p < 8 * L, Spec.bitOf a p = Spec.bitOf b p) : a = b := by
  refine List.ext_getElem (ha.trans hb.symm) fun j hja hjb => ?_
  refine UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun t => ?_)
  by_cases ht : t < 8
  · have := h (8 * j + t) (by omega)
    simp only [Spec.bitOf] at this
    rwa [show (8 * j + t) / 8 = j by omega, show (8 * j + t) % 8 = t by omega, List.getD_eq_getElem _ _ hja,
      List.getD_eq_getElem _ _ hjb] at this
  · have h8 : ∀ x : UInt8, x.toNat < 2 ^ t := fun x =>
      lt_of_lt_of_le x.toNat_lt (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow (h8 _), Nat.testBit_lt_two_pow (h8 _)]

/-! ## Wires spelling bytes -/

/-- **The wires `msg` spell the `L` bytes `M val`**: `8L` wires, bits under the rows, and wire `p` reads bit `p` of
`M val` (bit `p % 8` of byte `p / 8`) under every valuation satisfying `g`. -/
structure Spell (g : Gb) (msg : Array Src) (M : (Src → K) → Spec.Bytes) (L : Nat) : Prop where
  /-- `8L` wires. -/
  size : msg.size = 8 * L
  /-- `L` bytes. -/
  length : ∀ val, (M val).length = L
  /-- Each wire a bit under the rows. -/
  bits : AllBits g msg
  /-- Wire `p` reads bit `p` of `M val`. -/
  spell : ∀ p < 8 * L, Forced g fun val => val (msg.getD p .zero) = Mldsa.Bits.bitF (R := K) (Spec.bitOf (M val) p)

/-- `Spell` survives an extension. -/
theorem Spell.of_ext {g g' : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (h : Ext g g')
    (hm : Spell g msg M L) : Spell g' msg M L :=
  ⟨hm.size, hm.length, hm.bits.of_ext h, fun p hp => (hm.spell p hp).of_ext h⟩

/-- A message in `Mldsa.Link`'s form spells its bytes. -/
theorem Spell.of_msgForcedR {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat}
    (hm : MsgForcedR g msg M L) : Spell g msg M L :=
  ⟨hm.1, hm.2.1, allBits_of_getD fun k hk val hv => by
      rw [hm.2.2 k (hm.1 ▸ hk) val hv]
      exact bitF_mul_self _,
    fun p hp => (hm.2.2 p hp).forced⟩

/-- **Bits spell the bytes they read**, under the rows alone (`Mldsa.Link`'s form). -/
theorem msgForcedR_readBytes {g : Gb} {msg : Array Src} {L : Nat} (hs : msg.size = 8 * L) (hb : AllBits g msg) :
    MsgForcedR g msg (readBytes msg L) L :=
  ⟨hs, readBytes_length msg L, fun p hp val hv => by
    show _ = _
    rw [readBytes, Membership.F0.PcsCircuit.bitOf_bytesOfBits _ _ _ hp,
      bitF_decide (hb val hv _ (getD_mem (hs ▸ hp)))]⟩

/-- **The bytes the wires spell are the bytes they read**, under every satisfying valuation. -/
theorem Spell.readBytes_eq {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat}
    (hm : Spell g msg M L) {val : Src → K} (hv : GSat val g) : readBytes msg L val = M val :=
  bytes_ext_of_length (readBytes_length msg L val) (hm.length val) fun p hp => by
    rw [readBytes, Membership.F0.PcsCircuit.bitOf_bytesOfBits _ _ _ hp, hm.spell p hp val hv, decide_bitF]

/-- A concatenation of spelling wires spells the concatenation. -/
theorem Spell.append {g : Gb} {a c : Array Src} {A C : (Src → K) → Spec.Bytes} {La Lc : Nat}
    (ha : Spell g a A La) (hc : Spell g c C Lc) : Spell g (a ++ c) (fun val => A val ++ C val) (La + Lc) := by
  refine ⟨by rw [Array.size_append, ha.size, hc.size]; ring,
    fun val => by rw [List.length_append, ha.length, hc.length],
    fun val hv x hx => ?_, fun p hp val hv => ?_⟩
  · rcases Array.mem_append.1 hx with hx | hx
    · exact ha.bits val hv x hx
    · exact hc.bits val hv x hx
  · show val _ = _
    rw [Base.getD_append, ha.size, Base.Keccak.bitOf_append, ha.length val]
    by_cases h : p < 8 * La
    · rw [ite_eq_left h, ite_eq_left h]
      exact ha.spell p h val hv
    · rw [ite_eq_right h, ite_eq_right h]
      exact hc.spell (p - 8 * La) (by omega) val hv

/-- Constant bits spell their bytes. -/
theorem spell_constantBits (g : Gb) (bytes : Spec.Bytes) :
    Spell g (constantBits bytes) (fun _ => bytes) bytes.length :=
  Spell.of_msgForcedR (msgForcedR_constantBits g bytes)

/-- **SHAKE256 of spelling wires** (`Mldsa.Link`'s `spec_shake256` on the bytes they read): for `n ≤ 136` bytes out, the
output wires spell `Mldsa.Shake.shake256 (M val) n`. -/
theorem spec_shake256_spell {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (n : Nat)
    (hn : n ≤ 136) (hm : Spell g msg M L) :
    GSpecAt (Gb.shake256 msg (8 * n)) g fun out g' => Spell g' out (fun val => Mldsa.Shake.shake256 (M val) n) n :=
  (spec_shake256 n hn (msgForcedR_readBytes hm.size hm.bits)).mono fun out g' he _ ⟨hsize, hk⟩ =>
    ⟨hsize, fun val => Mldsa.Shake.shake256_length _ hn,
      allBits_of_getD fun k hk' val hv => by
        rw [hk k (hsize ▸ hk') val hv]
        exact bitF_mul_self _,
      fun p hp val hv => by
        show val _ = _
        rw [hk p hp val hv.toRSat, (hm.of_ext he).readBytes_eq hv]⟩

/-! ## The three calls -/

/-- **`c̃ = H(μ ‖ w1, 64)`**: when `μ`'s wires spell the `64` bytes `Mu val` and `w1`'s the `1024` bytes `W val`, the
`512` output wires spell `Mldsa.Shake.shake256 (Mu val ++ W val) 64`. -/
theorem spec_ctilde {g : Gb} {mu w1 : Array Src} {Mu W : (Src → K) → Spec.Bytes} (hmu : Spell g mu Mu 64)
    (hw : Spell g w1 W 1024) :
    GSpecAt (Gb.shake256 (mu ++ w1) (8 * ctildeBytes)) g fun ct g' =>
      Spell g' ct (fun val => Mldsa.Shake.shake256 (Mu val ++ W val) 64) 64 :=
  spec_shake256_spell 64 (by omega) (hmu.append hw)

/-- **The stream `H(c̃)`'s first block**: when `c̃`'s wires spell the `64` bytes `C val`, the `1088` output wires
spell `Mldsa.Shake.shake256 (C val) 136`. -/
theorem spec_stream {g : Gb} {ct : Array Src} {C : (Src → K) → Spec.Bytes} (hc : Spell g ct C 64) :
    GSpecAt (Gb.shake256 ct 1088) g fun s g' => Spell g' s (fun val => Mldsa.Shake.shake256 (C val) 136) 136 :=
  spec_shake256_spell 136 le_rfl hc

/-- **The frame's message `h40("mldsa87-msg", μ)`**: when `μ`'s wires spell `Mu val`, the `320` output wires of SHAKE256
of the constant tag and `μ` spell `Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (Mu val)` (`Mldsa.Shake`'s `bitOf_h40`). -/
theorem spec_msg {g : Gb} {mu : Array Src} {Mu : (Src → K) → Spec.Bytes} (hmu : Spell g mu Mu 64) :
    GSpecAt (Gb.shake256 (constantBits (Spec.Frame.tag32 Spec.Mldsa.Circuit.msgTag) ++ mu) 320) g fun out g' =>
      Spell g' out (fun val => Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (Mu val)) 40 := by
  have hm := (spell_constantBits g (Spec.Frame.tag32 Spec.Mldsa.Circuit.msgTag)).append hmu
  refine (spec_shake256_bits 320 (by omega) (msgForcedR_readBytes hm.size hm.bits)).mono
    fun out g' he _ ⟨hsize, hk⟩ => ⟨hsize, fun val => h40_length _ _, allBits_of_getD fun k hk' val hv => ?_,
      fun p hp val hv => ?_⟩
  · show val _ * val _ = val _
    rw [hk k (hsize ▸ hk') val hv]
    exact bitF_mul_self _
  · show val _ = _
    rw [hk p hp val hv.toRSat, (hm.of_ext he).readBytes_eq hv, Mldsa.Shake.bitOf_h40 _ _ hp]

/-- An array's list reads as the array. -/
theorem toList_getD (xs : Array Src) (i : Nat) : xs.toList.getD i .zero = xs.getD i .zero := by
  rw [List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?, Array.getElem?_toList]

/-- **The public words**: wires spelling `h40("mldsa87-msg", Mu val)`, packed by `public_words`
(`publicWordWires`), give `Mldsa.Wire`'s packed words `Spec.wordsOf 5 (h40 …)` under every satisfying valuation. -/
theorem packedWord_msg {g : Gb} {msg : Array Src} {Mu : (Src → K) → Spec.Bytes}
    (hm : Spell g msg (fun val => Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (Mu val)) 40) {val : Src → K}
    (hv : GSat val g) {k : Nat}
    (hk : k < publicWords) :
    Mldsa.Wire.packedWord val ((publicWordWires msg.toList).getD k []) =
      (Spec.wordsOf 5 (Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (Mu val))).getD k 0 :=
  Mldsa.Wire.packedWord_bytes val msg.toList _ (h40_length _ _)
    (fun i hi => by rw [toList_getD]; exact hm.spell i hi val hv) k hk

/-- **`run`'s last step**: the message `h40("mldsa87-msg", μ)` and the public wires `run` returns, `publicWordWires`
of the message's wires. When `μ`'s wires spell `Mu val`, the returned wires' packed words are
`Spec.wordsOf 5 (h40 Spec.Mldsa.Circuit.msgTag (Mu val))` under every valuation satisfying the final state. -/
theorem spec_msgWords {g : Gb} {mu : Array Src} {Mu : (Src → K) → Spec.Bytes} (hmu : Spell g mu Mu 64) :
    GSpecAt (do
        let msg ← Gb.shake256 (constantBits (Spec.Frame.tag32 Spec.Mldsa.Circuit.msgTag) ++ mu) 320
        pure (publicWordWires msg.toList)) g
      fun pub g' => Forced g' fun val => ∀ k < publicWords,
        Mldsa.Wire.packedWord val (pub.getD k []) =
          (Spec.wordsOf 5 (Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (Mu val))).getD k 0 :=
  (spec_msg hmu).bind fun _ _ _ _ hm => GSpecAt.pure fun _ hv _ hk => packedWord_msg hm hv hk

end Mldsa.Run

end
