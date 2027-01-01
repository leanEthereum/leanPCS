-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Link.Spec
public import Mldsa.Circuit.ShakeSim
public import Mldsa.Shake.Shake256
public import LeanPCS.Spec.Mldsa.Circuit.Verify
import Membership.F0.Chi.BridgeBuild

/-!
# Keccak-f[1600] and SHAKE256 on the builder, from `Mldsa.Shake` through `Mldsa.Circuit`'s simulation

`Mldsa.Shake` (`Mldsa.Shake`) states what SHAKE256's rows compute on the proofs' builder
(`Membership.F0.ChiCircuit.BuildM`): `Spec`, `Computes` over every valuation satisfying the builder's rows
(`Mldsa.Shake.Sat`). `Mldsa.Circuit` (`Mldsa.Circuit`) shows the circuit's `Gb.keccakF` and `Gb.shake256` build the same
rows (`SimG`, read through `gTr`). Here:

- `rsat_iff_sat`: `RSat val g` is `Mldsa.Shake`'s `Sat (val ∘ srcOf) (gTr g)`; so `Mldsa.Shake`'s `Computes` on `gTr g`
  is `ForcedR` on `g` (`forcedR_of_computes`, `computes_of_forcedR`);
- `GFrame`: a run that extends its state and keeps the caches sound (no postcondition), for every gadget the Keccak and
  SHAKE256 code calls, loops and folds of them, so `frame_round`, `frame_keccakF`, `frame_shake256`;
- `GSpecAt.of_sim`: a run simulated by a builder run satisfying `Mldsa.Shake`'s `Spec` satisfies its postcondition, read
  on `gTr`;
- **`spec_keccakF`** (lanes, `Mldsa.Shake.spec_keccakF_lanes`), **`spec_shake256_bits`**, **`spec_shake256`**
  (`Mldsa.Shake.spec_shake256`): for a message whose sources read the bits of `M val` under every valuation satisfying
  the rows (`MsgForcedR`), the output's sources read SHAKE256's; `msgForcedR_constantBits` for the circuit's
  messages (`c̃ = H(μ ‖ w1)`, the stream `H(c̃)`, `h40("mldsa87-msg", μ)`);
- `bytes_ext`: byte strings of one length with the same bits are equal.
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Link

open Spec.Field Spec.Membership Spec.Mldsa.Circuit
open Membership.F0
open Membership.F0.ChiBridge (srcTr srcOf rowTr)

/-! ## Frames -/

/-- A run that extends every state and keeps its caches sound (a structure, so that tactics do not unfold it). -/
structure GFrame {α : Type} (m : GbM α) : Prop where
  /-- From every state. -/
  run : ∀ g, GSpecAt m g fun _ _ => True

/-- A run with a specification from every state is a frame. -/
theorem GFrame.of_spec {α : Type} {m : GbM α} {P : Gb → α → Gb → Prop} (h : ∀ g, GSpecAt m g (P g)) : GFrame m :=
  ⟨fun g => (h g).mono fun _ _ _ _ _ => trivial⟩

/-- `pure` is a frame. -/
theorem GFrame.pure {α : Type} (a : α) : GFrame (Pure.pure a : GbM α) := ⟨fun _ => GSpecAt.pure trivial⟩

/-- Frames compose. -/
theorem GFrame.bind {α β : Type} {m : GbM α} {f : α → GbM β} (hm : GFrame m) (hf : ∀ a, GFrame (f a)) :
    GFrame (m >>= f) := ⟨fun g => (hm.run g).bind fun a g' _ _ _ => (hf a).run g'⟩

/-- Both branches frames, the `if` is. -/
theorem GFrame.ite {α : Type} {c : Prop} [Decidable c] {t e : GbM α} (ht : GFrame t) (he : GFrame e) :
    GFrame (if c then t else e) := by
  split
  · exact ht
  · exact he

/-- A `for` loop over a list of frames is one. -/
theorem GFrame.forIn_list {β δ : Type} (l : List δ) (f : δ → β → GbM (ForInStep β)) (h : ∀ x s, GFrame (f x s))
    (init : β) : GFrame (forIn l init f) := by
  induction l generalizing init with
  | nil => exact GFrame.pure init
  | cons x l ih =>
    rw [List.forIn_cons]
    refine GFrame.bind (h x init) fun r => ?_
    cases r with
    | done b => exact GFrame.pure b
    | yield b => exact ih b

/-- A `for` loop over a range of frames is one. -/
theorem GFrame.forIn_range {β : Type} (a b : Nat) (f : Nat → β → GbM (ForInStep β)) (h : ∀ x s, GFrame (f x s))
    (init : β) : GFrame (forIn [a:b] init f) := by
  rw [forIn_range_eq]
  exact GFrame.forIn_list _ f h init

/-- A fold of frames is one. -/
theorem GFrame.foldlM_list {β δ : Type} (l : List δ) (f : β → δ → GbM β) (h : ∀ s x, GFrame (f s x)) (init : β) :
    GFrame (l.foldlM f init) := by
  induction l generalizing init with
  | nil => exact GFrame.pure init
  | cons x l ih =>
    rw [List.foldlM_cons]
    exact GFrame.bind (h init x) ih

/-- `not` is a frame. -/
theorem frame_not (a : Src) : GFrame (Gb.not a) := GFrame.of_spec (spec_not a)
/-- `xor` is a frame. -/
theorem frame_xor (a b : Src) : GFrame (Gb.xor a b) := GFrame.of_spec (spec_xor a b)
/-- `chi` is a frame. -/
theorem frame_chi (a b c : Src) : GFrame (Gb.chi a b c) := GFrame.of_spec (spec_chi a b c)
/-- `require` is a frame. -/
theorem frame_require (b : Bool) : GFrame (Gb.require b) := GFrame.of_spec (spec_require b)

/-- A Keccak round extends its state and keeps the caches. -/
theorem frame_round (a : Build.WireState) (rc : UInt64) : GFrame (Gb.round a rc) := by
  unfold Gb.round Spec.Membership.Gates.round
  dsimp only
  repeat' first
    | intro _
    | exact GFrame.pure _
    | exact frame_xor _ _
    | exact frame_not _
    | exact frame_chi _ _ _
    | apply GFrame.ite
    | apply GFrame.forIn_range
    | apply GFrame.bind

/-- Keccak-f[1600] extends its state and keeps the caches. -/
theorem frame_keccakF (a : Build.WireState) : GFrame (Gb.keccakF a) :=
  GFrame.foldlM_list _ _ (fun s rc => frame_round s rc) a

/-- SHAKE256 extends its state and keeps the caches. -/
theorem frame_shake256 (message : Array Src) (outBits : Nat) : GFrame (Gb.shake256 message outBits) := by
  rw [Mldsa.Circuit.shake256_eq]
  unfold Mldsa.Circuit.QG.shakeG
  refine GFrame.bind (frame_require _) fun _ => GFrame.bind (GFrame.forIn_range 0 _ _ (fun k st => ?_) _)
    fun _ => GFrame.pure _
  refine GFrame.bind ?_ fun st => GFrame.bind (frame_keccakF st) fun st => GFrame.pure _
  unfold Mldsa.Circuit.QG.absorbG
  exact GFrame.forIn_range 0 _ _ (fun b r => GFrame.bind (frame_xor _ _) fun _ => GFrame.pure _) _

/-! ## Valuations of `g` and of `gTr g` -/

/-- The circuit's public rows are the builder's. -/
theorem publicRows_eq : Spec.Membership.publicRows = ChiCircuit.publicRows := rfl

/-- Row `r ≥ 8` of `gTr g` is `rowTr` of `g`'s row `r − 8`. -/
theorem gTr_getD (g : Gb) {r : Nat} (h8 : ChiCircuit.publicRows ≤ r) :
    (Mldsa.Circuit.gTr g).rows.getD r ChiCircuit.Row.idle = rowTr (g.rows.getD (r - ChiCircuit.publicRows) idle) := by
  simp only [Mldsa.Circuit.gTr, Array.getD_eq_getD_getElem?, Array.getElem?_append, Array.size_replicate,
    Nat.not_lt.2 h8, ite_false, Array.getElem?_map]
  cases g.rows[r - ChiCircuit.publicRows]? <;> rfl

/-- The gate of a translated row under a translated valuation. -/
theorem gate_rowTr (val : Src → K) (row : Row) :
    Mldsa.Shake.gate (val ∘ srcOf) (rowTr row) = gateV val row := by
  simp [Mldsa.Shake.gate, rowTr, gateV]

/-- **`RSat val g` is `Mldsa.Shake`'s `Sat` of `gTr g`**, the valuation read through `srcOf`. -/
theorem rsat_iff_sat (val : Src → K) (g : Gb) : RSat val g ↔ Mldsa.Shake.Sat (val ∘ srcOf) (Mldsa.Circuit.gTr g) := by
  constructor
  · intro hv
    refine ⟨hv.zero, hv.one, fun r h8 hr => ?_⟩
    rw [Mldsa.Circuit.gTr_size] at hr
    rw [gTr_getD g h8, gate_rowTr]
    exact hv.row (by rw [publicRows_eq]; exact h8) hr
  · intro hs
    refine ⟨hs.1, hs.2.1, fun i hi => ?_⟩
    have h := hs.2.2 (publicRows + i) (by rw [publicRows_eq]; omega)
      (by rw [Mldsa.Circuit.gTr_size]; omega)
    rw [gTr_getD g (by rw [← publicRows_eq]; omega), gate_rowTr, ← publicRows_eq, Nat.add_sub_cancel_left] at h
    exact h

/-- A valuation of `Mldsa.Shake`'s sources read back on the circuit's. -/
theorem comp_srcTr_srcOf (val : ChiCircuit.Src → K) : (val ∘ srcTr) ∘ srcOf = val := by
  funext s
  simp

/-- A valuation of the circuit's sources read on `Mldsa.Shake`'s and back. -/
theorem comp_srcOf_srcTr (val : Src → K) : (val ∘ srcOf) ∘ srcTr = val := by
  funext s
  simp

/-- **`Mldsa.Shake`'s `Computes` on `gTr g` is `ForcedR` on `g`.** -/
theorem forcedR_of_computes {g : Gb} {a : Src} {f : (ChiCircuit.Src → K) → Bool}
    (h : Mldsa.Shake.Computes (Mldsa.Circuit.gTr g) (srcTr a) f) :
    ForcedR g fun val => val a = Mldsa.Bits.bitF (R := K) (f (val ∘ srcOf)) := fun val hv => by
  have := h (val ∘ srcOf) ((rsat_iff_sat val g).1 hv)
  simpa using this

/-- **`ForcedR` on `g` is `Mldsa.Shake`'s `Computes` on `gTr g`.** -/
theorem computes_of_forcedR {g : Gb} {a : Src} {F : (Src → K) → Bool}
    (h : ForcedR g fun val => val a = Mldsa.Bits.bitF (R := K) (F val)) :
    Mldsa.Shake.Computes (Mldsa.Circuit.gTr g) (srcTr a) fun val' => F (val' ∘ srcTr) := fun val' hv' => by
  have := h (val' ∘ srcTr) ((rsat_iff_sat _ g).2 (by rw [comp_srcTr_srcOf]; exact hv'))
  simpa using this

/-- **A simulated run inherits `Mldsa.Shake`'s specification**, its postcondition read on `gTr`. -/
theorem GSpecAt.of_sim {α β : Type} {p : GbM α} {q : ChiCircuit.BuildM β} {R : α → β → Prop} (hf : GFrame p)
    (hs : Mldsa.Circuit.SimG p q R) (g : Gb) {P : β → ChiCircuit.Builder → Prop}
    (hq : Mldsa.Shake.Spec q (Mldsa.Circuit.gTr g) P) :
    GSpecAt p g fun a g' => ∃ c, R a c ∧ P c (Mldsa.Circuit.gTr g') := fun hc => by
  obtain ⟨he, hc', _⟩ := hf.run g hc
  obtain ⟨hR, heq⟩ := hs g
  obtain ⟨_, hP⟩ := hq (by rw [Mldsa.Circuit.gTr_size, ← publicRows_eq]; omega)
  refine ⟨he, hc', _, hR, ?_⟩
  have hg : grun p g = Mldsa.Circuit.grun p g := rfl
  rw [hg, ← heq]
  exact hP

/-! ## Messages and SHAKE256 -/

/-- **A message of `L` bytes `M val`**: source `p < 8L` reads bit `p` of `M val` (byte order, low bit first) under every
valuation satisfying the rows. -/
def MsgForcedR (g : Gb) (msg : Array Src) (M : (Src → K) → Spec.Bytes) (L : Nat) : Prop :=
  msg.size = 8 * L ∧ (∀ val, (M val).length = L) ∧
    ∀ p < 8 * L, ForcedR g fun val => val (msg.getD p .zero) = Mldsa.Bits.bitF (R := K) (Spec.bitOf (M val) p)

/-- Extensions keep a message. -/
theorem MsgForcedR.of_ext {g g' : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (h : Ext g g')
    (hm : MsgForcedR g msg M L) : MsgForcedR g' msg M L :=
  ⟨hm.1, hm.2.1, fun p hp => (hm.2.2 p hp).of_ext h⟩

/-- A message read on `gTr g` is `Mldsa.Shake`'s. -/
theorem MsgForcedR.toComputes {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat}
    (hm : MsgForcedR g msg M L) :
    Mldsa.Shake.MsgComputes (Mldsa.Circuit.gTr g) (msg.map srcTr) (fun val' => M (val' ∘ srcTr)) L :=
  ⟨by rw [Array.size_map, hm.1], fun val' => hm.2.1 _, fun p hp => by
    rw [Membership.F0.ChiBridge.getD_map_srcTr]
    exact computes_of_forcedR (hm.2.2 p hp)⟩

/-- The constant bits of a byte string (`constant_bits`) spell it. -/
theorem msgForcedR_constantBits (g : Gb) (bytes : Spec.Bytes) :
    MsgForcedR g (constantBits bytes) (fun _ => bytes) bytes.length := by
  refine ⟨by simp [constantBits], fun _ => rfl, fun p hp val hv => ?_⟩
  simp only [constantBits, Array.getD_eq_getD_getElem?, Array.getElem?_map, Array.getElem?_range, hp, ite_true,
    Option.map_some, Option.getD_some]
  simp only [Spec.bitOf]
  have hb := ChiBridge.u8_bit (bytes.getD (p / 8) 0) (p % 8) (Nat.mod_lt p (by omega : 8 > 0))
  split
  · next h => rw [hv.one, hb.1 h]; rfl
  · next h => rw [hv.zero, show (bytes.getD (p / 8) 0).toNat.testBit (p % 8) = false from
      Bool.eq_false_iff.2 fun h' => h (hb.2 h')]; rfl

/-- **The circuit's SHAKE256, bit by bit** (`Mldsa.Shake`'s `spec_shake256_bits`): for a message of `L` bytes `M val`,
output source
`k < outBits ≤ 1088` reads bit `k` of SHAKE256's final state of `M val`, under every valuation satisfying the rows. -/
theorem spec_shake256_bits {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (outBits : Nat)
    (hout : outBits ≤ 1088) (hm : MsgForcedR g msg M L) :
    GSpecAt (Gb.shake256 msg outBits) g fun out g' => out.size = outBits ∧
      ∀ k < outBits, ForcedR g' fun val => val (out.getD k .zero) =
        Mldsa.Bits.bitF (R := K) (Base.Keccak.laneBits (Mldsa.Shake.shakeState (M val)) (k / 64) (k % 64)) := by
  refine (GSpecAt.of_sim (frame_shake256 msg outBits) (Mldsa.Circuit.sim_shake256 msg outBits) g
    (Mldsa.Shake.spec_shake256_bits outBits hout hm.toComputes)).mono fun out g' _ _ ⟨c, hc, hsize, hk⟩ => ?_
  subst hc
  refine ⟨by simpa using hsize, fun k hk' val hv => ?_⟩
  have := forcedR_of_computes (g := g') (a := out.getD k .zero)
    (by rw [← Membership.F0.ChiBridge.getD_map_srcTr]; exact hk k hk') val hv
  simp only [comp_srcOf_srcTr] at this
  exact this

/-- **The circuit's SHAKE256 computes SHAKE256** (`Mldsa.Shake`'s `spec_shake256`): for `outBits = 8 n ≤ 1088`, output
source `k` reads bit `k` of `shake256 (M val) n`, under every valuation satisfying the rows. -/
theorem spec_shake256 {g : Gb} {msg : Array Src} {M : (Src → K) → Spec.Bytes} {L : Nat} (n : Nat) (hn : n ≤ 136)
    (hm : MsgForcedR g msg M L) :
    GSpecAt (Gb.shake256 msg (8 * n)) g fun out g' => out.size = 8 * n ∧
      ∀ k < 8 * n, ForcedR g' fun val => val (out.getD k .zero) =
        Mldsa.Bits.bitF (R := K) (Spec.bitOf (Mldsa.Shake.shake256 (M val) n) k) := by
  refine (GSpecAt.of_sim (frame_shake256 msg (8 * n)) (Mldsa.Circuit.sim_shake256 msg (8 * n)) g
    (Mldsa.Shake.spec_shake256 n hn hm.toComputes)).mono fun out g' _ _ ⟨c, hc, hsize, hk⟩ => ?_
  subst hc
  refine ⟨by simpa using hsize, fun k hk' val hv => ?_⟩
  have := forcedR_of_computes (g := g') (a := out.getD k .zero)
    (by rw [← Membership.F0.ChiBridge.getD_map_srcTr]; exact hk k hk') val hv
  simp only [comp_srcOf_srcTr] at this
  exact this

/-! ## Bytes as bits -/

/-- Bit `j < 8` of byte `i` of a byte string. -/
theorem bitOf_byte (a : Spec.Bytes) (i j : Nat) (hj : j < 8) :
    Spec.bitOf a (8 * i + j) = (a.getD i 0).toNat.testBit j := by
  rw [Spec.bitOf, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega]

/-- **Byte strings of one length with the same bits are equal.** -/
theorem bytes_ext {a b : Spec.Bytes} (hl : a.length = b.length)
    (h : ∀ p < 8 * a.length, Spec.bitOf a p = Spec.bitOf b p) : a = b := by
  refine List.ext_getElem hl fun i h1 h2 => UInt8.toNat_inj.mp (Nat.eq_of_testBit_eq fun j => ?_)
  by_cases hj : j < 8
  · have e := h (8 * i + j) (by omega)
    rw [bitOf_byte a i j hj, bitOf_byte b i j hj, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at e
    exact e
  · have hlt : ∀ u : UInt8, u.toNat < 2 ^ j := fun u =>
      lt_of_lt_of_le u.toNat_lt (Nat.pow_le_pow_right (by omega) (by omega))
    rw [Nat.testBit_lt_two_pow (hlt _), Nat.testBit_lt_two_pow (hlt _)]

end Mldsa.Link

end
