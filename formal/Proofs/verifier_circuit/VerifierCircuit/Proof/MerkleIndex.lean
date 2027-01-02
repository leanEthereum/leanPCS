module

public import VerifierCircuit.Proof.MerkleGadgets
public import VerifierCircuit.Proof.FinishWindow
import LeanPcs.Field
import LeanVM.Parameters.MulN

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters Spec.VerifierCircuit
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)

private theorem mulN_two : ∀ a < 63, LeanVM.Parameters.mulN (2 ^ a) 2 = 2 ^ (a + 1) := by
  decide +kernel

private theorem ofBits_two_pow : ∀ a < 64, K.ofBits (2 ^ a) = K.ofBits 2 ^ a
  | 0, _ => rfl
  | a + 1, h => by
    rw [pow_succ (K.ofBits 2), ← ofBits_two_pow a (by omega), ← LeanVM.Parameters.ofBits_mulN,
      mulN_two a (by omega)]

theorem ofBits_two_pow_mul {a b : Nat} (h : a + b < 64) :
    K.ofBits (2 ^ a) * K.ofBits (2 ^ b) = K.ofBits (2 ^ (a + b)) := by
  rw [ofBits_two_pow a (by omega), ofBits_two_pow b (by omega), ofBits_two_pow _ h, pow_add]

theorem packed_bits (w : Word → UInt64) (base : Base w) (ids : List Word) (start : Nat)
    (fits : start + ids.length ≤ 64) (ok : ∀ i ∈ ids, IsBit ⟨w i⟩) :
    packedLimbs w (ids.map Val.ofWord) start = K.ofBits (bitsNat (ids.map (w · == 1)) * 2 ^ start) := by
  have lt : bitsNat (ids.map (w · == 1)) * 2 ^ start < 2 ^ 64 := by
    have := bitsNat_lt (ids.map (w · == 1))
    rw [List.length_map] at this
    calc _ < 2 ^ ids.length * 2 ^ start := Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ (start + ids.length) := by rw [← Nat.pow_add, Nat.add_comm]
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) fits
  suffices h : (packedLimbs w (ids.map Val.ofWord) start).lane =
      UInt64.ofNat (bitsNat (ids.map (w · == 1)) * 2 ^ start) from congrArg K.ofLane h
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat_of_lt' lt]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [packed_word_bit w base ids start j fits ok, Nat.testBit_mul_two_pow,
    Nat.testBit_eq_decide_div_mod_eq (x := bitsNat _), bitsNat_bit]
  cases (ids.map (w · == 1)).getD (j - start) false <;> rfl

theorem booleans_checked {s : Builder} (hs : Allocated s) (bs : List Bool) :
    Checked s (booleans bs)
      (fun l b => ∃ ids : List Word, l = ids.map Val.ofWord ∧ ids.length = bs.length ∧
        ∀ i ∈ ids, i < b.values.size)
      (fun w l => ∃ ids : List Word, l = ids.map Val.ofWord ∧ ∀ i ∈ ids, IsBit ⟨w i⟩) := by
  obtain ⟨ids, t, run, names, checks⟩ := booleans_spec hs bs
  constructor
  intro l b he
  rw [run] at he
  cases he
  refine ⟨checks.allocated, checks.size, ⟨ids, rfl, names.length_eq.symm, fun i hi => ?_⟩,
    fun w base hw => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hi
    exact (names.get (names.length_eq ▸ hk) hk).1
  · obtain ⟨cp, bits⟩ := (checks.copies w ⟨base.zero, base.one⟩ hw.1).mp hw.2
    exact ⟨⟨checks.back w ⟨base.zero, base.one⟩ hw.1, cp⟩, ids, rfl, bits⟩

theorem pack_checked {s : Builder} (hs : Allocated s) (vs : List Val) (n : Nat)
    (fits : n + vs.length ≤ 64) (hb : ∀ a ∈ vs, ValBound a s) :
    Checked s (pack vs n) ValBound (fun w v => eval w v = ofK (packedLimbs w vs n)) :=
  Checked.ofReplay (pack_replay hs vs n fits hb) fun w base =>
    pack_reads w ⟨base.zero, base.one⟩ vs n fits

end VerifierCircuit.Proof
