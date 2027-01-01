module

public import VerifierCircuit.Proof.MerkleRun
public import VerifierCircuit.Proof.Shuffle
public import Spec.VerifierCircuit.Merkle
import Mathlib.Algebra.CharP.Two
import Batteries.Control.Lemmas
import Mathlib.Data.Option.Basic

@[expose] public section

namespace VerifierCircuit.Proof

open LeanVM.Parameters LeanVM.Protocol.KeccakHash Spec.VerifierCircuit
open LeanVM.Protocol.Verifier (eOfNat gen)
open LeanVM (decEqFinFunction bitLength log2Ceil)
open LeanVM.Semantics (KeccakState keccakF1600)
open LeanVM.Protocol (Digest256)

theorem constant_bound (v : E) (s : Builder) : ValBound (Val.constant v) s := fun _ h => nomatch h

theorem add_checked {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s)
    (hb : ValBound b s) :
    Checked s (a.add b) ValBound (fun w v => eval w v = eval w a + eval w b) :=
  Checked.ofReplay (add_replay hs a b ha hb) (fun w base => Emits.reads (add_emits w base.oneExt a b))

theorem mul_checked {s : Builder} (hs : Allocated s) {a b : Val} (ha : ValBound a s)
    (hb : ValBound b s) :
    Checked s (a.mul b) ValBound (fun w v => eval w v = eval w a * eval w b) :=
  Checked.ofReplay (mul_replay hs a b ha hb) (fun w base => mul_reads w base.oneExt base.zeroExt a b)

theorem limbs_checked {s : Builder} (hs : Allocated s) {v : Val} (hv : ValBound v s) :
    Checked s v.limbs Bounded (fun w d => readExt w d = eval w v) :=
  Checked.ofReplay (limbs_replay hs v hv) (fun w base => limbs_reads w base.oneExt v)

theorem ofWord_eval (w : Word → UInt64) (hz : w 0 = 0) (i : Word) :
    eval w (Val.ofWord i) = ofK ⟨w i⟩ := by
  simp [eval, Val.ofWord, Val.fromLimbs, readExt, hz, ofK]
  rfl

theorem ofWord_bound {s : Builder} (hs : Allocated s) {i : Word} (hi : i < s.values.size) :
    ValBound (Val.ofWord i) s := by
  rintro x hx
  simp only [Val.ofWord, Val.fromLimbs, Option.some.injEq] at hx
  subst hx
  intro j hj
  simp only [Vector.toList_mk, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact hi
  all_goals exact Nat.lt_trans Nat.zero_lt_one hs.base

def PackedBound (p : Merkle.Packed) (s : Builder) : Prop := ValBound p.1 s ∧ ValBound p.2 s

theorem PackedBound.grow {p : Merkle.Packed} {s t : Builder} (h : PackedBound p s)
    (size : s.values.size ≤ t.values.size) : PackedBound p t :=
  ⟨valBound_grow h.1 size,valBound_grow h.2 size⟩

/-- A bit as a field element. -/
def bitE (b : Bool) : E := if b then 1 else 0

/-- The number with these binary digits, the low digit first. -/
def bitsNat (bs : List Bool) : Nat := bs.foldr (fun b n => 2 * n + b.toNat) 0

theorem bitsNat_cons (b : Bool) (B : List Bool) : bitsNat (b :: B) = 2 * bitsNat B + b.toNat := rfl

theorem bitsNat_lt : ∀ bs : List Bool, bitsNat bs < 2 ^ bs.length
  | [] => Nat.one_pos
  | b :: bs => by
    have := bitsNat_lt bs
    have := Bool.toNat_le b
    rw [bitsNat_cons, List.length_cons, Nat.pow_succ]
    omega

/-- The bits from `k` on make the number divided by `2 ^ k`. -/
theorem bitsNat_drop : ∀ (bs : List Bool) (k : Nat), bitsNat (bs.drop k) = bitsNat bs / 2 ^ k
  | _, 0 => by simp
  | [], _ + 1 => by simp [bitsNat]
  | b :: bs, k + 1 => by
    have := Bool.toNat_le b
    rw [List.drop_succ_cons, bitsNat_drop bs k, bitsNat_cons, Nat.pow_succ',
      ← Nat.div_div_eq_div_mul]
    congr 1
    omega

theorem bitsNat_bit : ∀ (bs : List Bool) (k : Nat),
    bitsNat bs / 2 ^ k % 2 = (bs.getD k false).toNat
  | [], _ => by simp [bitsNat]
  | b :: bs, 0 => by
    have := Bool.toNat_le b
    simp only [bitsNat_cons, pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | b :: bs, k + 1 => by
    rw [← bitsNat_drop, List.drop_succ_cons, bitsNat_drop, List.getD_cons_succ, bitsNat_bit bs k]

theorem Checked.guard {α : Type} {s : Builder} {p : Prop} [Decidable p] {f : Build α}
    {B : α → Builder → Prop} {P : (Word → UInt64) → α → Prop} (h : p → Checked s f B P) :
    Checked s (do guard p; f) B P := by
  by_cases hp : p
  · simpa [hp] using h hp
  · constructor
    intro a t he
    simp [hp, Option.failure_eq_none] at he

theorem bitsNat_testBit (N a n : Nat) :
    bitsNat ((List.range n).map fun j => N.testBit (a + j)) = (N >>> a) % 2 ^ n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_eq_decide_div_mod_eq, bitsNat_bit, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases h : i < n <;> simp [h, List.getD_eq_getElem?_getD]

end VerifierCircuit.Proof
