-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Hash.Steps
public import Mldsa.Ntt.Lazy

/-!
# SampleInBall and `c`'s exponent integers on the builder

- **`spec_sampleInBall`**: `Gb.sampleInBall` (`selectBytes`, then `ballSteps`) on stream wires reading `S val`: under
  every valuation satisfying the final state there are step bits `jb` with `Mldsa.Ball`'s constraints
  `Ball.Sat (S val) jb`, and the `256` wires of `c` read `Mldsa.Ball`'s `ballC (S val) jb`. With `Mldsa.Ball`'s
  `ballC_sound`, **`spec_sampleInBall_fips`**: FIPS 204's SampleInBall on the stream's first block finishes,
  `Ball.sampleInBall (S val) = some c`, and the wires read `Ball.enc (c k)` (`0 ↦ 0`, `1 ↦ x`, `−1 ↦ 1`).
- **`spec_cInts`**: `Gb.cInts` re-encodes each `c` wire by two free bits (`−1`, `+1`) packed equal to it and their
  exponent integer (`+1` weight `1`, `−1` weight `q − 1`): its bounds are `[0, q]` and it holds `cRep v`, the
  representative `0`, `1` or `q − 1` of the coefficient `v` that the wire encodes (`cInt_value`; `(1, 1)` packs to `3`,
  no coefficient's code).
- `cRep (c k)` read in `ZMod q` is `c k` (`cRep_cast`).
-/

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## SampleInBall -/

/-- **SampleInBall** (`sampleInBall`): from stream wires reading `S val`, under every valuation satisfying the final
state, step bits `jb` satisfying `Mldsa.Ball`'s constraints and the `c` wires reading `Mldsa.Ball`'s `ballC (S val) jb`.
-/
theorem spec_sampleInBall {g : Gb} {stream : Array Src} {S : (Src → K) → Nat → Bool} (hs : StreamBits g stream S) :
    GSpecAt (Gb.sampleInBall stream) g fun c g' => c.size = 256 ∧ Forced g' fun val =>
      ∃ jb, Ball.Sat (S val) jb ∧ ∀ k < 256, val (c.getD k .zero) = Ball.ballC (S val) jb k := by
  unfold Gb.sampleInBall
  refine (spec_selectBytes hs).bind fun sel g1 he1 _ ⟨hsz, hsel⟩ =>
    (spec_ballSteps (hs.of_ext he1) hsz).mono fun c g2 he2 _ ⟨hcs, hc⟩ => ⟨hcs, fun val hv => ?_⟩
  obtain ⟨jb, hjb, hck⟩ := hc val hv
  have h1 := hsel val (hv.of_ext he2)
  exact ⟨jb, ⟨h1.1, fun t ht => (hjb t ht).trans (h1.2 t ht)⟩, hck⟩

/-- **SampleInBall computes FIPS 204's** (with `Mldsa.Ball`'s `ballC_sound`): FIPS's SampleInBall on the stream's first
block finishes with `c`, and the `c` wires read `Ball.enc (c k)`, its coefficients in `{−1, 0, 1}`. -/
theorem spec_sampleInBall_fips {g : Gb} {stream : Array Src} {S : (Src → K) → Nat → Bool}
    (hs : StreamBits g stream S) :
    GSpecAt (Gb.sampleInBall stream) g fun c g' => c.size = 256 ∧ Forced g' fun val =>
      ∃ cf : Nat → Int, Ball.sampleInBall (S val) = some cf ∧ ∀ k < 256, val (c.getD k .zero) = Ball.enc (cf k) :=
  (spec_sampleInBall hs).mono fun _ _ _ _ ⟨hcs, hc⟩ => ⟨hcs, fun val hv => by
    obtain ⟨jb, hsat, hck⟩ := hc val hv
    obtain ⟨cf, hcf, hk⟩ := Ball.ballC_sound (S val) jb hsat
    exact ⟨cf, hcf, fun k hk' => (hck k hk').trans (hk k)⟩⟩

/-! ## `c`'s exponent integers -/

/-- The representative in `[0, q)` of a coefficient in `{−1, 0, 1}`: `q − 1` for `−1`. -/
def cRep (v : Int) : Int := if v = -1 then (qMod : Int) - 1 else v

/-- `cRep v` is `v` mod `q`. -/
theorem cRep_cast {v : Int} (hv : v = -1 ∨ v = 0 ∨ v = 1) :
    ((cRep v : Int) : ZMod Mldsa.Ntt.q) = (v : ZMod Mldsa.Ntt.q) := by
  rcases hv with rfl | rfl | rfl <;> decide

/-- `int_from_bits([+1, −1], [1, q − 1], 0)`'s bounds: `[0, q]`. -/
theorem fromBits_c_bounds (a b : K) :
    (Mldsa.Exp.ExpInt.fromBits 0 [(b, 1), (a, (qMod : Int) - 1)]).lo = 0 ∧
      (Mldsa.Exp.ExpInt.fromBits 0 [(b, 1), (a, (qMod : Int) - 1)]).hi = qMod := by
  simp [Mldsa.Exp.ExpInt.fromBits, Mldsa.Exp.ExpInt.step, Mldsa.Exp.ExpInt.const, qMod, Spec.Mldsa.Fips204.q]

/-- **The re-encoding's value**: bits `a` (`−1`) and `b` (`+1`) packing (`a + b·x`, the row `(3, a, b)`) to the code
`enc v` of a coefficient `v ∈ {−1, 0, 1}` spell `cRep v` with the weights `1`, `q − 1`. -/
theorem cInt_value {a b : K} (ha : a * a = a) (hb : b * b = b) {v : Int} (hv : v = -1 ∨ v = 0 ∨ v = 1)
    (h : a + b + Spec.Membership.three * b = Ball.enc v) :
    Mldsa.Exp.ExpInt.bitsValue [(b, 1), (a, (qMod : Int) - 1)] = cRep v := by
  obtain ⟨α, rfl⟩ := (Bits.isBit_of_mul_self ha).exists_bool
  obtain ⟨β, rfl⟩ := (Bits.isBit_of_mul_self hb).exists_bool
  revert h
  rcases hv with rfl | rfl | rfl <;> cases α <;> cases β <;> decide

/-- Entry `j` of `push`. -/
theorem getD_push' {α : Type} (a : Array α) (x d : α) (j : Nat) :
    (a.push x).getD j d = if j = a.size then x else a.getD j d := by
  simp only [Array.getD_eq_getD_getElem?, Array.getElem?_push]
  split <;> rfl

/-- **An exponent integer of a `c` wire**: for every coefficient `v ∈ {−1, 0, 1}` whose code the wire reads, the
integer's bounds are `[0, q]` and it holds `cRep v`. -/
def CIntOk (val : Src → K) (code : Src) (x : ExpInt) : Prop :=
  ∀ v : Int, (v = -1 ∨ v = 0 ∨ v = 1) → val code = Ball.enc v →
    x.lo = 0 ∧ x.hi = qMod ∧ (toE val x).Holds (cRep v)

/-- **`c`'s exponent integers** (`cInts`): `256` of them, each `CIntOk` of its wire, under every satisfying
valuation. -/
theorem spec_cInts (cCode : Array Src) (g : Gb) :
    GSpecAt (Gb.cInts cCode) g fun ci g' => ci.size = 256 ∧ Forced g' fun val =>
      ∀ k < 256, CIntOk val (cCode.getD k .zero) (ci.getD k default) := by
  unfold Gb.cInts
  simp only [show nCoeffs = 256 from rfl]
  refine (GSpecAt.forIn_range 0 256 #[] _
    (fun k (out : Array ExpInt) g' => out.size = k ∧ Forced g' fun val =>
      ∀ j < k, CIntOk val (cCode.getD j .zero) (out.getD j default)) g
    ⟨rfl, fun _ _ j hj => absurd hj (Nat.not_lt_zero _)⟩ ?_).bind
    fun ci g1 _ _ ⟨hcs, hcF⟩ => GSpecAt.pure ⟨hcs, fun val hv k hk => hcF val hv k (by omega)⟩
  intro k _ _ out g' _ ⟨hos, hoF⟩
  refine (spec_bit g').bind fun mb g1 he1 _ ⟨_, _, hmb⟩ => ?_
  refine (spec_bit g1).bind fun pb g2 he2 _ ⟨_, _, hpb⟩ => ?_
  refine (spec_row _ _ _ g2).bind fun pk g3 he3 _ ⟨_, hpk⟩ => ?_
  refine (spec_assertEq _ _ g3).bind fun _ g4 he4 _ heq => ?_
  refine (spec_intFromBits _ _ 0 g4).bind fun x g5 he5 _ ⟨hx, _⟩ =>
    GSpecAt.pure ⟨_, rfl, by simp [hos], fun val hv j hj => ?_⟩
  have hv4 := hv.of_ext he5
  have hv3 := hv4.of_ext he4
  have hv2 := hv3.of_ext he3
  have hv1 := hv2.of_ext he2
  rw [getD_push']
  by_cases hjk : j = out.size
  · rw [ite_eq_left hjk]
    intro v hv3' hcode
    have h3 : val .three = Spec.Membership.three := hv2.three
    have hcell : val mb + val pb + Spec.Membership.three * val pb = Ball.enc v := by
      rw [← hcode, hjk, hos, ← heq val hv4, hpk val hv3.toRSat, h3]
    have hxv : toE val x = Mldsa.Exp.ExpInt.fromBits 0 (bitPairs val #[pb, mb] #[1, (qMod : Int) - 1]) := hx val hv
    have hbp : bitPairs val #[pb, mb] #[1, (qMod : Int) - 1] = [(val pb, 1), (val mb, (qMod : Int) - 1)] := rfl
    rw [hbp] at hxv
    have hma := hmb val hv1.toRSat
    have hpa := hpb val hv2.toRSat
    refine ⟨(congrArg Mldsa.Exp.ExpInt.lo hxv).trans (fromBits_c_bounds _ _).1,
      (congrArg Mldsa.Exp.ExpInt.hi hxv).trans (fromBits_c_bounds _ _).2, ?_⟩
    rw [hxv]
    have h := Mldsa.Exp.ExpInt.holds_fromBits 0 (bs := [(val pb, 1), (val mb, (qMod : Int) - 1)]) fun p hp => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · exact hpa
      · exact hma
    rwa [cInt_value hma hpa hv3' hcell, zero_add] at h
  · rw [ite_eq_right hjk]
    exact hoF val (hv1.of_ext he1) j (by omega)

end Mldsa.Run

end
