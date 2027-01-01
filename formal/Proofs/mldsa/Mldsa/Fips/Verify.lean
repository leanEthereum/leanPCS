-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Fips.Encode
public import Mldsa.Fips.Ntt
public import Mldsa.Fips.Sample

/-!
# The circuit's meaning: FIPS 204's `verifyMu`

`Spec.Mldsa.Fips204.verifyMu key μ (c̃, z, h)` (Verify_internal on `μ`, Algorithm 8) accepts iff `‖z‖∞ < γ1 − β`,
the hint has at most `ω` ones, and `c̃ = H(μ ‖ w1Encode(UseHint(h, w'_approx)), 64)` with `c = SampleInBall(c̃)`,
`w'_approx = NTT⁻¹(Â ∘ NTT(z) − NTT(c) ∘ t̂)`.

- `verifyMu_of_parts`: those parts, FIPS's own (`w` any integer vector equal to `w'_approx` mod `q`: UseHint reads
  `w mod q` only, `w1Of_congr`), give `verifyMu = true`;
- **`verifyMu_of_circuit`**: the same from the forms the pieces deliver: `|z_jn| < γ1 − β` (`Mldsa.Bits.z_sound`), the
  hint bits' count at most `75` (`Mldsa.Bits.h_section`), `Mldsa.Ball`'s SampleInBall finishing on the bits of `H(c̃)`'s
  first block (`Mldsa.Ball.ballC_sound`, `Mldsa.Run.spec_stream`), `w ≡ Mldsa.Ntt.wApprox(Â, z, c, t̂) (mod q)`
  (`Mldsa.Ntt.w_eq_wApprox`), and `c̃` the circuit's SHAKE256 of `μ ‖ w1Encode(w1Of h w)` (`Mldsa.Run.spec_ctilde`; its
  bits are the circuit's UseHint outputs, `Mldsa.Fips.bitOf_w1Encode_w1Of`, `Mldsa.Bits.circuit_useHint`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Fips

open Spec.Mldsa.Fips204

/-- Decompose reads `r mod q` only. -/
theorem decompose_modQ (r : Int) : decompose (modQ r) = decompose r := by
  unfold decompose modQ
  rw [Int.emod_emod]

/-- UseHint reads `r mod q` only. -/
theorem useHint_modQ (h : Bool) (r : Int) : useHint h (modQ r) = useHint h r := by
  unfold useHint
  rw [decompose_modQ]

/-- `w'1 = UseHint(h, w)` reads `w mod q` only. -/
theorem w1Of_congr (h : Hint) {w w' : Vector Poly 8} (hw : ∀ r : Fin 8, w[r].map modQ = w'[r].map modQ) :
    w1Of h w = w1Of h w' := by
  unfold w1Of
  refine congrArg Vector.ofFn (funext fun r ↦ congrArg Vector.ofFn (funext fun j ↦ ?_))
  have e := congrArg (fun v : Poly ↦ v[j]) (hw r)
  simp only [Fin.getElem_fin, Vector.getElem_map] at e
  simp only [Fin.getElem_fin]
  rw [← useHint_modQ, e, useHint_modQ]

/-- A polynomial with coefficients in `[0, q)` is its own `mod q`. -/
theorem map_modQ_of_canon {v : Poly} (hv : Canon v) : v.map modQ = v := by
  refine Vector.ext fun i hi ↦ ?_
  rw [Vector.getElem_map]
  exact Int.emod_eq_of_lt (hv i hi).1 (hv i hi).2

/-- A running maximum below `B` stays below `B`. -/
theorem foldl_max_lt {f : Int → Nat} {B : Nat} : ∀ (l : List Int) (acc : Nat), acc < B → (∀ x ∈ l, f x < B) →
    l.foldl (fun a x ↦ max a (f x)) acc < B
  | [], _, h, _ => h
  | x :: l, _, h, hl =>
    foldl_max_lt l _ (max_lt h (hl x List.mem_cons_self)) fun y hy ↦ hl y (List.mem_cons_of_mem _ hy)

/-- **`‖z‖∞ < γ1 − β`** from the circuit's coefficient bounds `|z_jn| < γ1 − β` (`Mldsa.Bits.z_sound`). -/
theorem zNormOk_of_abs_lt (z : Vector Poly 7)
    (hz : ∀ (j : Fin 7) (n : Fin 256), |z[j][n]| < Mldsa.Bits.gamma1 - Mldsa.Bits.beta) : zNormOk z = true := by
  unfold zNormOk
  rw [List.all_eq_true]
  intro p hp
  rw [Vector.mem_toList_iff, Vector.mem_iff_getElem] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [decide_eq_true_eq]
  unfold polyNormInf
  refine foldl_max_lt _ 0 (by decide) fun x hx ↦ ?_
  rw [Vector.mem_toList_iff, Vector.mem_iff_getElem] at hx
  obtain ⟨n, hn, rfl⟩ := hx
  exact normInf_lt_of_abs_lt (hz ⟨j, hj⟩ ⟨n, hn⟩)

/-- `(l.filter id).length` counts the `true`s. -/
theorem length_filter_id (l : List Bool) : (l.filter id).length = l.count true := by
  rw [List.count_eq_length_filter]
  congr 1

/-- **The hint's weight** is the count of ones among its `8 · 256` bits, row by row (the circuit's `h` bits). -/
theorem hintWeight_eq (h : Hint) : hintWeight h = (h.toList.flatMap Vector.toList).count true := by
  unfold hintWeight
  suffices e : ∀ (l : List (Vector Bool 256)) (acc : Nat),
      l.foldl (fun acc hi ↦ acc + (hi.toList.filter id).length) acc = acc + (l.flatMap Vector.toList).count true by
    rw [e, Nat.zero_add]
  intro l
  induction l with
  | nil => intro acc; rfl
  | cons hi l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.flatMap_cons, List.count_append, length_filter_id, Nat.add_assoc]

/-- **Verify_internal on `μ` accepts from its parts** (FIPS 204, Algorithm 8): `‖z‖∞ < γ1 − β`, at most `ω` ones in
the hint, `c = SampleInBall(c̃)`, `w ≡ w'_approx (mod q)` (any integers) and `c̃ = H(μ ‖ w1Encode(UseHint(h, w)), 64)`
give `verifyMu key μ (c̃, z, h) = true`. -/
theorem verifyMu_of_parts (key : ExpandedKey) (mu : Spec.Bytes) (sig : Signature) (c : Poly) (w : Vector Poly 8)
    (hz : zNormOk sig.z = true) (hh : hintWeight sig.h ≤ omega) (hc : sampleInBall sig.ctilde = some c)
    (hw : ∀ r : Fin 8, w[r].map modQ = (wApprox key c sig.z)[r])
    (hct : sig.ctilde = shake256 (mu ++ w1Encode (w1Of sig.h w)) ctildeBytes) :
    verifyMu key mu sig = true := by
  have hw1 : w1Of sig.h (wApprox key c sig.z) = w1Of sig.h w :=
    w1Of_congr sig.h fun r ↦ by rw [hw r, map_modQ_of_canon (wApprox_canon key c sig.z r)]
  simp only [verifyMu, trace, hz, hc, Option.map_some, Bool.true_and, decide_eq_true hh, hw1, ← hct,
    beq_self_eq_true]

/-- **The circuit's meaning, in FIPS 204 terms**: a key, `μ`, `c̃`, a signature's `z` and `h`, an integer vector `w`
and the circuit's SampleInBall output `c`, with

- `hz`: `|z_jn| < γ1 − β` (`Mldsa.Bits.z_sound`, `z_jn = val v − (γ1 − β − 1)`);
- `hh`: at most `ω = 75` ones among the hint's bits, row by row (`Mldsa.Bits.h_section`);
- `hs`, `hc`: `Mldsa.Ball`'s SampleInBall finishes with `c` on a stream whose first `1088` bits are `H(c̃)`'s
  (`Mldsa.Run.spec_stream`, `Mldsa.Ball.ballC_sound`);
- `hw`: `w ≡ Mldsa.Ntt.wApprox(Â, z, c, t̂) (mod q)`, row by row, in the form of `Mldsa.Ntt.w_eq_wApprox`;
- `hct`: `c̃` the circuit's SHAKE256 of `μ ‖ w1Encode(UseHint(h, w))` read to 64 bytes (`Mldsa.Run.spec_ctilde`,
  `bitOf_w1Encode_w1Of`),

make FIPS 204's Verify_internal on `μ` accept `(c̃, z, h)`. -/
theorem verifyMu_of_circuit (key : ExpandedKey) (mu ct : Spec.Bytes) (z : Vector Poly 7) (h : Hint)
    (w : Vector Poly 8) (s : Nat → Bool) (c : Nat → Int)
    (hz : ∀ (j : Fin 7) (n : Fin 256), |z[j][n]| < Mldsa.Bits.gamma1 - Mldsa.Bits.beta)
    (hh : (h.toList.flatMap Vector.toList).count true ≤ 75)
    (hs : ∀ k < 1088, s k = Spec.bitOf (Mldsa.Shake.shake256 ct 136) k)
    (hc : Mldsa.Ball.sampleInBall s = some c)
    (hw : ∀ r : Fin 8, Mldsa.Ntt.toZMod (fun n ↦ w[r][n]) =
      Mldsa.Ntt.wApprox (fun (j : Fin 7) (n : Fin 256) ↦ ((key.aHat[r][j][n] : Int) : ZMod Mldsa.Ntt.q))
        (fun n ↦ ((key.tHat[r][n] : Int) : ZMod Mldsa.Ntt.q)) (fun j : Fin 7 ↦ Mldsa.Ntt.toZMod fun n ↦ z[j][n])
        (Mldsa.Ntt.toZMod fun n ↦ c n))
    (hct : ct = Mldsa.Shake.shake256 (mu ++ w1Encode (w1Of h w)) 64) :
    verifyMu key mu { ctilde := ct, z := z, h := h } = true := by
  have hcP := sampleInBall_of_ball hs hc
  have hcast : castP (Vector.ofFn fun k : Fin 256 ↦ c k) = Mldsa.Ntt.toZMod fun n ↦ c n := by
    funext n
    simp only [castP, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  refine verifyMu_of_parts key mu _ _ w (zNormOk_of_abs_lt z hz) (by rw [hintWeight_eq]; exact hh) hcP
    (wApprox_eq_of_castP key _ z w fun r ↦ ?_) ?_
  · rw [hcast]
    exact hw r
  · rw [hct, shake256_eq_fips _ (by decide)]
    rfl

end Mldsa.Fips

end
