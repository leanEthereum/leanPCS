-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Main.Ntt
public import Mldsa.Run.Main.KeyCheck

/-!
# `run`'s specification: satisfying valuations spell a signature `verifyMu` accepts

The composition along `Spec.Mldsa.Circuit.Gb.run key`, with `Mldsa.Link`'s combinators: the input sections
(`spec_muBits`, `spec_zInts`, `spec_hWeight`, `spec_wInts`), the hash and challenge sections (`spec_hash_bind`), the
NTT groups and the pointwise check (`spec_nttPointwise_bind`), the message section (`spec_msgWords`). Each step's
result is named (`GSpecAt.result`), so that the wires of `μ` and of the signature are `Gb.sigWires`'.

- `Parts`: the hypotheses of `Mldsa.Fips.verifyMu_of_circuit` (`‖z‖∞ < γ1 − β`, at most `ω` hints, SampleInBall on
  `H(c̃)`'s first block, `w ≡ w'_approx (mod q)`, `c̃ = H(μ ‖ w1Encode(UseHint(h, w)), 64)`), and `Parts.verifyMu`;
- **`spec_run`**: if the final state is `ok`, every valuation satisfying it spells, on the wires of `μ` and of the
  signature (`Gb.sigWires`, `Spec.Mldsa.Circuit.SigWires`), a `64`-byte `μ` and a signature meeting `Parts` for
  `fipsKey key`, and the public wires' packed words are `wordsOf 5 (h40("mldsa87-msg", μ))` (`RunPost`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-! ## The parts of a signature -/

/-- **The parts of a signature `(c̃, z, h)` on `μ`** for FIPS 204's key `key`, as `verifyMu_of_circuit` takes them:
`|z_jn| < γ1 − β`; at most `75` ones in the hint; SampleInBall returns `c` on `H(c̃)`'s first block;
`w ≡ w'_approx (mod q)` row by row; `c̃ = H(μ ‖ w1Encode(UseHint(h, w)), 64)`. -/
structure Parts (key : Spec.Mldsa.Fips204.ExpandedKey) (mu ct : Spec.Bytes) (z : Vector Spec.Mldsa.Fips204.Poly 7)
    (h : Spec.Mldsa.Fips204.Hint) (w : Vector Spec.Mldsa.Fips204.Poly 8) (c : ℕ → ℤ) : Prop where
  /-- `‖z‖∞ < γ1 − β`, coefficient by coefficient. -/
  z_lt : ∀ (j : Fin 7) (n : Fin 256), |z[j][n]| < Mldsa.Bits.gamma1 - Mldsa.Bits.beta
  /-- At most `ω = 75` hints. -/
  weight : (h.toList.flatMap Vector.toList).count true ≤ 75
  /-- SampleInBall on `H(c̃)`'s first block returns `c`. -/
  ball : Mldsa.Ball.sampleInBall (fun k => Spec.bitOf (Mldsa.Shake.shake256 ct 136) k) = some c
  /-- `w ≡ w'_approx (mod q)`. -/
  w_eq : ∀ r : Fin 8, Mldsa.Ntt.toZMod (fun n ↦ w[r][n]) =
    Mldsa.Ntt.wApprox (fun (j : Fin 7) (n : Fin 256) ↦ ((key.aHat[r][j][n] : Int) : ZMod Mldsa.Ntt.q))
      (fun n ↦ ((key.tHat[r][n] : Int) : ZMod Mldsa.Ntt.q)) (fun j : Fin 7 ↦ Mldsa.Ntt.toZMod fun n ↦ z[j][n])
      (Mldsa.Ntt.toZMod fun n ↦ c n)
  /-- `c̃ = H(μ ‖ w1Encode(UseHint(h, w)), 64)`. -/
  ctilde : ct = Mldsa.Shake.shake256 (mu ++ Spec.Mldsa.Fips204.w1Encode (Spec.Mldsa.Fips204.w1Of h w)) 64

/-- **The parts give FIPS 204's acceptance** (`Mldsa.Fips.verifyMu_of_circuit`). -/
theorem Parts.verifyMu {key : Spec.Mldsa.Fips204.ExpandedKey} {mu ct : Spec.Bytes}
    {z : Vector Spec.Mldsa.Fips204.Poly 7} {h : Spec.Mldsa.Fips204.Hint} {w : Vector Spec.Mldsa.Fips204.Poly 8}
    {c : ℕ → ℤ} (hp : Parts key mu ct z h w c) :
    Spec.Mldsa.Fips204.verifyMu key mu { ctilde := ct, z := z, h := h } = true :=
  Mldsa.Fips.verifyMu_of_circuit key mu ct z h w _ c hp.z_lt hp.weight (fun _ _ => rfl) hp.ball hp.w_eq hp.ctilde

/-- **What a valuation satisfying `run`'s final state spells** on the wires `sw` of `μ` and of the signature: a
`64`-byte `μ` and a signature meeting `Parts` for `fipsKey key` (with some `w` and `c`), and the public wires' packed
words `wordsOf 5 (h40("mldsa87-msg", μ))`. -/
def RunPost (key : ExpandedKey) (pub : List (List Src)) (sw : SigWires) (val : Src → K) : Prop :=
  (sw.muBytes val).length = 64 ∧
    (∃ (w : Vector Spec.Mldsa.Fips204.Poly 8) (c : ℕ → ℤ), Parts (fipsKey key) (sw.muBytes val)
      (sw.signature val).ctilde (sw.signature val).z (sw.signature val).h w c) ∧
    ∀ k < publicWords, Mldsa.Wire.packedWord val (pub.getD k []) =
      (Spec.wordsOf 5 (Spec.Frame.h40 Spec.Mldsa.Circuit.msgTag (sw.muBytes val))).getD k 0

/-! ## The composition -/

/-- The coefficients of `m` polynomials, as a function. -/
def coeffs {m : Nat} (v : Vector Spec.Mldsa.Fips204.Poly m) (i : Fin m) (n : Fin 256) : ℤ := v[i][n]

/-- **`spec_nttPointwise`, followed by a continuation**, in the shape of `run`'s binds. -/
theorem spec_nttPointwise_bind {β : Type} (key : ExpandedKey) (hkey : ∀ i < kRows, ∀ s < nCoeffs, key.t i s ≤ qMod)
    (zInt : Array (Array ExpInt)) (cInt : Array ExpInt) (wInt : Array (Array ExpInt)) (g : Gb)
    (hz : Shape2 zInt 7) (hc : cInt.size = 256) (hw : Shape2 wInt 8)
    (hzb : g.ok = true → Forced g fun _ => Bounds2 zInt 7 Mldsa.Ntt.zIn)
    (hcb : g.ok = true → Forced g fun _ => Bounds1 cInt Mldsa.Ntt.cIn)
    (hwb : g.ok = true → Forced g fun _ => Bounds2 wInt 8 Mldsa.Ntt.wIn) {k : GbM β} {Q : β → Gb → Prop}
    (hk : ∀ g', Ext g g' → CacheOk g' → (g'.ok = true → Forced g' (WApproxOk key zInt cInt wInt)) →
      GSpecAt k g' Q) :
    GSpecAt (do
      let zHat ← zInt.mapM Gb.ntt
      let cHat ← Gb.ntt cInt
      let wHat ← wInt.mapM Gb.ntt
      Gb.pointwise key zHat cHat wHat
      k) g Q := by
  have h := (spec_nttPointwise key hkey zInt cInt wInt g hz hc hw hzb hcb hwb).bind fun _ g' he hc' hp =>
    hk g' he hc' hp
  simpa only [nttPointwise, bind_assoc] using h

/-- **`run`'s specification**: for a key with `t̂ ≤ q`, if the final state is `ok` then every valuation satisfying it
spells, on the wires of `μ` and of the signature, a `64`-byte `μ` and a signature's parts (`RunPost`). -/
theorem spec_run (key : ExpandedKey) (hkey : ∀ i < kRows, ∀ s < nCoeffs, key.t i s ≤ qMod) (g : Gb) :
    GSpecAt (Gb.run key) g fun pub g' => g'.ok = true → Forced g' (RunPost key pub (grun Gb.sigWires g).1) := by
  unfold Gb.run
  refine (spec_muBits g).result.bind fun mu g1 _ _ ⟨hr1, _, _, hmm⟩ => ?_
  refine (spec_zInts g1).result.bind fun zInt g2 he2 _ ⟨hr2, hzs, hzr, hzf⟩ => ?_
  refine (spec_hWeight g2).result.bind fun hBits g3 he3 _ ⟨hr3, _, _, hhb, hhf⟩ => ?_
  refine (spec_wInts hBits g3 hhb).result.bind fun ⟨wInt, w1⟩ g4 he4 _ ⟨hr4, hws, hwr, hw1s, hw1b, hwf⟩ => ?_
  have hsw : (grun Gb.sigWires g).1 =
      ⟨mu, zInt, hBits, (grun (Gb.shake256 (mu ++ w1) (8 * ctildeBytes)) g4).1⟩ := by
    simp only [Gb.sigWires, grun_bind, grun_pure, ← hr1, ← hr2, ← hr3, ← hr4]
  rw [hsw]
  have hmu := hmm.of_ext (he2.trans (he3.trans he4))
  refine spec_hash_bind (Spell.of_msgForcedR hmu)
    (Spell.of_msgForcedR (msgForcedR_wireBytes (L := 1024) hw1s hw1b)) fun cInt g5 he5 _ hpost hct => ?_
  generalize (grun (Gb.shake256 (mu ++ w1) (8 * ctildeBytes)) g4).1 = ct at hct ⊢
  refine spec_nttPointwise_bind key hkey zInt cInt wInt g5 ⟨hzs, hzr⟩ hpost.1 ⟨hws, hwr⟩
    (fun _ => (hzf.of_ext (he3.trans (he4.trans he5))).mono fun _ _ h => h.1)
    (fun _ => hpost.2.mono fun _ _ ⟨_, _, _, h⟩ n hn => ⟨(h n hn).1, (h n hn).2.1⟩)
    (fun _ => (hwf.of_ext he5).mono fun _ _ h => h.1) fun g6 he6 _ hnp => ?_
  refine (spec_msgWords ((Spell.of_msgForcedR hmu).of_ext (he5.trans he6))).mono
    fun pub g7 he7 _ hmp hok val hv => ?_
  have hv6 := hv.of_ext he7
  have hv5 := hv6.of_ext he6
  have hv4 := hv5.of_ext he5
  obtain ⟨-, z, hzlt, hzH⟩ := hzf val ((hv4.of_ext he4).of_ext he3)
  obtain ⟨-, w, hwH, -, hw1⟩ := hwf val hv4
  obtain ⟨c, hball, hval, hci⟩ := hpost.2 val hv5
  have hct' := (hct.of_ext (he6.trans he7)).wireBytes_eq hv
  have hwa := hnp (he7.ok hok) val hv6 (coeffs z) (fun n : Fin 256 => c n) (coeffs w)
    (fun j n => holdsRep_add_q (hzH j n)) (fun n => holdsRep_cRep (hval n) (hci n n.isLt).2.2)
    (fun i n => holdsRep_add_q (hwH i n))
  have hp : Parts (fipsKey key) (wireBytes val mu) (wireBytes val ct) z (hintOf val hBits) w c :=
    ⟨hzlt, hhf val (hv4.of_ext he4), by rw [hct']; exact hball,
      fun r => (by simp only [fipsKey_aHat, fipsKey_tHat]; exact hwa r), by rw [hct', hw1]⟩
  have hz : (Vector.ofFn fun j : Fin 7 => Vector.ofFn fun n : Fin 256 =>
      zCoeffOf val ((zInt.getD j #[]).getD n default)) = z :=
    Vector.ext fun j hj => Vector.ext fun n hn => by
      rw [Vector.getElem_ofFn, Vector.getElem_ofFn]
      exact zCoeffOf_eq (hzlt ⟨j, hj⟩ ⟨n, hn⟩) (hzH ⟨j, hj⟩ ⟨n, hn⟩).1
  subst hz
  exact ⟨hmu.2.1 val, ⟨w, c, hp⟩, hmp val hv⟩

end Mldsa.Run

end
