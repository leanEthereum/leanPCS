-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
module

public import Mldsa.Run.Hash.Ball

/-!
# The circuit's hash and challenge sections, as `run` composes them

`Spec.Mldsa.Circuit.Gb.run` runs, after `w`'s section, `c̃ ← shake256 (μ ‖ w1) 512`, `stream ← shake256 c̃ 1088`,
`cCode ← sampleInBall stream`, `cInt ← cInts cCode`, then the rest, which reads `cInt` only (not `c̃`, the stream
or `cCode`); and at its end the message `h40("mldsa87-msg", μ)` and the public wires. Here those two pieces in the
shape of `run`'s binds, for the composition of the whole run:

- **`spec_hash_bind`**: the four steps followed by any continuation `f cInt`: if `f` meets `Q` from every state
  extending the start in which `HashPost` holds of `cInt` and `c̃`'s wires spell `c̃`, so does the whole.
  `HashPost` is what the steps force, in the forms of `Mldsa.Fips.verifyMu_of_circuit`: with
  `c̃ := shake256 (Mu val ++ W val) 64` (`hct` when `W val = w1Encode (w1Of h w)`) and
  `s k := bitOf (shake256 c̃ 136) k` (`hs` by definition), FIPS 204's SampleInBall finishes with `c` (`hc`), `c` in
  `{−1, 0, 1}`, and `cInt[k]` has bounds `[0, q]` and holds `cRep (c k)`, `c k` mod `q` (`cRep_cast`).
- `spec_msgWords` (`Mldsa.Run.Hash.Shake`): the message and the public wires, whose packed words are
  `Spec.wordsOf 5 (h40 "mldsa87-msg" (Mu val))`.

The modules: `Shake` (the three SHAKE256 calls, `Spell`, the public words), `Gadgets` (`gt`, `pack`), `Select`
(`selectBytes`), `Steps` (`oneHot`, `ballSteps`), `Ball` (`sampleInBall`, `cInts`).
-/

open LeanPCS

@[expose] public section

namespace Mldsa.Run

open Spec.Field Spec.Membership Spec.Mldsa.Circuit Mldsa.Link

/-- **What the hash section forces** on `c`'s exponent integers `ci`, `μ`'s wires spelling `Mu val` and `w1`'s `W val`:
under every valuation satisfying `g`, FIPS 204's SampleInBall on the first block of `SHAKE256(c̃)`,
`c̃ = shake256 (Mu val ++ W val) 64`, finishes with `c ∈ {−1, 0, 1}^256`, and `ci[k]` has bounds `[0, q]` and holds
`cRep (c k)`. -/
def HashPost (g : Gb) (Mu W : (Src → K) → Spec.Bytes) (ci : Array ExpInt) : Prop :=
  ci.size = 256 ∧ Forced g fun val => ∃ c : Nat → Int,
    Ball.sampleInBall (fun k => Spec.bitOf (Mldsa.Shake.shake256 (Mldsa.Shake.shake256 (Mu val ++ W val) 64) 136) k) =
      some c ∧
    (∀ k, c k = -1 ∨ c k = 0 ∨ c k = 1) ∧
    ∀ k < 256, (ci.getD k default).lo = 0 ∧ (ci.getD k default).hi = qMod ∧
      (toE val (ci.getD k default)).Holds (cRep (c k))

/-- **The hash and challenge sections, as `run` binds them**: `c̃ = H(μ ‖ w1)`, the stream `H(c̃)`, SampleInBall and
`c`'s exponent integers, then a continuation `f` of the exponent integers. From `μ`'s wires spelling `Mu val` and
`w1`'s spelling `W val`, the whole meets `Q` when `f` meets it from every extension where `HashPost` holds and the
first SHAKE256's output wires (run from `g`) spell `c̃ = H(μ ‖ w1, 64)`. -/
theorem spec_hash_bind {g : Gb} {mu w1 : Array Src} {Mu W : (Src → K) → Spec.Bytes} (hmu : Spell g mu Mu 64)
    (hw : Spell g w1 W 1024) {β : Type} {f : Array ExpInt → GbM β} {Q : β → Gb → Prop}
    (hf : ∀ ci g', Ext g g' → CacheOk g' → HashPost g' Mu W ci →
      Spell g' (grun (Gb.shake256 (mu ++ w1) (8 * ctildeBytes)) g).1
        (fun val => Mldsa.Shake.shake256 (Mu val ++ W val) 64) 64 → GSpecAt (f ci) g' Q) :
    GSpecAt (Gb.shake256 (mu ++ w1) (8 * ctildeBytes) >>= fun ctilde => Gb.shake256 ctilde 1088 >>= fun stream =>
      Gb.sampleInBall stream >>= fun cCode => Gb.cInts cCode >>= f) g Q :=
  (spec_ctilde hmu hw).result.bind fun _ g1 he1 _ ⟨hr, hct⟩ => (spec_stream hct).bind fun _ g2 he2 _ hs =>
    (spec_sampleInBall_fips hs.streamBits).bind fun cCode g3 he3 _ ⟨_, hc⟩ =>
      (spec_cInts cCode g3).bind fun ci g4 he4 hc4 ⟨hcs, hci⟩ =>
        hf ci g4 (he1.trans (he2.trans (he3.trans he4))) hc4 ⟨hcs, fun val hv => by
          obtain ⟨c, hcf, hk⟩ := hc val (hv.of_ext he4)
          have hval := Ball.sampleInBall_values hcf
          exact ⟨c, hcf, hval, fun k hk' => hci val hv k hk' (c k) (hval k) (hk k hk')⟩⟩
          (congrArg Prod.fst hr ▸ hct.of_ext (he2.trans (he3.trans he4)))

end Mldsa.Run

end
