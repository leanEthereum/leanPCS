module

public import LeanPCS.Spec.Mldsa.Fips204.Ntt

/-!
# ML-DSA-87: rounding, hints and the norm

FIPS 204 §2.3 (`mod±`, `‖·‖∞`) and §7.4: Decompose (Algorithm 36) and UseHint (40), what verification reads, at
`γ2 = (q − 1)/32`. `crates/mldsa/circuit/src/mldsa.rs`: `mod_pm`, `decompose`, `use_hint`, `infinity_norm`.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- `m mod± α` (§2.3): the representative of `m` modulo `α` in `(−⌈α/2⌉, ⌊α/2⌋]`. -/
def modPm (m : Int) (α : Nat) : Int :=
  let r := m % (α : Int)
  if r > (α / 2 : Nat) then r - α else r

/-- **Decompose** (Algorithm 36): `(r1, r0)` with `r ≡ r1 · 2γ2 + r0 (mod q)`; `r0 = r⁺ mod± 2γ2`, except at
`r⁺ − r0 = q − 1`, where `(0, r0 − 1)`. -/
def decompose (r : Int) : Int × Int :=
  let rPlus := modQ r
  let r0 := modPm rPlus (2 * gamma2)
  if rPlus - r0 = (q : Int) - 1 then (0, r0 - 1) else ((rPlus - r0) / (2 * gamma2 : Nat), r0)

/-- **UseHint** (Algorithm 40): the high bits of `r`, moved by one (mod `m = (q − 1)/(2γ2) = 16`) toward the side of
`r0` when the hint is set. -/
def useHint (h : Bool) (r : Int) : Int :=
  let m : Int := ((q - 1) / (2 * gamma2) : Nat)
  let (r1, r0) := decompose r
  if h && r0 > 0 then (r1 + 1) % m
  else if h && r0 ≤ 0 then (r1 - 1) % m
  else r1

/-- `‖w‖∞` of an element of `ℤ_q` (§2.3): `|w mod± q|`. -/
def normInf (w : Int) : Nat := (modPm w q).natAbs

/-- `‖w‖∞` of a polynomial (§2.3): the largest of its coefficients'. -/
def polyNormInf (w : Poly) : Nat := w.toList.foldl (fun acc x ↦ max acc (normInf x)) 0

end LeanPCS.Spec.Mldsa.Fips204

end
