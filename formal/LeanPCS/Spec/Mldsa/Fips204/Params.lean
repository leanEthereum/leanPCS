module

/-!
# ML-DSA-87 (FIPS 204): the parameters

FIPS 204, §4 (Table 1) and §2.5, at ML-DSA-87 (category 5), as `crates/mldsa/circuit/src/mldsa.rs` names them: the
modulus `q`, the degree `n`, the dropped bits `d`, the challenge's weight `τ`, the commitment hash's bytes `λ/4`,
`γ1`, `γ2`, the matrix's `k × ℓ`, `η`, `β = τ · η`, the hint's weight `ω`, and `ζ`, the NTT's 512-th root of unity.
-/

@[expose] public section

namespace LeanPCS.Spec.Mldsa.Fips204

/-- The modulus `q = 2^23 − 2^13 + 1` (`Q`). -/
def q : Nat := 8380417

/-- The degree of the ring `R_q = ℤ_q[X]/(X^256 + 1)` (`N`). -/
def n : Nat := 256

/-- The bits dropped from `t` (`D`). -/
def d : Nat := 13

/-- The challenge's number of nonzero coefficients (`TAU`). -/
def tau : Nat := 60

/-- `λ/4`, the bytes of the commitment hash `c̃` (`CTILDE_BYTES`), at `λ = 256`. -/
def ctildeBytes : Nat := 64

/-- The coefficient range of `y` and `z`, `γ1 = 2^19` (`GAMMA1`). -/
def gamma1 : Nat := 2 ^ 19

/-- The low-order rounding range, `γ2 = (q − 1)/32` (`GAMMA2`). -/
def gamma2 : Nat := (q - 1) / 32

/-- The rows of `A` (`K`). -/
def k : Nat := 8

/-- The columns of `A` (`L`). -/
def l : Nat := 7

/-- The secret's coefficient bound (`ETA`). -/
def eta : Nat := 2

/-- `β = τ · η` (`BETA`). -/
def beta : Nat := tau * eta

/-- The hint's maximal number of ones (`OMEGA`). -/
def omega : Nat := 75

/-- `ζ = 1753`, a primitive 512-th root of unity modulo `q` (`ZETA`). -/
def zeta : Nat := 1753

/-- The bits of `x`'s binary expansion, halving at most `fuel` times. -/
def bitlenAux : (fuel : Nat) → Nat → Nat
  | 0, _ => 0
  | fuel + 1, x => if x = 0 then 0 else bitlenAux fuel (x / 2) + 1

/-- `bitlen x`: the bits of a positive integer's binary expansion (FIPS 204, §2.3), `0` at `0` (structural, so that
the kernel evaluates it). -/
def bitlen (x : Nat) : Nat := bitlenAux x x

/-- The bytes of a public key, `32 + 32k(bitlen(q − 1) − d)` (`PK_BYTES`, 2592). -/
def pkBytes : Nat := 32 + 32 * k * (bitlen (q - 1) - d)

/-- The bytes of a signature, `λ/4 + ℓ · 32 · (1 + bitlen(γ1 − 1)) + ω + k` (`SIG_BYTES`, 4627). -/
def sigBytes : Nat := ctildeBytes + l * 32 * (1 + bitlen (gamma1 - 1)) + omega + k

end LeanPCS.Spec.Mldsa.Fips204

end
