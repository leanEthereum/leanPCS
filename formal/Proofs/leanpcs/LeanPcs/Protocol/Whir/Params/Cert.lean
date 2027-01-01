/-
  LeanPcs.Protocol.Whir.Params.Cert

  The level that a certificate names: in the unique-decoding regime its shape alone, at the
  Johnson bound the certificate of `LeanVM.Protocol.Whir.Params.Cert`.
-/

module

public import LeanPcs.Protocol.ToArkLib.Whir.JohnsonCount
public import LeanVM.Protocol.Whir.Params.Cert

/-!
# The level a certificate names

A certificate `(κ, R, 0, 0)`, a zero slack, names a level analysed in the unique-decoding regime
(leanPCS's level `0`): its threshold is `udThr κ R = n − ⌊(n − 2^κ)/2⌋`, the agreement of a word
within the unique-decoding radius `⌊(d − 1)/2⌋/n` of the code of distance `d = n − 2^κ + 1`, and its
exception count is `n` (`LeanPcs.Protocol.Whir.Params.Unique`). The level analysed at a certificate
reads `Cert.A` (its threshold), `Cert.exc` (its exception count), `Cert.list` (its list bound,
`listBound`: one in the unique-decoding regime) and `Cert.Valid` (its checks: `OK` at the Johnson
bound).
-/

namespace LeanVM.Protocol.Whir.Params.Cert

@[expose] public section

variable (c : Cert)

/-- **The unique-decoding threshold** of the code of `2^κ` coefficients on `n = 2^(κ+R)` points:
`n − ⌊(n − 2^κ)/2⌋`, the agreement of a word within the unique-decoding radius. -/
def udThr (κ R : ℕ) : ℕ := 2 ^ (κ + R) - (2 ^ (κ + R) - 2 ^ κ) / 2

/-- **The threshold of the level a certificate names**: `udThr` in the unique-decoding regime (a
zero slack), `thrHi` at the Johnson bound. -/
def A : ℕ := if c.e = 0 then udThr c.κ c.R else c.thrHi

/-- **The exception count of the level a certificate names**: `n` in the unique-decoding regime,
`excHi` at the Johnson bound. -/
def exc : ℕ := if c.e = 0 then c.n else c.excHi

/-- **The list bound of the level a certificate names**, `listBound n A D`: one in the
unique-decoding regime. -/
def list : ℕ := LeanPcs.Protocol.Whir.listBound c.n c.A c.D

/-- **A valid certificate**: `(κ, R, 0, 0)` with `1 ≤ κ` and `1 ≤ R` in the unique-decoding
regime, `OK` at the Johnson bound. -/
def Valid : Prop := if c.e = 0 then c.s = 0 ∧ 1 ≤ c.κ ∧ 1 ≤ c.R else c.OK

instance : Decidable c.Valid :=
  inferInstanceAs (Decidable (if c.e = 0 then c.s = 0 ∧ 1 ≤ c.κ ∧ 1 ≤ c.R else c.OK))

variable {c}

/-- A valid certificate has a rate at most `1/2`. -/
theorem Valid.hR (h : c.Valid) : 1 ≤ c.R := by
  unfold Valid at h
  split_ifs at h
  · exact h.2.2
  · exact h.hR

/-- **The unique-decoding threshold exceeds the degree**, and twice it is at least `n + 2^κ`. -/
theorem udThr_facts {κ R : ℕ} :
    2 ^ (κ + R) + 2 ^ κ ≤ 2 * udThr κ R ∧ udThr κ R ≤ 2 ^ (κ + R) := by
  have hk : 2 ^ κ ≤ 2 ^ (κ + R) := Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold udThr
  generalize 2 ^ (κ + R) = N at hk ⊢
  generalize 2 ^ κ = k at hk ⊢
  omega

/-- **The threshold of a valid certificate exceeds the degree.** -/
theorem D_lt_A (h : c.Valid) : c.D < c.A := by
  unfold A
  unfold Valid at h
  split_ifs at h ⊢ with he
  · have := udThr_facts (κ := c.κ) (R := c.R)
    have : 1 ≤ 2 ^ c.κ := Nat.one_le_two_pow
    simp only [D]
    omega
  · exact D_lt_thrHi h

end

end LeanVM.Protocol.Whir.Params.Cert
