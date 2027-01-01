module

public import LeanPcs.Params.Table
public import LeanPcs.Protocol.Whir.Params.Cert
public import LeanPcs.Verifier
public import LeanVM.Protocol.Whir.Params.Deployed

/-!
# The check of the certificates

leanPCS's opening is a WHIR opening, so a level's code is WHIR's and its certificate is
WHIR's `Cert` (`LeanVM.Protocol.Whir.Params.Cert`). For each valid size `n`, `pcsCertTable`
(written by the Rust parameter search's `write_lean_cert_table`, untrusted) gives one certificate
per level of `ladder n`. Level `i` is analysed at the degree `D_i = 2^(κ_i) − 1`,
`κ_i` the variables left after its folds, on `n_i = 2^(κ_i + ν_i)` points, at the threshold
`A_i = Cert.A`, with the list bound `L_i = Cert.list` and the exception count `exc_i = Cert.exc`:
level `0`'s certificate is `(κ_0, ν_0, 0, 0)`, the unique-decoding regime (`A_0 = udThr`, the list
one, `exc_0 = n_0`), every later level's a Johnson certificate (`A_i = thrHi`, `exc_i = excHi`).
Every entry of the analysis is a count over `|E| = 2^192` and is at most `2^-securityBits`, a ground
message's after its grind. `pcsShapeOK n` checks, in natural numbers:

* each level: its certificate is valid (`Cert.Valid`), the ladder's arithmetic
  (`κ_i + ℓ_i = κ_(i−1)`, the rate, `κ + ν ≤ 64`, at least one fold), the gap `n D < A²`, a fold
  grind of at most `16` bits; the fold of the interleaved code after its grind of `g` bits,
  `2 L + exc ≤ 2^g |E| / 2^160`, with no factor for its lanes; its queries after their grind of
  `q` bits, `((A − 1)/n)^t ≤ 2^q / 2^160`;
* each level before the last, with the next one's list `L'`: the query message with the next
  batching, `((A − 1)/n)^t + (t + 1) L'/|E| ≤ 2^q / 2^160`, and the next level's out-of-domain
  point, `C(L', 2) κ`;
* level `0`: its rate is leanPCS's (`logInvRate`), it folds the `2^6` lanes, and its list is one, so that the
  root binds at most one polynomial and the commitment needs no out-of-domain answer.

`pcsShapeOK_all`: every valid shape passes, by kernel evaluation.
-/

namespace LeanPcs

open Spec.LeanPcs LeanVM.Parameters
open LeanVM.Protocol.Whir.Params (Cert)

@[expose] public section

noncomputable section

/-- The certificates of the levels of `2^n` words. -/
def pcsCertsOf (n : ℕ) : List LeanVM.Protocol.Whir.Params.Cert :=
  (pcsCertTable.getD (n - minVariables) []).map
    fun c ↦ ⟨c.1, c.2.1, c.2.2.1, c.2.2.2⟩

/-- One level's checks against its ladder level, `κprev` the variables before its folds. -/
def levelChecks (κprev : ℕ) (c : LeanVM.Protocol.Whir.Params.Cert) (level : Level) : Bool :=
  decide c.Valid && decide (c.κ + level.whir.fold = κprev) &&
    decide (level.whir.logInvRate = c.R) && decide (c.κ + c.R ≤ 64) &&
    decide (1 ≤ level.whir.fold) && decide (c.n * c.D < c.A * c.A) &&
    decide (level.foldGrindingBits ≤ 16) &&
    decide ((2 * c.list + c.exc) * 2 ^ (securityBits - level.foldGrindingBits) ≤ 2 ^ 192) &&
    decide ((c.A - 1) ^ level.whir.queries * 2 ^ (securityBits - LeanVM.Parameters.Whir.queryGrindingBits) ≤
      c.n ^ level.whir.queries)

/-- The levels' checks, and between consecutive levels the query message with the next batching
and the out-of-domain point. -/
def chainChecks : ℕ → List LeanVM.Protocol.Whir.Params.Cert → List Level → Bool
  | κprev, [c], [level] => levelChecks κprev c level
  | κprev, c :: c' :: rest, level :: level' :: levels =>
    levelChecks κprev c level &&
      decide (((c.A - 1) ^ level.whir.queries * 2 ^ 192 + (level.whir.queries + 1) *
          c'.list * c.n ^ level.whir.queries) * 2 ^ (securityBits - LeanVM.Parameters.Whir.queryGrindingBits) ≤
        c.n ^ level.whir.queries * 2 ^ 192) &&
      decide (c'.list.choose 2 * c.κ * 2 ^ securityBits ≤ 2 ^ 192) &&
      decide (1 ≤ c.κ) && chainChecks c.κ (c' :: rest) (level' :: levels)
  | _, _, _ => false

/-- **The check of a shape.** -/
def pcsShapeOK (n : ℕ) : Bool :=
  match Spec.LeanPcs.ladder n, pcsCertsOf n with
  | some levels, c :: rest =>
    chainChecks n (c :: rest) levels && decide (c.R = logInvRate) &&
      decide (levels.head?.map (·.whir.fold) = some LeanVM.Parameters.Whir.initialFold) &&
      decide (c.list = 1)
  | _, _ => false

theorem pcsShapeOK_range : (List.range' 16 17).all pcsShapeOK = true := by
  decide +kernel

/-- **Every valid shape passes.** -/
theorem pcsShapeOK_all (n : ℕ) (h : Shape.Valid ⟨n⟩) :
    pcsShapeOK n = true := by
  obtain ⟨h1, h2⟩ : 16 ≤ n ∧ n ≤ 32 := h
  exact List.all_eq_true.1 pcsShapeOK_range n (List.mem_range'_1.2 (by omega))

end

end
end LeanPcs
