-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/prover.rs` (`prove_with_randomness`) and
-- `crates/membership/quotient/src/v5z/verifier.rs` (`open`). The PCS operations, `mul_x`, `div_x` and the WHIR
-- opening's prover are `formal/Statement`'s (`PcsQuotient.PcsOps`, `realPcs`, `mulX`, `divX`, `proveClaimWith`, on
-- leanerVM's prover, branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Verifier
import PcsQuotient5.Index
import PcsQuotient.Prover

/-!
# v5c's honest prover

`proveWithPcs5 F pcs fuel circuit stmt cells coins`, the Rust's `prove_with_randomness` then `open`
(`docs/membership/V5Z.md` §2), with its randomness given (`RunCoins`), over a permutation `F`:

1. **The columns** over `T'`, the padding rows filled (row `usedRows + k`'s `X, Y, C` from `pad k`, `V` the gate's):
   `ũ` at position `j` is cell `cellAt j 0`, `ṽ` cell `cellAt j 1` (row `r`'s `X, Y, C, V` are `ũ(y), ṽ(y), ṽ(y + 1),
   ũ(y + 1)`, `y = point(2r)`); their coefficients (`n'` each, `ũ`'s first) are `W`'s data,
   in the `h, a` layout (`MaskHA.embed`, `m + 2` variables); committed and sent; `α` drawn.
2. **`h` on `T'`**: `(ũ S_u D_v + ṽ⁺ S_v D_u) / (D_u D_v)`, `ṽ⁺(y) = ṽ(y + 1)`, `S_u = y + σ_u`,
   `S_v = y + 1 + γ + σ_v`, `D_u = (α + y)(α + σ_u)`, `D_v = (α + y + 1 + γ)(α + σ_v)`; its coefficients (`n'`).
3. **`q`** on the coset `β_m + span(β₀ … β_{m−1})` (`2n'` points, where `deg q < 2n'` makes it exact):
   `(h D_u D_v + ũ S_u D_v + ṽ⁺ S_v D_u + Y³ [(Z'/Z_{P'})(ũ + v) D_v + Z_{R'}(x + 1) G]) / Z'`,
   `G = ṽ(x) + ũ(x + 1) + ṽ(x + 1) + ũ(x) ṽ(x + 1)`; its coefficients. **The `b` correction**: `D_u D_v`'s
   coefficients on the same coset (`X_{2n'} = 1` there, so its top coefficient `c_u c_v` lands on coefficient `0`
   and is taken back), `b = q_{n'} / ((D_u D_v)_{n'} + c_u c_v)`, `q ← q + b D_u D_v` (coefficient `2n'`:
   `b c_u c_v`). Then `A₀ = q`'s low half, `A₁ = div_x(Q_h) + q_{2n'}` (`Q_h` the high half with `q_{2n'}` added at
   `0`), `B₀ = mul_x(h)`, `B₁ = b`.
4. **`T`** in the kernel layout (`MaskKer.embed`, `m + 4` variables); committed and sent; `s` drawn.
5. **The values**: `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` (each column's even and odd coefficients at
   `w₁(s) … w_{h−1}(s)`), `next_u, next_v = σ_u(s), σ_v(s)`; `t, r` drawn.
6. **The openings** (`v5z::verifier::open`): `W`'s and `T`'s through `pcs`, the index's by WHIR
   (`proveClaimWith`).

The inverses are taken one by one (`0⁻¹ = 0`) where the Rust batches them; the Rust's panics (a vanishing `b`
denominator, a nonzero remainder of `div_x`, a rejected challenge) are `none`.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash LeanVM.Prover
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript

/-! ### The tables -/

/-- **The cells with the padding rows filled** (`prove_with_randomness`, step 1): row `usedRows + k`'s cells
`X, Y, C, V` are `pad k`'s `X, Y, C` and `Y + C + X C`. -/
def padCells (c : HalfCircuit) (cells₀ : Array K) (coins : RunCoins) : Array K :=
  let first := c.usedRows
  Array.ofFn (n := cells₀.size) fun i ↦
    let r := i.val / 4
    if first ≤ r then
      let (x, y, cc) := coins.pad (r - first)
      match i.val % 4 with
      | 0 => x
      | 1 => y
      | 2 => cc
      | _ => y + cc + x * cc
    else cells₀.getD i.val 0

/-- **The columns' coefficients** `ũ`, `ṽ` over `T'` (`n'` each): `W`'s data. Row `r`'s `X, Y, C, V` are
`ũ[2r], ṽ[2r], ṽ[2r + 1], ũ[2r + 1]` (`cellAt`). -/
def columnCoeffs (c : HalfCircuit) (cells : Array K) : Array K × Array K :=
  let h := c.cellVars - 1
  let np := 2 ^ h
  (coefficients h 0 (Array.ofFn (n := np) fun j ↦ cells.getD (cellAt j.val 0) 0),
   coefficients h 0 (Array.ofFn (n := np) fun j ↦ cells.getD (cellAt j.val 1) 0))

/-- **`W`** (`masked_witness`): `ũ`'s then `ṽ`'s coefficients in the `h, a` layout, `2^(m+2)` words. -/
def witnessTable5 (uC vC : Array K) (coins : RunCoins) : Array K := MaskHA.embed (uC ++ vC) coins.maskW

/-- `(α + a)(α + b)`. -/
def pairD (α : E) (a b : K) : E := (α + ofK a) * (α + ofK b)

/-- **`h`'s coefficients** (step 2): `(ũ S_u D_v + ṽ⁺ S_v D_u) / (D_u D_v)` on `T'` (`ṽ⁺(y) = ṽ(y + 1)`), then the
transform. -/
def hCoeffs (c : HalfCircuit) (cells : Array K) (α : E) : Array E :=
  let h := c.cellVars - 1
  let np := 2 ^ h
  let gamma := point np + 1
  let (su, sv) := c.sigmaVals
  let vals : Array E := Array.ofFn (n := np) fun j ↦
    let y := point j.val
    let (u, v) := (cells.getD (cellAt j.val 0) 0, cells.getD (cellAt (j.val ^^^ 1) 1) 0)
    let (s1, s2) := (su.getD j.val 0, sv.getD j.val 0)
    let du := pairD α y s1
    let dv := pairD α (y + gamma) s2
    (du * ofK (v * (y + gamma + s2)) + dv * ofK (u * (y + s1))) * (du * dv)⁻¹
  coefficients h 0 vals

/-- `(a₀, …)` padded with zeros to `len` entries. -/
def padTo {M : Type} [Inhabited M] (a : Array M) (len : ℕ) : Array M :=
  Array.ofFn (n := len) fun i ↦ a.getD i.val default

/-- **`q`'s coefficients before the correction and `D_u D_v`'s** on the coset (step 3): both `2n'` coefficients,
`D_u D_v`'s top coefficient `c_u c_v` (the `X_{2n'}` one) taken back from coefficient `0`. -/
def quotientRaw (c : HalfCircuit) (stmt : Statement) (_cells : Array K) (uC vC : Array K) (hC : Array E) (α : E) :
    Array E × Array E :=
  let m := c.cellVars
  let h := m - 1
  let np := 2 ^ h
  let n := 2 * np
  let gamma := point np + 1
  let offset := cosetOffset m
  let (suC, svC) := c.sigmaCoeffs
  let uX : Array K := values m offset (padTo uC n)
  let vX : Array K := values m offset (padTo vC n)
  let suX : Array K := values m offset (padTo suC n)
  let svX : Array K := values m offset (padTo svC n)
  let hX : Array E := values m offset (padTo hC n)
  let tau := rowsVanishing5 h
  let anchors := anchorValues stmt.words
  let parts : Array (E × E) := Array.ofFn (n := n) fun i ↦
    let x := offset + point i.val
    let (u, v) := (uX.getD i.val 0, vX.getD i.val 0)
    let (u1, v1) := (uX.getD (i.val ^^^ 1) 0, vX.getD (i.val ^^^ 1) 0)
    let (s1, s2) := (suX.getD i.val 0, svX.getD i.val 0)
    let du := pairD α x s1
    let dv := pairD α (x + gamma) s2
    let zp := (chain x m).getD h 0
    let rho := zp * (pinPoints5.foldl (fun acc p ↦ acc * (x + p)) 1)⁻¹
    let pin := rho * (u + pinInterpolantAt anchors x)
    let g := v + u1 + v1 + u * v1
    let zr1 := evalLinearized tau (x + 1)
    let copy := hX.getD i.val 0 * (du * dv) + dv * ofK (u * (x + s1)) + du * ofK (v1 * (x + gamma + s2))
    ((copy + y3 * (dv * ofK pin + ofK (zr1 * g))) * ofK zp⁻¹, du * dv)
  let qC := coefficients m offset (parts.map (·.1))
  let ddC := coefficients m offset (parts.map (·.2))
  let top := suC.getD (np - 1) 0 * svC.getD (np - 1) 0
  (qC, ddC.modify 0 (· + ofK top))

/-- An `E`-array's limb `l`. -/
def limbs (a : Array E) (l : ℕ) : Array K := a.map fun x ↦ limbOf x l

/-- **`T`'s data** (step 3) from `q` and `D_u D_v` before the correction, `h`'s coefficients and `c_u c_v`: the
correction `b`, then `A₀, A₁` (`q`'s limbs, `2n'` words), `B₀ = mul_x(h)`, `B₁ = b`; `none` where the Rust panics. -/
def tableData (np : ℕ) (qC ddC hC : Array E) (top : K) : Option MaskKer.TData :=
  let denominator := ddC.getD np 0 + ofK top
  if denominator = 0 then none
  else
    let b := qC.getD np 0 * denominator⁻¹
    let q : Array E := Array.ofFn (n := 2 * np) fun j ↦ qC.getD j.val 0 + b * ddC.getD j.val 0
    let qTop := b * ofK top
    let high : Array E := Array.ofFn (n := np) fun j ↦ q.getD (np + j.val) 0 + (if j.val = 0 then qTop else 0)
    if high.getD 0 0 ≠ 0 then none
    else
      let a1 := (divX high).map (· + qTop)
      let a := (q.extract 0 np) ++ a1
      let b0 := mulX hC
      -- The limb arrays made once (the layout reads them at every word).
      let qs : Array (Array K) := #[limbs a 0, limbs a 1, limbs a 2]
      let ps : Array (Array K) := #[limbs b0 0, limbs b0 1, limbs b0 2]
      some ⟨fun l ↦ qs.getD l #[], fun l ↦ ps.getD l #[], fun l ↦ limbOf b l⟩

/-- **The values at `s`** (step 5): `X = ũ(s)`, `C = ṽ(s + 1)`, `S = ũ(s + 1) + ṽ(s)` and `next_u, next_v`. -/
def valuesAt5 (c : HalfCircuit) (uC vC : Array K) (s : E) : (Fin 3 → E) × E × E :=
  let h := c.cellVars - 1
  let digits := (digitsOf s h).take h
  let (suC, svC) := c.sigmaCoeffs
  let pair (coeffs : Array K) : E × E :=
    let a := novelEval coeffs 0 2 (digits.drop 1)
    let b := novelEval coeffs 1 2 (digits.drop 1)
    (a + s * b, a + (s + 1) * b)
  let (x, v) := pair uC
  let (y, cc) := pair vC
  (![x, cc, v + y], novelEval suC 0 1 digits, novelEval svC 0 1 digits)

/-! ### The prover -/

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The honest prover with PCS operations `pcs`** for its two secret tables (`W`, `T`) over `F`
(`prove_with_randomness` then `open`, `v5z/prover.rs`, `v5z/verifier.rs`): the proof of `stmt` from the cells of a
witness of `c.circuit` (`Circuit.cells`; the padding rows' overwritten), with the randomness `coins`; the index's
commitment and the wiring claim's opening (public) are WHIR's, `fuel` nonces a proof of work. `none` where the Rust
panics or a proof of work fails. -/
def proveWithPcs5 {Hd : Type} (pcs : PcsOps m Hd) (fuel : ℕ) (c : HalfCircuit) (stmt : Statement)
    (cells₀ : Array K) (coins : RunCoins) : m (Option Proof5) := do
  let mv := c.cellVars
  let np := 2 ^ (mv - 1)
  -- The index, public.
  let sigmaHat := c.wiringTable5
  let (indexTree, index) ← commitmentWith F mv sigmaHat
  -- 1. The columns, `W`.
  let cells := padCells c cells₀ coins
  let (uC, vC) := columnCoeffs c cells
  let (wTree, wCom) ← pcs.commit (mv + 2) (witnessTable5 uC vC coins)
  let ch ← Chain.startWith F (label5 index stmt)
  let wS := CommitmentScalars.of wCom
  let ch := ch.absorbCommitment wS
  let (α, ch) ← ch.squeezeWith F
  -- 2–3. `h`, `q`, the correction, `T`.
  let hC := hCoeffs c cells α
  let (qC, ddC) := quotientRaw c stmt cells uC vC hC α
  let (suC, svC) := c.sigmaCoeffs
  let some dt := tableData np qC ddC hC (suC.getD (np - 1) 0 * svC.getD (np - 1) 0) | return none
  let (tTree, tCom) ← pcs.commit (mv + 4) (MaskKer.embed mv dt coins)
  let tS := CommitmentScalars.of tCom
  let ch := ch.absorbCommitment tS
  let (s, _) ← ch.squeezeWith F
  -- 5. The values.
  let (vals, nextU, nextV) := valuesAt5 c uC vC s
  let proof : V5zCore.ReductionProof5 := ⟨wS, tS, vals, nextU, nextV⟩
  -- The claims, and their openings.
  let some r ← reduceWith5 F c.logRows index stmt proof | return none
  let some oW ← pcs.openClaim wTree r.commitments.witness r.claims.witness | return none
  let some oσ ← proveClaimWith F fuel indexTree sigmaHat index r.claims.wiring | return none
  let some oT ← pcs.openClaim tTree r.commitments.table r.claims.copy | return none
  return some ⟨proof, ⟨oW, oσ, oT⟩⟩

/-- **The honest prover** over `F`: `proveWithPcs5` with the real PCS (WHIR). -/
def proveWith5 (fuel : ℕ) (c : HalfCircuit) (stmt : Statement) (cells₀ : Array K) (coins : RunCoins) :
    m (Option Proof5) :=
  proveWithPcs5 F (realPcs F fuel) fuel c stmt cells₀ coins

end With

end PcsQuotient5
