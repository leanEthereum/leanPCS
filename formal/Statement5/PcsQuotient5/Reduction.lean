-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/verifier.rs` (`label`, `stream`, `limb_coordinates`, `y3`,
-- `reduce`, `embed_point`, `verify`). The transcript, the commitments and the claims are `formal/Statement`'s
-- (`PcsQuotient`); fields and Keccak-256 are leanerVM's (branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Half
import PcsQuotient5.Layout
import V5zCore.Protocol5

/-!
# v5z's reduction: two commitments and six field elements to three claims

The verifier of `docs/membership/V5Z.md` §2 (`reduce`, `verify`, `v5z/verifier.rs`): from the statement and the
reduction's proof (`V5zCore.ReductionProof5`: `W`'s and `T`'s commitments, each a root and its out-of-domain answer,
`X, C, Y, V` and `next_u, next_v`), the two commitments it names and **three claims**: the witness claim on `W` (in
its `h, a` layout), the wiring claim on the index (`σ_u, σ_v`), the copy claim on `T` (in its kernel layout).

**The transcript** (`V5zCore.transcript5`; the Keccak-256 chain of `formal/Statement`, label `membership-v5z`):
`W` (root, answer) → `α` → `T` (root, answer) → `s` → `X, C, Y, V, next_u, next_v` → `c₀`, `c₂₃`, `r`.

**The claims**, `p_k = w_k(s) / (1 + w_k(s))` (`k < h = m − 1`) the coordinates of `s` in the novel basis:

* **witness**, on `W` at `embedPoint (c₀, p₁ … p_{h−1}, c₂₃)`, value
  `N' [(1 + c₂₃)((1 + c₀) A_u + c₀ B_u) + c₂₃ ((1 + c₀) A_v + c₀ B_v)]`, `B_u = X + C`, `A_u = X + s B_u` (`ṽ`: `Y`,
  `V`), `N' = Π_{1 ≤ k < h} 1/(1 + w_k(s))`;
* **wiring**, on the index at `(p₀ … p_{h−1}, r)`: `N ((1 + r) next_u + r next_v)`, `N = N' / (1 + w₀(s))`;
* **copy**, on `T` at `MaskKer.point (p, ε₀, ε₁, ζ/(1 + ζ), κ)`, `ε₀ = Y²/(1 + Y²)`, `ε₁ = Y/(1 + Y)`,
  `ζ = Z'(s) s`, `κ = D_u D_v / (ζ + D_u D_v)`: value `ε N/(1 + ζ) · s · rest(s) / (ζ + D_u D_v)`,
  `ε = 1/((1 + Y)(1 + Y²))`, `rest = X S_u D_v + Y S_v D_u + Y³ [(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G]`,
  `G = Y + V + C + X C`.

It rejects (`none`) a size the commitments do not take, a root whose halves have a top limb, and a degenerate
challenge: a zero among `1 + w_k(s)` (`k < h`), `1 + ζ`, `ζ + D_u D_v`, `s + p_k` (the pins), `s`, `Z'(s)`.

**Transcription.** As `formal/Statement`'s: the scalar is `E`; the proof a structure (twelve scalars in the
stream's order); the inverses one by one where the Rust inverts one product, after the same check.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript

/-! ### The label, the stream -/

/-- **`NAME`** (`v5z/mod.rs`): the transcript's name, the label's first fourteen bytes. -/
def protocolName5 : List UInt8 := "membership-v5z".toUTF8.toList

/-- **`label`** (`v5z/verifier.rs`): the transcript's seed, the name, the index commitment (its root, then its
out-of-domain answer as `element_bytes`), the statement. -/
def label5 (index : Commitment) (stmt : Statement) : List UInt8 :=
  protocolName5 ++ digestBytes index.root ++ elementBytes index.ood ++ stmt.y.toList ++ stmt.root.toList

/-- The stream of twelve scalars (`stream`, `v5z/verifier.rs`): `W`'s three, `T`'s three, `X, C, Y, V`, `next_u`,
`next_v`. -/
def stream5 (p : V5zCore.ReductionProof5) : List E :=
  p.witness.stream ++ p.table.stream ++ List.ofFn p.vals ++ [p.nextU, p.nextV]

/-- The proof a stream of exactly twelve scalars is; `none` for any other length (`Exhausted`, `Trailing`). -/
def ofStream5 : List E → Option V5zCore.ReductionProof5
  | [w0, w1, wo, t0, t1, tz, x, c, y, v, nu, nv] =>
    some ⟨⟨(w0, w1), wo⟩, ⟨(t0, t1), tz⟩, ![x, c, y, v], nu, nv⟩
  | _ => none

/-! ### Constants -/

/-- **`limb_coordinates`** (`v5z/verifier.rs`): `T`'s limb coordinates `(ε₀, ε₁) = (Y²/(1 + Y²), Y/(1 + Y))` and
the scale `1/((1 + Y)(1 + Y²))` of their weights. -/
def limbCoordinates : (E × E) × E :=
  let d1 := 1 + ey
  let d2 := 1 + ey * ey
  ((ey * ey * d2⁻¹, ey * d1⁻¹), (d1 * d2)⁻¹)

/-- **`y3`**: `Y³ = Y + 1`. -/
def y3 : E := ey + 1

/-! ### The claims at given challenges (`reduce`, `v5z/verifier.rs`) -/

/-- **The claims of a proof at the challenges** `α, s, c₀, c₂₃, r`, the values `X, C, Y, V` and `next_u, next_v`,
or `none` if a denominator vanishes (`VerifyError::Degenerate`). Line by line `reduce` after its transcript reads. -/
def claimsAt5 (logRows : ℕ) (stmt : Statement) (α s c0 c23 r : E) (vals : Fin 4 → E) (nextU nextV : E) :
    Option Claims :=
  let m := cellVars logRows
  let h := m - 1
  -- `w_k(s)`, `k ≤ h`: `w_h = Z'(s)`.
  let w := digitsOf s h
  let wAt (k : ℕ) : E := w.getD k 0
  let z := wAt h
  let zeta := z * s
  let gamma : E := ofK (point (2 ^ h))
  let du := (α + s) * (α + nextU)
  let dv := (α + s + gamma) * (α + nextV)
  let dd := du * dv
  -- One inversion: `1 + w_k` (`k < h`), `1 + ζ`, `ζ + D_u D_v`, `s + p_k`; `s` and `Z'(s)` only checked nonzero.
  let denominators : List E := (List.range h).map (fun k ↦ 1 + wAt k) ++ [1 + zeta, zeta + dd] ++
    pinPoints5.map (fun p ↦ s + ofK p)
  if denominators.any (· = 0) || s = 0 || z = 0 then none
  else
    let inv (k : ℕ) : E := (denominators.getD k 1)⁻¹
    let p : List E := (List.range h).map fun k ↦ wAt k * inv k
    let zetaInverse := inv h
    let copyInverse := inv (h + 1)
    let pinInverse (k : ℕ) : E := inv (h + 2 + k)
    let nRest := (List.range' 2 (h - 2)).foldl (fun acc k ↦ acc * inv k) (inv 1)
    let nAll := nRest * inv 0
    let x := vals 0
    let c := vals 1
    let y := vals 2
    let v := vals 3
    -- The witness claim.
    let bu := x + c
    let bv := y + v
    let au := x + s * bu
    let av := y + s * bv
    let c01 := 1 + c0
    let witnessValue := nRest * ((1 + c23) * (c01 * au + c0 * bu) + c23 * (c01 * av + c0 * bv))
    let witnessPoint := [c0] ++ (p.drop 1).take (h - 1) ++ [c23]
    -- The wiring claim.
    let wiringValue := nAll * ((1 + r) * nextU + r * nextV)
    let wiringPoint := p ++ [r]
    -- The copy claim: `rest(s)`.
    let gate := y + v + c + x * c
    let tau := rowsVanishing5 h
    let zRowsNext := (List.range h).foldl (fun acc k ↦ acc + ofK (tau.getD k 0) * wAt k) (ofK (tau.getD 0 0))
    let pubWords := stmt.words
    -- `(X + v)/Z_{P'} = X Π_k 1/(s + p_k) + Σ_k v_k λ_k/(s + p_k)`: the words, then the constants `0` (no term),
    -- `1`, `3`.
    let pinned := (List.range publicRows).foldl
      (fun acc k ↦
        if k < publicWords then acc + ofK (pubWords.getD k 0) * ofK (pinWeights5.getD k 0) * pinInverse k
        else if anchorValues [] k = 0 then acc
        else acc + ofK (pinWeights5.getD k 0 * anchorValues [] k) * pinInverse k)
      (x * (List.range publicRows).foldl (fun acc k ↦ acc * pinInverse k) 1)
    let rest := x * (s + nextU) * dv + y * (s + gamma + nextV) * du + y3 * (z * pinned * dv + zRowsNext * gate)
    let copyValue := limbCoordinates.2 * nAll * zetaInverse * s * rest * copyInverse
    let kappa := dd * copyInverse
    let copyPoint := MaskKer.point m p limbCoordinates.1.1 limbCoordinates.1.2 (zeta * zetaInverse) kappa
    some
      { witness := ⟨MaskHA.embedPoint witnessPoint, witnessValue⟩
        wiring := ⟨wiringPoint, wiringValue⟩
        copy := ⟨copyPoint, copyValue⟩ }

/-! ### The reduction's verifier, over a permutation -/

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The reduction's verifier** over the permutation `F` (`verify` and `reduce`, `v5z/verifier.rs`), on the
circuit committed as `index`, in `V5zCore.transcript5`'s order: read `W`'s commitment, draw `α`; read `T`'s, draw
`s`; read `X, C, Y, V, next_u, next_v`, draw `c₀`, `c₂₃`, `r`; then the claims. `none` on a size the commitments do
not take (`Shape`), a root whose halves have a top limb (`NotARoot`) or a vanishing denominator (`Degenerate`). -/
def reduceWith5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    m (Option Reduced) := do
  if ¬ Supported logRows then return none
  let c ← Chain.startWith F (label5 index stmt)
  let some (witness, c) := readCommitment c p.witness | return none
  let (α, c) ← c.squeezeWith F
  let some (table, c) := readCommitment c p.table | return none
  let (s, c) ← c.squeezeWith F
  let c := (((List.ofFn p.vals).foldl Chain.absorb c).absorb p.nextU).absorb p.nextV
  let (c0, c) ← c.squeezeWith F
  let (c23, c) ← c.squeezeWith F
  let (r, _) ← c.squeezeWith F
  return (claimsAt5 logRows stmt α s c0 c23 r p.vals p.nextU p.nextV).map fun claims ↦ ⟨⟨witness, table⟩, claims⟩

end With

/-- The reduction over Keccak-f[1600] (`v5z::verifier::verify` before the openings). -/
def reduce5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    Option Reduced :=
  Id.run (reduceWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) logRows index stmt p)

end PcsQuotient5
