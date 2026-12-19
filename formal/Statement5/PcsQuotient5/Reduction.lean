-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- Transcribed from `crates/membership/quotient/src/v5z/verifier.rs` (`label`, `stream`, `limb_coordinates`, `y3`,
-- `reduce`, `embed_point`, `verify`). The transcript, the commitments and the claims are `formal/Statement`'s
-- (`PcsQuotient`); fields and Keccak-256 are leanerVM's (branch `mumbai`, commit 6175f1a0, MIT OR Apache-2.0).
import PcsQuotient5.Half
import PcsQuotient5.Layout
import V5zCore.Protocol5

/-!
# v5c's reduction: two commitments and five field elements to three claims

The verifier of `docs/membership/V5Z.md` §2 with v5c's changes (`docs/night/mgas.md`; `reduce`, `verify`,
`v5z/verifier.rs`): from the statement and the reduction's proof (`V5zCore.ReductionProof5`: `W`'s and `T`'s
commitments, each a root and its out-of-domain answer, `X, C, S = V + Y` and `next_u, next_v`), the two commitments
it names and **three claims**: the witness claim on `W` (in
its `h, a` layout), the wiring claim on the index (`σ_u, σ_v`), the copy claim on `T` (in its kernel layout).

**The transcript** (`V5zCore.transcript5`; the Keccak-256 chain of `formal/Statement`, label `membership-v5c`):
`W` (root, answer) → `α` → `T` (root, answer) → `s` → `X, C, S, next_u, next_v` → `t`, `r` (label
`membership-v5c`).

**The revealed values**: `X = ũ(s)`, `C = ṽ(s + 1)` (the copy slot at `s`), `S = ũ(s + 1) + ṽ(s)` (`V + Y`).

**The claims**, `p_k = w_k(s) / (1 + w_k(s))` (`k < h = m − 1`) the coordinates of `s` in the novel basis:

* **witness**, on `W` at `embedPoint (c₀, p₁ … p_{h−1}, t)`, `c₀ = (t + s)/(1 + t + s)` (the conic of rank-one
  points reading `W` through `X, C, S` alone), value `N' · wRead c₀ t s (X, S, 0, C)`
  `= N'/(1 + t + s) · [(1 + t²) X + t² C + (t + t²) S]`, `N' = Π_{1 ≤ k < h} 1/(1 + w_k(s))`;
* **wiring**, on the index at `(p₀ … p_{h−1}, r)`: `N ((1 + r) next_u + r next_v)`, `N = N' / (1 + w₀(s))`;
* **copy**, on `T` at `MaskKer.point (p, ε₀, ε₁, ζ/(1 + ζ), κ)`, `ε₀ = Y²/(1 + Y²)`, `ε₁ = Y/(1 + Y)`,
  `ζ = Z'(s) s`, `κ = D_u D_v / (ζ + D_u D_v)`: value `ε N/(1 + ζ) · s · rest(s) / (ζ + D_u D_v)`,
  `ε = 1/((1 + Y)(1 + Y²))`, `rest = X S_u D_v + C S_v D_u + Y³ [(Z'/Z_{P'})(X + v) D_v + Z_{R'}(s + 1) G]`,
  `G = S + C + X C`, `D_v = (α + s + 1 + γ)(α + next_v)`, `S_v = s + 1 + γ + next_v`.

It rejects (`none`) a size the commitments do not take, a root whose halves have a top limb, and a degenerate
challenge: a zero among `1 + w_k(s)` (`k < h`), `1 + ζ`, `ζ + D_u D_v`, `s + p_k` (the pins), `1 + t + s`, `s`,
`Z'(s)`.

**Transcription.** As `formal/Statement`'s: the scalar is `E`; the proof a structure (eleven scalars in the
stream's order); the inverses one by one where the Rust inverts one product, after the same check.
-/

namespace PcsQuotient5

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open PcsQuotient PcsQuotient.Domain PcsQuotient.Transcript

/-! ### The label, the stream -/

/-- **`NAME`** (`v5z/mod.rs`): the transcript's name, the label's first fourteen bytes (v5c). -/
def protocolName5 : List UInt8 := "membership-v5c".toUTF8.toList

/-- **`label`** (`v5z/verifier.rs`): the transcript's seed, the name, the index commitment (its root, then its
out-of-domain answer as `element_bytes`), the statement. -/
def label5 (index : Commitment) (stmt : Statement) : List UInt8 :=
  protocolName5 ++ digestBytes index.root ++ elementBytes index.ood ++ stmt.y.toList ++ stmt.root.toList

/-- The stream of eleven scalars (`stream`, `v5z/verifier.rs`): `W`'s three, `T`'s three, `X, C, S`, `next_u`,
`next_v`. -/
def stream5 (p : V5zCore.ReductionProof5) : List E :=
  p.witness.stream ++ p.table.stream ++ List.ofFn p.vals ++ [p.nextU, p.nextV]

/-- The proof a stream of exactly eleven scalars is; `none` for any other length (`Exhausted`, `Trailing`). -/
def ofStream5 : List E → Option V5zCore.ReductionProof5
  | [w0, w1, wo, t0, t1, tz, x, c, sm, nu, nv] =>
    some ⟨⟨(w0, w1), wo⟩, ⟨(t0, t1), tz⟩, ![x, c, sm], nu, nv⟩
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

/-! ### The claims' pieces, in `Kc5`'s terms

The claims' values are written with `formal/Kc5`'s reading of them (`wRead5` is `Kc5.wRead`, `restAt5` the `rest` of `Kc5.copyCheck`), so
that "the claims hold" unfolds to `Kc5.Accepts5` (WP-M): the witness value is `N' · wRead c₀ t s (expand (X, C, S))`, the
wiring value `N ((1 + r) next_u + r next_v)`, the copy value `ε N (1 + ζ)⁻¹ (ζ + D_u D_v)⁻¹ s · rest`, `rest` the
`rest` of `Kc5.copyCheck` at `θ = Y³` with `(Z'/Z_{P'})(s)(X + v(s))` and `Z_{R'+1}(s)` evaluated (`pinnedAt5`,
`rowsNextAt5`). -/

/-- `Kc5.expand`: the revealed triple `(X, C, S)` as the witness claim reads it, `(ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))
= (X, S, 0, C)`. -/
def expand5 (v : Fin 3 → E) : Fin 4 → E := ![v 0, v 2, 0, v 1]

/-- `Kc5.conicC0`: the conic's coordinate 0, `c₀ = (t + s)/(1 + t + s)` (`c₂₃ = t`). -/
def conicC05 (t s : E) : E := (t + s) * (1 + t + s)⁻¹

/-- `Kc5.partials`: the partial values `(u₀, u₁, v₀, v₁)` of `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))` at `s`,
`u₁ = x₀ + x₁`, `u₀ = x₀ + s u₁`. -/
def partials5 (s : E) (x : Fin 4 → E) : Fin 4 → E :=
  ![x 0 + s * (x 0 + x 1), x 0 + x 1, x 2 + s * (x 2 + x 3), x 2 + x 3]

/-- `Kc5.rankOne`: the witness claim's rank-one point `(1 + c₂₃, c₂₃) ⊗ (1 + c₀, c₀)`. -/
def rankOne5 (c0 c23 : E) : Fin 4 → E :=
  ![(1 + c23) * (1 + c0), (1 + c23) * c0, c23 * (1 + c0), c23 * c0]

/-- `Kc5.wRead` (`Bridge.lean`: `wRead5_eq`): the witness claim's reading of `x = (ũ(s), ũ(s + 1), ṽ(s), ṽ(s + 1))`
at `s`. -/
def wRead5 (c0 c23 s : E) (x : Fin 4 → E) : E := ∑ j, rankOne5 c0 c23 j * partials5 s x j

/-- `w_k(s)`, `k ≤ h`: `w₀ = s`, `w_{k+1} = w_k² + w_k`; `w_h = Z'(s)`. -/
def wAt5 (s : E) (h k : ℕ) : E := (digitsOf s h).getD k 0

/-- `N' = Π_{1 ≤ k < h} (1 + w_k(s))⁻¹`, the witness claim's scale. -/
def normRest5 (s : E) (h : ℕ) : E := (List.range' 2 (h - 2)).foldl (fun acc k ↦ acc * (1 + wAt5 s h k)⁻¹)
  (1 + wAt5 s h 1)⁻¹

/-- `N = N' (1 + s)⁻¹`, the wiring and copy claims' scale. -/
def normAll5 (s : E) (h : ℕ) : E := normRest5 s h * (1 + wAt5 s h 0)⁻¹

/-- The coordinates `p_k = w_k(s) / (1 + w_k(s))`, `k < h`. -/
def coords5 (s : E) (h : ℕ) : List E := (List.range h).map fun k ↦ wAt5 s h k * (1 + wAt5 s h k)⁻¹

/-- `(X + v)/Z_{P'}` at `s`: `X Π_k (s + p_k)⁻¹ + Σ_k v_k λ_k (s + p_k)⁻¹`, the words, then the constants `0` (no
term), `1`, `3` (`reduce`'s `pinned`). -/
def pinnedAt5 (stmt : Statement) (s x : E) : E :=
  (List.range publicRows).foldl
    (fun acc k ↦
      if k < publicWords then
        acc + ofK (stmt.words.getD k 0) * ofK (pinWeights5.getD k 0) * (s + ofK (pinPoints5.getD k 0))⁻¹
      else if anchorValues [] k = 0 then acc
      else acc + ofK (pinWeights5.getD k 0 * anchorValues [] k) * (s + ofK (pinPoints5.getD k 0))⁻¹)
    (x * (List.range publicRows).foldl (fun acc k ↦ acc * (s + ofK (pinPoints5.getD k 0))⁻¹) 1)

/-- `Z_{R'+1}(s) = Z_{R'}(s + 1) = τ₀ + Σ_{k < h} τ_k w_k(s)`. -/
def rowsNextAt5 (s : E) (h : ℕ) : E :=
  let tau := rowsVanishing5 h
  (List.range h).foldl (fun acc k ↦ acc + ofK (tau.getD k 0) * wAt5 s h k) (ofK (tau.getD 0 0))

/-- **`rest(s)`** as `Kc5.copyCheck` writes it, `θ` the merge constant (`Y³`), `γ` the *shifted* offset `γ + 1` of the
copy slot's `ṽ`-cell, `kap = (Z'/Z_{P'})(s)(X + v(s))`, `zr1 = Z_{R'+1}(s)`, `vals = (X, C, S)`. -/
def restAt5 (θ α s γ nU nV kap zr1 : E) (vals : Fin 3 → E) : E :=
  let du := (α + s) * (α + nU)
  let dv := (α + s + γ) * (α + nV)
  let G := vals 2 + vals 1 + vals 0 * vals 1
  vals 0 * (s + nU) * dv + vals 1 * (s + γ + nV) * du + θ * (kap * dv + zr1 * G)

/-- The shifted offset `γ + 1` of the copy slot's `ṽ`-cell, `γ = β_{h}` (`gamma`, `reduce`). -/
def gamma5 (h : ℕ) : E := ofK (point (2 ^ h) + 1)

/-- The challenge is degenerate (`VerifyError::Degenerate`): a zero among `1 + w_k(s)` (`k < h`), `1 + ζ`,
`ζ + D_u D_v`, `s + p_k`, `1 + t + s`, `s`, `Z'(s)`. -/
def degenerate5 (h : ℕ) (α s t nU nV : E) : Bool :=
  let z := wAt5 s h h
  let zeta := z * s
  let gamma : E := gamma5 h
  let dd := (α + s) * (α + nU) * ((α + s + gamma) * (α + nV))
  let denominators : List E := (List.range h).map (fun k ↦ 1 + wAt5 s h k) ++ [1 + zeta, zeta + dd] ++
    pinPoints5.map (fun p ↦ s + ofK p) ++ [1 + t + s]
  denominators.any (· = 0) || s = 0 || z = 0

/-! ### The claims at given challenges (`reduce`, `v5z/verifier.rs`) -/

/-- **The claims of a proof at the challenges** `α, s, t, r`, the values `X, C, S` and `next_u, next_v`,
or `none` if a denominator vanishes (`VerifyError::Degenerate`): `reduce` after its transcript reads, its values
in `Kc5`'s terms (above); the witness point's coordinate 0 is `c₀ = (t + s)/(1 + t + s)`, its top one `t`. -/
def claimsAt5 (logRows : ℕ) (stmt : Statement) (α s t r : E) (vals : Fin 3 → E) (nextU nextV : E) :
    Option Claims :=
  let m := cellVars logRows
  let h := m - 1
  if degenerate5 h α s t nextU nextV then none
  else
    let z := wAt5 s h h
    let zeta := z * s
    let gamma : E := gamma5 h
    let dd := (α + s) * (α + nextU) * ((α + s + gamma) * (α + nextV))
    let p := coords5 s h
    let rest := restAt5 y3 α s gamma nextU nextV (z * pinnedAt5 stmt s (vals 0)) (rowsNextAt5 s h) vals
    some
      { witness := ⟨MaskHA.embedPoint ([conicC05 t s] ++ (p.drop 1).take (h - 1) ++ [t]),
          normRest5 s h * wRead5 (conicC05 t s) t s (expand5 vals)⟩
        wiring := ⟨p ++ [r], normAll5 s h * ((1 + r) * nextU + r * nextV)⟩
        copy := ⟨MaskKer.point m p limbCoordinates.1.1 limbCoordinates.1.2 (zeta * (1 + zeta)⁻¹) (dd * (zeta + dd)⁻¹),
          limbCoordinates.2 * normAll5 s h * (1 + zeta)⁻¹ * s * rest * (zeta + dd)⁻¹⟩ }

/-! ### The reduction's verifier, over a permutation -/

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **The reduction's verifier** over the permutation `F` (`verify` and `reduce`, `v5z/verifier.rs`), on the
circuit committed as `index`, in `V5zCore.transcript5`'s order: read `W`'s commitment, draw `α`; read `T`'s, draw
`s`; read `X, C, S, next_u, next_v`, draw `t`, `r`; then the claims. `none` on a size the commitments do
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
  let (t, c) ← c.squeezeWith F
  let (r, _) ← c.squeezeWith F
  return (claimsAt5 logRows stmt α s t r p.vals p.nextU p.nextV).map fun claims ↦ ⟨⟨witness, table⟩, claims⟩

end With

/-- The reduction over Keccak-f[1600] (`v5z::verifier::verify` before the openings). -/
def reduce5 (logRows : ℕ) (index : Commitment) (stmt : Statement) (p : V5zCore.ReductionProof5) :
    Option Reduced :=
  Id.run (reduceWith5 (m := Id) (fun s ↦ pure (keccakF1600 s)) logRows index stmt p)

end PcsQuotient5
