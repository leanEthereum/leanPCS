-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's verifier on calldata (`docs/night/rgas2.md` §2):
-- π2v7 (`Verifier7.lean`) minus the setup constant: transcript `leanvm-rec-pi2v8`, no `κ(t)` in the stream (the verifier computes
-- it from `κ`'s nonzero entries: none in the real circuits), the setup commits `σ` alone, its claim at `t`'s digits, value `σ(t)`.
import RecStatement.Verifier7
import RecStatement.Security

/-!
# π2v8's verifier on calldata

As `Verifier7.lean`, with: `NAME = "leanvm-rec-pi2v8"`; the stream after `Q`'s commitment and `t` is the `2^r` fold values and
**`σ'` only**, then `ρ` (`W`'s fold alone); `κ(t)` is the verifier's (`kappaAt`: `w_m(t) Σ_i κ_i/(t + ω_i)` over `κ`'s nonzero
entries `kents`, zero for the real circuits; it enters the arithmetic as `Inputs.ξ`); **the setup's claim** is at `(w_0, …, w_{m−1})`
(`t`'s digits, padded to the setup stack's variables) with value `σ'`; the setup stack holds `σ`'s `B` coefficients alone (`2^m`
words: `stackVars8`). The arithmetic is `CoreSpec.run7` (π2v8 makes `P_v + κ` the same function of `w` and public data: `κ` any
public column, the formulas' constants part of it); the claims' words are `pcsCalls7`'s.
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- The transcript's name (`NAME`). -/
def name8 : List UInt8 := "leanvm-rec-pi2v8".toUTF8.toList

/-- **The stacks' variables for π2v8**: `W` `m`, `Q` `m + 4`, the setup `m` (`σ` alone), each at least `24` from `m = 20`, else `15`. -/
def stackVars8 (m : ℕ) : ℕ × ℕ × ℕ :=
  let least := if 20 ≤ m then 24 else 15
  (max m least, max (m + 4) least, max m least)

/-- **`κ(t)`, the verifier's**: `w_m(t) Σ_i κ_i/(t + ω_i)` over `κ`'s nonzero entries `(i, κ_i)`. -/
noncomputable def kappaAt (S : CoreSpec E) (kents : List (ℕ × E)) (t : E) : E :=
  QuotientSecurity.sq^[S.logN] t * (kents.map fun x ↦ x.2 / (t + S.ω x.1)).sum

/-- `κ`'s nonzero entries of a circuit with its constants. -/
def kentsOf (c : Pi2Circuit) : List (ℕ × E) :=
  ((List.range c.n).filter fun i ↦ c.kappa i ≠ 0).map fun i ↦ (i, ofK (c.kappa i))

/-- **`Spec` for π2v8**: π2v7's and `κ`'s nonzero entries. -/
structure Spec8 where
  spec7 : Spec7
  kents : List (ℕ × E)

def Spec8.of (c : Pi2Circuit) : Spec8 := ⟨Spec7.of c.circuit, kentsOf c⟩

/-- The inputs of the arithmetic with `κ(t)` the verifier's (`ξ`). -/
noncomputable def Inputs.withKappa (S : CoreSpec E) (kents : List (ℕ × E)) (inp : Inputs E) : Inputs E :=
  { inp with ξ := kappaAt S kents inp.t }

/-- **π2v8's arithmetic**: `run7` at `κ(t)` computed. -/
noncomputable def CoreSpec.run8 (S : CoreSpec E) (terms : List (ℕ × LinF E)) (kents : List (ℕ × E))
    (inp : Inputs E) : Out7 E :=
  S.run7 terms (inp.withKappa S kents)

/-- **The claims' points and values** (π2v8): `W`'s and `Q`'s as π2v7's at `κ(t)` computed, the setup's at `t`'s digits, value `σ'`. -/
noncomputable def CoreSpec.claims8 (S : CoreSpec E) (terms : List (ℕ × LinF E)) (kents : List (ℕ × E))
    (inp : Inputs E) : (List E × E) × (List E × E) × (List E × E) :=
  let c := S.claims7 terms (inp.withKappa S kents)
  let w := digitsList inp.t (S.logN + 1)
  (c.1, (padded (w.take S.logN) (stackVars8 S.logN).2.2, inp.s), c.2.2)

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **`reduce`** (π2v8): the public data, `W`'s root and answer, `α, γ`, `Q`'s, `t`, the fold values, `σ'`, `ρ`; then the arithmetic. -/
noncomputable def reduceWith8 (s : Spec8) (statement : List E) (frameAt : ℕ → List UInt8) :
    UniStatement.ChanM m Reduced7 := do
  let mut pubs := statement
  for rd in s.spec7.spec.reads do
    match rd with
    | .integer b => pubs := pubs ++ [UniStatement.eK (UInt64.ofNat (← UniStatement.nextInteger (m := m) b))]
    | .root =>
      let (lo, hi) ← UniStatement.nextRoot (m := m)
      pubs := pubs ++ [lo, hi]
    | .scalar => pubs := pubs ++ [← UniStatement.nextScalar (m := m)]
    | .narrow => pubs := pubs ++ [← nextNarrow (m := m)]
    | .frame p => pubs := pubs ++ UniStatement.publicWordsOf (frameAt p)
  let wRoot ← UniStatement.nextRoot (m := m)
  let wOod ← UniStatement.nextScalar (m := m)
  let α ← UniStatement.sample F
  let γ ← UniStatement.sample F
  let qRoot ← UniStatement.nextRoot (m := m)
  let qOod ← UniStatement.nextScalar (m := m)
  let t ← UniStatement.sample F
  let a ← UniStatement.nextScalars (m := m) (2 ^ s.spec7.spec.logRow)
  let σ' ← UniStatement.nextScalar (m := m)
  let ρ ← UniStatement.sample F
  let inp : Inputs E := ⟨pubs, α, 0, γ, t, a, 0, σ', ρ⟩
  let cl := s.spec7.spec.core.claims8 s.spec7.terms s.kents inp
  return ⟨pubs, pubs.map pairPoint, (wRoot, qRoot), (wOod, qOod), inp.withKappa s.spec7.spec.core s.kents,
    s.spec7.spec.core.run8 s.spec7.terms s.kents inp, cl.1, cl.2.1, cl.2.2⟩

/-- **π2v8's verifier on calldata** over `F`. -/
noncomputable def runWith8 (s : Spec8) (iv publicInput : List UInt8) (frameAt : ℕ → List UInt8)
    (stream : Array UInt8) : m Outcome7 := do
  let seed ← keccak256With F (name8 ++ iv ++ publicInput ++ (frameReads s.spec7.spec.reads).flatMap frameAt)
  let walk : UniStatement.ChanM m Reduced7 := do
    let r ← reduceWith8 F s (UniStatement.publicWordsOf publicInput) frameAt
    UniStatement.finish (m := m)
    return r
  let (result, chan) ← (walk.run).run (UniStatement.Chan.start seed stream)
  return ⟨result, chan⟩

end With

/-- The run over Keccak-f[1600]. -/
noncomputable def run8 (s : Spec8) (iv publicInput : List UInt8) (frameAt : ℕ → List UInt8) (stream : Array UInt8) :
    Outcome7 :=
  Id.run (runWith8 (m := Id) (fun x ↦ pure (keccakF1600 x)) s iv publicInput frameAt stream)

end RecStatement
