-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v7's verifier on calldata (`docs/night/rlcvp.md` §1),
-- `Verifier.lean`'s transcription for π2v7 (`leanvm-rec-pi2v7`): `α, γ` (no `β`), `κ(t), σ(t)` (no `ξ`, `s`), three claims.
import RecStatement.Verifier
import RecStatement.Lemmas.Verify7

/-!
# π2v7's verifier on calldata

**The transcript** (`KeccakChannel`): the seed `keccak(NAME ‖ IV ‖ public input ‖ frame words)`, `NAME =
"leanvm-rec-pi2v7"`; the public data as in π2v4; `W`'s commitment (root, out-of-domain answer), then **`α, γ`**; `Q`'s
commitment, then `t`; the `2^r` fold values, **`κ' = κ(t)` and `σ' = σ(t)`**, then `ρ`. The arithmetic is
`CoreSpec.run7` (`Lemmas/Verify7.lean`); the contract requires `Out7.all ≠ 0`. **The claims** (after π1's three): `W` at
`(ρ, ρ², …, w_r, …, w_{m−1})` (the fold), the setup at `(w_0, …, w_{m−1}, ρ)` (value `κ' + ρσ'`), `Q` at
`(u, z_0, z_1, y_0, y_1)` (`Out7.value`). The inputs' `β` is unused (zero), `ξ` is `κ'` and `s` is `σ'`.
The public side's terms (`Spec7.terms`) are the public terms of nonzero value, `(tag, value)` (`Spec::port_terms`).
-/

namespace RecStatement

open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash

/-- **π2v7's public side**: the public terms of nonzero value as `(tag, value)`. -/
def termsOf (c : Circuit) : List (ℕ × LinF E) :=
  (c.publicTerms.filter fun t ↦ !t.isZero).map fun t ↦ (t.tag, t.value.toF)

/-- **`Spec` for π2v7** (`Spec::of`): π2v4's and the public side's terms. -/
structure Spec7 where
  spec : Spec
  terms : List (ℕ × LinF E)

def Spec7.of (c : Circuit) : Spec7 := ⟨Spec.of c, termsOf c⟩

/-- The transcript's name (`NAME`). -/
def name7 : List UInt8 := "leanvm-rec-pi2v7".toUTF8.toList

/-- The IV's tag (unchanged: `leanvm-rec-iv-v4`). -/
def ivTag7 : List UInt8 := "leanvm-rec-iv-v4".toUTF8.toList

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **`iv`** over `F` for π2v7 (`prover::iv`). -/
def ivWith7 (pi1Iv setupRoot : List UInt8) (setupOod : E) (digest : List UInt8) (logN : ℕ) : m (List UInt8) := do
  let d ← keccak256With F (ivTag7 ++ pi1Iv ++ setupRoot ++ UniKeccak.elementBytes24 setupOod ++ digest ++
    [logN.toUInt8])
  return digestBytes d

end With

/-- **The claims' points and values** (π2v7): `W`'s, the setup's, `Q`'s. -/
def CoreSpec.claims7 (S : CoreSpec E) (terms : List (ℕ × LinF E)) (inp : Inputs E) :
    (List E × E) × (List E × E) × (List E × E) :=
  let m := S.logN
  let r := S.logRow
  let w := digitsList inp.t (m + 1)
  let o := S.run7 terms inp
  let wInvs := wInvsList w m o.wm⁻¹
  let uList := (List.range m).map fun l ↦ 1 + wInvs.getD l 0 + wInvs.getD (l + 1) 0
  let vars := stackVars m
  let rhos := (List.range r).map fun l ↦ sqIter inp.ρ l
  ((padded (rhos ++ (w.drop r).take (m - r)) vars.1, foldW rhos r inp.a),
    (padded (w.take m ++ [inp.ρ]) vars.2.2, inp.ξ + inp.ρ * inp.s),
    (padded (uList ++ [o.z0, o.z1, S.y0, S.y1]) vars.2.1, o.value))

/-- **What the verifier leaves** (`Reduced`, π2v7). -/
structure Reduced7 where
  scalars : List E
  pairPoints : List (E × E)
  roots : (E × E) × (E × E)
  oods : E × E
  inputs : Inputs E
  out : Out7 E
  witness : List E × E
  setup : List E × E
  quotient : List E × E

section With

variable {m : Type → Type} [Monad m] (F : KeccakState → m KeccakState)

/-- **`reduce`** (π2v7): the public data, `W`'s root and answer, `α, γ`, `Q`'s, `t`, the fold values, `κ'`, `σ'`, `ρ`;
then the arithmetic. -/
def reduceWith7 (s : Spec7) (statement : List E) (frameAt : ℕ → List UInt8) : UniStatement.ChanM m Reduced7 := do
  let mut pubs := statement
  for rd in s.spec.reads do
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
  let a ← UniStatement.nextScalars (m := m) (2 ^ s.spec.logRow)
  let κ' ← UniStatement.nextScalar (m := m)
  let σ' ← UniStatement.nextScalar (m := m)
  let ρ ← UniStatement.sample F
  let inp : Inputs E := ⟨pubs, α, 0, γ, t, a, κ', σ', ρ⟩
  let cl := s.spec.core.claims7 s.terms inp
  return ⟨pubs, pubs.map pairPoint, (wRoot, qRoot), (wOod, qOod), inp, s.spec.core.run7 s.terms inp,
    cl.1, cl.2.1, cl.2.2⟩

/-- **A run's outcome** (π2v7). -/
structure Outcome7 where
  result : Except UniStatement.UniError Reduced7
  chan : UniStatement.Chan

/-- **The verdict**: no error, and the one product `all` is nonzero. -/
def Outcome7.accepts (o : Outcome7) : Bool :=
  match o.result with
  | .ok r => r.out.all != 0
  | .error _ => false

/-- **π2v7's verifier on calldata** over `F`. -/
def runWith7 (s : Spec7) (iv publicInput : List UInt8) (frameAt : ℕ → List UInt8) (stream : Array UInt8) :
    m Outcome7 := do
  let seed ← keccak256With F (name7 ++ iv ++ publicInput ++ (frameReads s.spec.reads).flatMap frameAt)
  let walk : UniStatement.ChanM m Reduced7 := do
    let r ← reduceWith7 F s (UniStatement.publicWordsOf publicInput) frameAt
    UniStatement.finish (m := m)
    return r
  let (result, chan) ← (walk.run).run (UniStatement.Chan.start seed stream)
  return ⟨result, chan⟩

end With

/-- The run over Keccak-f[1600]. -/
def run7 (s : Spec7) (iv publicInput : List UInt8) (frameAt : ℕ → List UInt8) (stream : Array UInt8) : Outcome7 :=
  Id.run (runWith7 (m := Id) (fun x ↦ pure (keccakF1600 x)) s iv publicInput frameAt stream)

end RecStatement
