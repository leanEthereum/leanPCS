module

public import Spec.Membership.Half
public import Spec.LeanPcs.Prover
public import Spec.Frame.Oracle

/-!
# Membership: the index

`crates/membership/quotient/src/v5z/index.rs` (`Index::new`, `coset`, `half_offset`, `b_denominator`,
`e_coefficients`) and `v5z/circuit.rs` (`HalfCircuit`).

The wiring's two half polynomials `σ_u`, `σ_v` (degree `< n'`): `σ_u(y)` the label of the successor of the
`ũ`-cell at `y ∈ T'`, `σ_v(y)` that of the `ṽ`-cell at `y + 1` (the copy slot at `y`). **The committed table**
(`Index.table`) is their coefficients in the novel basis, `σ_u`'s then `σ_v`'s (`2^m` words, `m` variables, the
top one choosing `σ_v`); its leanPCS commitment (rate `1/2`) is the verifier's index commitment, a constant of the
deployed contract (`Data.indexCommitment`). `Index::new` also asserts the pole condition and that the `b`
correction's denominator is not the zero polynomial in `α` (`Index.checks`); neither changes the commitment.
-/

@[expose] public section

namespace Spec.Membership

open LeanVM.Parameters LeanVM.Protocol.KeccakHash
open LeanVM.Semantics (KeccakState)

/-- **The index** (`Index`, with `HalfCircuit`): the circuit (its size, rows and inputs, for the prover's cells),
its padded wiring, and `σ_u`'s and `σ_v`'s coefficients (`n'` each). -/
structure Index where
  circuit : Circuit
  sigma : Array Nat
  sigmaU : Array K
  sigmaV : Array K
  deriving Inhabited

/-- The cells' variables, `m = logRows + 2`. -/
def Index.vars (index : Index) : Nat := index.circuit.logRows + 2

/-- `σ_u`, `σ_v` on `T'` (`su_vals`, `sv_vals`): at position `j`, the label of the successor of the `ũ`-cell at `j`
(`cellAt j 0`) and of the `ṽ`-cell at `j + 1` (`cellAt (j ^^^ 1) 1`). -/
def sigmaValues (logRows : Nat) (sigma : Array Nat) : Array K × Array K :=
  let n := 2 ^ (logRows + 2)
  let np := n / 2
  (Array.ofFn (n := np) fun j ↦ cellLabel (sigma.getD (cellAt j.val 0) 0) n,
   Array.ofFn (n := np) fun j ↦ cellLabel (sigma.getD (cellAt (j.val ^^^ 1) 1) 0) n)

/-- **The index of a circuit** (`Index::new` of `HalfCircuit::of`, without its checks). -/
def Index.of (circuit : Circuit) : Index :=
  let sigma := paddedSigma circuit
  let (su, sv) := sigmaValues circuit.logRows sigma
  ⟨circuit, sigma, coefficients (circuit.logRows + 1) 0 su, coefficients (circuit.logRows + 1) 0 sv⟩

/-- **The committed wiring table**: `σ_u`'s coefficients then `σ_v`'s, `2^m` words. -/
def Index.table (index : Index) : Array K := index.sigmaU ++ index.sigmaV

/-- A table as a vector of `2^n` words (`0` past its end). -/
def toWords (n : Nat) (words : Array K) : Vector K (2 ^ n) := Vector.ofFn fun i ↦ words.getD i.val 0

/-- **`coset`**: the offset `β_m` of the quotient's coset `β_m + span(β₀ … β_{m−1})`. -/
def cosetOffset (m : Nat) : K := betaAt m

/-- **`half_offset`**: the offset of the coset's half `k`, `β_m + point(k n')`. -/
def halfOffset (m k : Nat) : K := cosetOffset m + point (k * 2 ^ (m - 1))

/-- **`b_denominator`**: `(D_u D_v)_{n'} + c_u c_v` as a polynomial in `α`, lowest first: `E₀[n'] + c_u c_v`,
`E₁[n']`, `E₂[n']`, from `E₀ = x σ_u (x + γ₁) σ_v`, `E₁ = (x + σ_u)(x + γ₁) σ_v + x σ_u (x + γ₁ + σ_v)`,
`E₂ = x σ_u + (x + γ₁) σ_v + (x + σ_u)(x + γ₁ + σ_v)` on the quotient's coset, interpolated
(`e_coefficients`). -/
def Index.bDenominator (index : Index) : K × K × K :=
  let m := index.vars
  let np := 2 ^ (m - 1)
  let n := 2 * np
  let gamma := gamma1 np
  let su := values m (cosetOffset m) (toWords m index.sigmaU).toArray
  let sv := values m (cosetOffset m) (toWords m index.sigmaV).toArray
  let at_ (e : Nat) : Array K := Array.ofFn (n := n) fun i ↦
    let x := cosetOffset m + point i.val
    let (u, v) := (su.getD i.val 0, sv.getD i.val 0)
    let (xu, xgv, xs, xgs) := (x + u, x + gamma + v, x * u, (x + gamma) * v)
    if e = 0 then xs * xgs else if e = 1 then xu * xgs + xs * xgv else xs + xgs + xu * xgv
  let coeff (e : Nat) : K := (coefficients m (cosetOffset m) (at_ e)).getD np 0
  let top := index.sigmaU.getD (np - 1) 0 * index.sigmaV.getD (np - 1) 0
  (coeff 0 + top, coeff 1, coeff 2)

/-- **`Index::new`'s checks**: the pole condition, and the `b` correction's denominator not the zero polynomial. -/
def Index.checks (index : Index) : Bool :=
  poleConditionHolds index.sigma &&
    (let (d0, d1, d2) := index.bDenominator; d0 != 0 || d1 != 0 || d2 != 0)

section With

variable {m : Type → Type} [Monad m] (π : KeccakState → m KeccakState)

/-- **The index's commitment** over `π` (`Index::new`'s `opening::commit`): leanPCS's commitment of the table, `m`
variables at rate `1/2`, with its words and tree for the wiring claim's opening. -/
def Index.commitWith (index : Index) : m (Option (Spec.LeanPcs.Prover.Committed ⟨index.vars, Frame.logInvRate⟩)) :=
  Spec.LeanPcs.Prover.commit π ⟨index.vars, Frame.logInvRate⟩ (toWords index.vars index.table)

/-- The index commitment over `π` (`Index::commitment`). -/
def indexCommitmentWith (index : Index) : m (Option Spec.LeanPcs.Commitment) := do
  return (← index.commitWith π).map (·.commitment)

end With

/-- **The index commitment** (`Index::commitment`) over Keccak-f[1600]; `default` if leanPCS has no shape of `m`
variables. -/
def indexCommitment (index : Index) : Spec.LeanPcs.Commitment :=
  (Id.run (indexCommitmentWith Frame.keccakPermutation index)).getD default

/-- **The deployed index**: the membership circuit's at `2^22` rows. A function of `()`: a compiled constant would be
evaluated when every program importing this module starts. -/
def deployedIndex (_ : Unit) : Index := Index.of (membership logRows)

/-- The deployed index commitment's shape: `2^24` words at leanPCS's rate. -/
def indexShape : Spec.LeanPcs.Shape := ⟨logRows + 2, Frame.logInvRate⟩

/-- The deployed index's committed words (`Index::new`'s table): `σ_u`'s then `σ_v`'s coefficients. A function of
`()`: a compiled constant would be evaluated when every program importing this module starts. -/
def indexWords (_ : Unit) : Vector K (2 ^ indexShape.n) := toWords indexShape.n (deployedIndex ()).table

end Spec.Membership

end
