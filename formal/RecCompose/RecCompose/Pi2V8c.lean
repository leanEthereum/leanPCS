-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8's `κ(t)`: `Pi2Tables8.kappa_eq` from the effective κ's entries.
import RecCompose.Pi2V8
import RecStatement.Lemmas.Kappa8

/-!
# The verifier's `κ(t)` is the model's `κP(t)`

`Pi2Tables8.kappa_eq` (`kappaAt (Fa.core roots) (Fa.kents roots) t = κP.eval t`) follows from the entries' form of the effective
constants (`kappa_eff_entries`: `κP`'s values on `V_m` are the sums of the entries `Fa.kents` at each position, the entries
below `N`: `κ_i` plus the formula constant at `i`, the effective-κ view, `RecStatement.effKents`) by
`RecStatement.kappaAt_eq` (Lagrange interpolation on the Cantor subspace, `Z_V' = 1`).
-/

namespace RecCompose

open RecStatement LeanVM.Parameters Finset

variable {D : RecDeployment}

/-- **`κ(t)` from the entries**: the entries form of the effective constants gives `Pi2Tables8.kappa_eq`'s statement. -/
theorem kappa_eq_of_entries {r : ℕ} {C : Pi2Circuits D} (Fa : Pi2Facts8 D C r) (roots : RecSetupRoots)
    (St : RecPiop.SetupPolys (C.G roots) pi2Omega)
    (hent : ∀ x ∈ Fa.kents roots, x.1 < (C.G roots).N)
    (hsum : ∀ i < (C.G roots).N, St.κP.eval (pi2Omega i) =
      (((Fa.kents roots).filter fun x ↦ x.1 = i).map (·.2)).sum)
    (t : E) (ht : QuotientSecurity.sq^[(C.G roots).logN] t ≠ 0) :
    kappaAt (Fa.core roots) (Fa.kents roots) t = St.κP.eval t := by
  have hS := Fa.spec roots
  exact kappaAt_eq UniComplete.Domain.basisE (by simpa using hS.hn) hS.logN hS.omega St (Fa.kents roots) hent hsum t ht

end RecCompose
