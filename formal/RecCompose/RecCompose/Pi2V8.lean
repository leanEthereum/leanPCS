-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md. π2v8 (`docs/night/rgas2.md`) on the recursion's composition:
-- `Pi2V7.lean`'s for the transcript without the setup constant.
import RecCompose.Pi2V7
import RecPiop.Rounds8
import RecStatement.Security8

/-!
# π2v8 in the recursion: the bound, the layers, π2's extraction

π2v8 is π2v7 minus the setup constant: the stream carries the `2^r` fold values and `σ(t)` (no `κ(t)`), the verifier computes
`κ(t)` (`RecStatement.kappaAt` from `κ`'s nonzero entries `kents`: the effective constants), the setup commits `σ` alone and its
claim is `σ' = σ(t)` at `t`'s digits. The soundness argument and the bound are π2v7's (`pi2Bound7`: the same rounds' errors, the
setup's `ρ` round gone). **Proved here**: the chain `pi2K8` and the layer's statement `Pi2FsLayer8`, the facts/tables/acceptance
for π2v8, π2's PIOP (`RecPiop.piop8`) at the setup's circuit and its last state from the verifier's arithmetic (`pi2Piop8_post`,
from `RecStatement.checks_claims_iff_post28`), `pi2Extraction8_of_layers`. **Inputs**: as for π2v7.
-/

set_option linter.unusedSectionVars false

namespace RecCompose

attribute [local instance high] LeanVM.Protocol.instSampleableTypeE

open RecStatement LeanVM.Parameters LeanVM.Protocol LeanVM.Protocol.KeccakHash Finset
open OracleComp OracleSpec Common
open scoped ENNReal

/-- **π2v8's rounds as a chain**: `pi2K` with `RecPiop.pi2Rounds8 r`. -/
def pi2K8 (r : ℕ) : Compose.ChainSpec E Pi2St := { pi2K with rounds := RecPiop.pi2Rounds8 r }

/-- **The Fiat–Shamir layer and the openings for π2v8** (an input at the abstract experiment; `Pi2FsLayer7`'s at π2v8's rounds). -/
def Pi2FsLayer8 (r : ℕ) (X : Pi2Exp) (acc8 : Acc7) : Prop :=
  ∀ (R : RecSetupRoots → Compose.Piop (pi2K8 r) Stk) (e : ℝ≥0∞),
    (∀ roots, ∀ j < 3, (pi2Fac j : ℝ≥0∞) * (R roots).err j ≤ e) →
    ∀ (P : RecSetupRoots → Pi2St → Stk → Prop),
      (∀ roots s c m, (R roots).pre s [] (some c, m) → P roots s c) →
      (∀ roots (s : Pi2St) (cW cQ : Stk) (ow oq c₀ c₁ vals c₂ : List E), acc8 roots s cW cQ ow oq c₀ c₁ vals c₂ →
        (R roots).post s [((some cW, ow), c₀), ((some cQ, oq), c₁)] (none, vals) c₂) →
      ∀ (A : X.Adv) (Q : ℕ), X.cost A Q →
        Pr{let z ← X.run A}[X.acc z = true ∧ ¬ ∃ w ∈ X.cands z, P (X.rts z) (X.stmt z) w] ≤ pi2BoundE e Q

variable {D : RecDeployment}

/-- **The circuit's facts for π2v8**: `Pi2Facts7`'s and `κ`'s nonzero entries (the verifier's `κ(t)`; the effective constants). -/
structure Pi2Facts8 (D : RecDeployment) (C : Pi2Circuits D) (r : ℕ) extends Pi2Facts7 D C r where
  kents : RecSetupRoots → List (ℕ × E)

/-- **The verifier's acceptance with true claims, concretely** (π2v8): the run's inputs are the transcript's (`α, γ`; `t`; the
`2^r` fold values and `σ'`; `ρ`), the one product `all` of `run8` is nonzero and the PCS claims hold of the candidates. -/
def Pi2Acc8 {r : ℕ} {C : Pi2Circuits D} (Fa : Pi2Facts8 D C r)
    (hold : RecSetupRoots → Inputs E → Stk → Stk → Prop) : Acc7 :=
  fun roots s cW cQ _ _ c₀ c₁ vals c₂ ↦ ∃ inp : Inputs E, inp.scalars = s.2 ∧ c₀ = [inp.α, inp.γ] ∧ c₁ = [inp.t] ∧
    vals = inp.a ++ [inp.s] ∧ c₂ = [inp.ρ] ∧ inp.a.length = 2 ^ r ∧
    ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).all ≠ 0 ∧ hold roots inp cW cQ

/-- **The tables' layer for π2v8**: the model (`Model7`: `κ` the effective constants), the claims as the model's values (`Q`'s
value the slots' combination at `(z_0, z_1)`, the setup's `σ' = σ(t)`, `W`'s true fold), and that the verifier's `κ(t)` is the
model's. -/
structure Pi2Tables8 (D : RecDeployment) (C : Pi2Circuits D) {r : ℕ} (Fa : Pi2Facts8 D C r)
    (hold : RecSetupRoots → Inputs E → Stk → Stk → Prop) where
  model : ∀ roots, RecPiop.Model7 (C.G roots) pi2Omega Stk
  witness_eval : ∀ roots (c : Stk), ∀ i < (C.G roots).N,
    ((model roots).wP c).eval (pi2Omega i) = ofK (witnessOfStk D roots c i)
  kappa_eq : ∀ roots (t : E), kappaAt (Fa.core roots) (Fa.kents roots) t = (model roots).setup.κP.eval t
  claims : ∀ roots (cW cQ : Stk) (inp : Inputs E),
    ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).all ≠ 0 → hold roots inp cW cQ →
      ∃ q0t q1t : E,
        ((model roots).qP cQ).eval inp.t = q0t + QuotientSecurity.sq^[(C.G roots).logN] inp.t * q1t ∧
        ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).value = (Fa.core roots).scale *
          (inp.t * ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).wm⁻¹) *
          ((1 + ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z0) *
              (1 + ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z1) *
              ((model roots).hP cQ).eval inp.t +
            ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z0 *
              (1 + ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z1) * q0t +
            (1 + ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z0) *
              ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z1 * q1t +
            ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z0 *
              ((Fa.core roots).run8 (Fa.terms roots) (Fa.kents roots) inp).z1 *
              ((model roots).gP cQ).eval inp.t) ∧
        inp.s = (model roots).setup.σP.eval inp.t ∧
        ((Fa.core roots).run inp).fold =
          RecPiop.foldAt (C.G roots).logW ((model roots).fold cW inp.t) inp.ρ

/-- **π2v8's public scalars** (`pi2Scalars7` for π2v8's run). -/
noncomputable def pi2Scalars8 (D : RecDeployment) (roots : RecSetupRoots) (input : Vector UInt8 32) (proof : RecProof) :
    List E :=
  match (run8 (Spec8.of (D.circuitAt roots.pi1)) [] input.toList (frameOf proof.pi1Claims) proof.stream).result with
  | .ok r => r.scalars
  | .error _ => []

/-- π2v8's statement of an outcome. -/
noncomputable def pi2StmtOf8 (D : RecDeployment) (z : RecOutcome2) : Pi2St := (inp z, pi2Scalars8 D (rts z) (inp z) (prf z))

/-- **The concrete experiment of π2v8** as `Pi2Exp`. -/
noncomputable def pi2Exp8 (D : RecDeployment) : Pi2Exp where
  Adv := RecAdversary
  Z := RecOutcome2
  cost A Q := ∀ roots, QueryCostAtMost (A roots) permutationCallCost Q
  run := recSoundnessExperiment8 D
  acc z := acc z
  cands z := (outcomeCandidates D z).map stkOf
  stmt := pi2StmtOf8 D
  rts z := rts z

end RecCompose
