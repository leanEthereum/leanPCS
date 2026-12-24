module

public import Pi2.Sound.S32

/-!
# π2's algebra holds, from the checks

`Checks fold cells`: what π2's algebra takes of the instances of a fold, at every π1 setup commitment (the model's is
random; the deployed one is `Spec.Pi1.Data.setupReference`): their `Facts` (the circuit's shape and sizes, `σ`'s points
on `V_m` from the setup's words), their structure (fold, rows, positions, three claim hashes, π1's claims all
hashed, the block fold's view block-diagonal), and **the circuit part** (`CircuitSound`): π2's relation with every public term on `W`'s polynomial, at the
public scalars of a 32-byte public input and three 40-byte claim hashes, makes π1's recorded graph accept the public
input and the stream `W`'s positions hold (at `cells`), with three claims of those hashes.

**`algebra_holds`**: `Checks fold cells` gives `Algebra fold cells badSets`: the bad sets' sizes (`Pi2.Sound.Good`),
D8t's chain (`values_satAll`) and S32's (`block_satAll`) to the relation, then the circuit part. `Checks` itself
follows from the check evaluated at the deployed setup commitments (`Pi2.Sound.Checks`: `checks_of`, `checks`; the
circuit part by `Pi2.Sound.CircuitSound`).
-/

@[expose] public section

namespace Pi2.Sound

open Finset Polynomial LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanVM.Protocol.Verifier
open Security.Recursion (StreamCells deployments instanceAt programIv)

/-- **The circuit part** at a deployment and setups: π2's relation with every public term, on `W`'s polynomial at the
public scalars of a public input and three claim hashes, makes π1's recorded graph accept, on the public input and the
stream `W`'s positions hold at `cells`, three claims of those hashes. -/
def CircuitSound (d : Spec.Recursion.Deployment) (st : Security.Recursion.Setup)
    (cells : List Spec.Pi2.StreamCell) : Prop :=
  ∀ (W : WWords (instanceAt d st)) (P : Spec.Bytes) (hashes : List Spec.Bytes),
    P.length = 32 → hashes.length = 3 → (∀ h ∈ hashes, h.length = 40) →
    SatAll (instanceAt d st).circuit (sigmaOf (instanceAt d st)) (statementWords P ++ hashes.flatMap hashLimbs)
      (wPolyOf (instanceAt d st) W) →
    ∃ claims, (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1) P
        (pi1StreamOf cells (positionValues (instanceAt d st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash

/-- **What π2's algebra takes of a fold's instances**, at every setup. -/
structure Checks (fold : Spec.Pi2.Fold) (cells : StreamCells) : Prop where
  facts : ∀ d ∈ deployments fold, ∀ st, Facts (instanceAt d st)
  fold_eq : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).spec.fold = fold
  logRow : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).circuit.logRow = foldLogRow fold
  logN : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).circuit.logN = foldLogN fold
  reads : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).spec.reads = [.hash, .hash, .hash]
  calls : ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).pi1Calls = []
  blockDiag : fold = .block → ∀ d ∈ deployments fold, ∀ st, (instanceAt d st).spec.blockDiagonal = true
  circuit : ∀ d ∈ deployments fold, ∀ st, CircuitSound d st (cells d st.pi1)

/-- **π2's algebra holds**, given the checks. -/
theorem algebra_holds {fold : Spec.Pi2.Fold} {cells : StreamCells} (h : Checks fold cells) :
    Algebra fold cells badSets where
  hFold := h.fold_eq
  hLogRow := h.logRow
  hLogN := h.logN
  hReads := h.reads
  hCalls := h.calls
  card_alpha := card_alpha
  card_gamma := card_gamma
  card_t := card_t
  card_rho := card_rho
  card_x := card_x
  card_rhoBlock := card_rhoBlock
  values := by
    intro hfold d hd st P head a sigmaT rho W Q hP hlen hh40 hsc _ _ hall hW hS hQ h1 h2 h3 h4
    have hsat := values_satAll (instanceAt d st) (h.facts d hd st)
      (by rw [h.logRow d hd st, hfold]; decide) head a sigmaT rho W Q hall hW hS hQ h1 h2 h3 h4
    rw [hsc] at hsat
    exact h.circuit d hd st W P head.hashes hP hlen hh40 hsat
  block := by
    intro hfold d hd st P head c x b rho red W Q hP hlen hh40 hsc _ htail hW hS hQ h1 h2 h3 h4 h5
    have hrow := h.logRow d hd st
    rw [hfold] at hrow
    have hsat := block_satAll (instanceAt d st) (h.facts d hd st) (by rw [hrow]; decide)
      (h.blockDiag hfold d hd st) head c x b rho red W Q htail hW hS hQ h1 h2 h3 h4 h5
    rw [hsc] at hsat
    exact h.circuit d hd st W P head.hashes hP hlen hh40 hsat

end Pi2.Sound

/-- info: 'Pi2.Sound.algebra_holds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.algebra_holds

end
