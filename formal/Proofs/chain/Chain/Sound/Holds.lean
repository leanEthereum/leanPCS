module

public import Chain.Sound.Algebra
public import Pi2.Sound.S32

/-!
# π2's algebra on a target holds, from the checks

This file generalizes `Pi2.Sound.Holds` to a target. The checks (`Checks`) give the algebra at `badSets`
(`algebra_holds`).
-/

open LeanPCS

@[expose] public section

namespace Chain.Target

open Finset Polynomial Spec.Pi2 Pi2.Sound
open Pi2 (hashLimbs)
open LeanPCS.Security.Recursion (Setup)

variable (T : Target)

/-- The circuit part at the setups. π2's relation with every public term, on `W`'s polynomial at the public scalars of
a public input and three claim hashes, makes the target's graph accept on the public input and the stream that `W`'s
positions hold at the target's cells, with three claims of those hashes. -/
def CircuitSound (st : Setup) : Prop :=
  ∀ (W : WWords (T.instanceAt st)) (P : Spec.Bytes) (hashes : List Spec.Bytes),
    P.length = 32 → hashes.length = 3 → (∀ h ∈ hashes, h.length = 40) →
    SatAll (T.instanceAt st).circuit (sigmaOf (T.instanceAt st)) (statementWords P ++ hashes.flatMap hashLimbs)
      (wPolyOf (T.instanceAt st) W) →
    ∃ claims, (T.graph st.fixed).run (T.iv st.fixed) P
        (innerStreamOf (T.cellsAt st.fixed) (positionValues (T.instanceAt st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ hashes = claims.map Spec.Frame.claimHash

/-- What π2's algebra takes of the target's instances, at every setup. -/
structure Checks : Prop where
  facts : ∀ st, Facts (T.instanceAt st)
  fold_eq : ∀ st, (T.instanceAt st).spec.fold = T.fold
  logRow : ∀ st, (T.instanceAt st).circuit.logRow = foldLogRow T.fold
  logN : ∀ st, (T.instanceAt st).circuit.logN = foldLogN T.fold
  reads : ∀ st, (T.instanceAt st).spec.reads = [.hash, .hash, .hash]
  calls : ∀ st, (T.instanceAt st).innerCalls = []
  blockDiag : T.fold = .block → ∀ st, (T.instanceAt st).spec.blockDiagonal = true
  circuit : ∀ st, T.CircuitSound st

variable {T} in
/-- The checks give π2's algebra. -/
theorem algebra_holds (h : T.Checks) : T.Algebra badSets where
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
    intro hfold st P head a sigmaT rho W Q hP hlen hh40 hsc _ _ hall hW hS hQ h1 h2 h3 h4
    have hsat := values_satAll (T.instanceAt st) (h.facts st)
      (by rw [h.logRow st, hfold]; decide) head a sigmaT rho W Q hall hW hS hQ h1 h2 h3 h4
    rw [hsc] at hsat
    exact h.circuit st W P head.hashes hP hlen hh40 hsat
  block := by
    intro hfold st P head c x b rho red W Q hP hlen hh40 hsc _ htail hW hS hQ h1 h2 h3 h4 h5
    have hrow := h.logRow st
    rw [hfold] at hrow
    have hsat := block_satAll (T.instanceAt st) (h.facts st) (by rw [hrow]; decide)
      (h.blockDiag hfold st) head c x b rho red W Q htail hW hS hQ h1 h2 h3 h4 h5
    rw [hsc] at hsat
    exact h.circuit st W P head.hashes hP hlen hh40 hsat

end Chain.Target

end
