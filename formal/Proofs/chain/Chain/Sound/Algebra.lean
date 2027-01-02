module

public import Chain.Target
public import Pi2.Sound.Algebra

/-!
# What the algebra gives the games of π2's soundness on a target

This file generalizes `Pi2.Sound.Algebra` to a target. At challenges outside the bad sets, where π2's verifier's
reduction accepts and π2's claims hold, the target's graph runs on the stream that `W` holds at the target's cells.
-/

@[expose] public section

namespace Chain.Target

open Spec LeanVM.Protocol.Verifier LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization Spec.Pi2 Pi2.Piop Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM (bytecodeWords)
open Pi2 (hashLimbs)

variable (T : Target)

open Classical in
/-- The algebra of π2's soundness on the target, for the bad sets `bad`. -/
structure Algebra (bad : BadSets) : Prop where
  /-- The instances have the fold's shape, its rows and positions, three claim hashes, and no `innerCalls`. -/
  hFold : ∀ st, (T.instanceAt st).spec.fold = T.fold
  hLogRow : ∀ st, (T.instanceAt st).circuit.logRow = foldLogRow T.fold
  hLogN : ∀ st, (T.instanceAt st).circuit.logN = foldLogN T.fold
  hReads : ∀ st, (T.instanceAt st).spec.reads = [.hash, .hash, .hash]
  hCalls : ∀ st, (T.instanceAt st).innerCalls = []
  /-- The bad sets have these sizes. -/
  card_alpha : ∀ inst scalars W, (Finset.univ.filter (bad.alpha inst scalars W)).card ≤ 2 ^ 26
  card_gamma : ∀ inst scalars W α, (Finset.univ.filter (bad.gamma inst scalars W α)).card ≤ 2 ^ 26
  card_t : ∀ inst scalars W α γ Q, (Finset.univ.filter (bad.t inst scalars W α γ Q)).card ≤ 2 ^ 26 + 1
  card_rho : ∀ inst scalars W α γ Q t a σt,
    (Finset.univ.filter (bad.rho inst scalars W α γ Q t a σt)).card ≤ 2 ^ 10
  card_x : ∀ inst scalars W α γ Q t c, (Finset.univ.filter (bad.x inst scalars W α γ Q t c)).card ≤ 2 ^ 10
  card_rhoBlock : ∀ inst scalars W α γ Q t c x b,
    (Finset.univ.filter (bad.rhoBlock inst scalars W α γ Q t c x b)).card ≤ 2 ^ 10
  /-- With the fold values, a reduction that accepts at good challenges with π2's claims holding gives π2's part. -/
  values : T.fold = .values → ∀ (st : Security.Recursion.Setup) (P : Bytes) (head : Head)
    (a : Array E) (sigmaT rho : E) (W : WWords (T.instanceAt st)) (Q : QWords (T.instanceAt st)),
    P.length = 32 → head.hashes.length = 3 → (∀ h ∈ head.hashes, h.length = 40) →
    head.scalars = statementWords P ++ head.hashes.flatMap hashLimbs → head.publicRoots = [] →
    a.size = 2 ^ foldLogRow T.fold →
    valuesAll (T.instanceAt st).spec head a sigmaT ≠ 0 →
    Holds W (valuesReduced (T.instanceAt st).spec head a sigmaT rho).witness →
    Holds (setupWords (T.instanceAt st).circuit) (valuesReduced (T.instanceAt st).spec head a sigmaT rho).setup →
    Holds Q (valuesReduced (T.instanceAt st).spec head a sigmaT rho).quotient →
    ¬ bad.alpha (T.instanceAt st) head.scalars W head.alpha →
    ¬ bad.gamma (T.instanceAt st) head.scalars W head.alpha head.gamma →
    ¬ bad.t (T.instanceAt st) head.scalars W head.alpha head.gamma Q head.t →
    ¬ bad.rho (T.instanceAt st) head.scalars W head.alpha head.gamma Q head.t a sigmaT rho →
    ∃ claims, (T.graph st.fixed).run (T.iv st.fixed) P
        (innerStreamOf (T.cellsAt st.fixed) (positionValues (T.instanceAt st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ head.hashes = claims.map Spec.Frame.claimHash
  /-- With the block fold, a reduction that accepts at good challenges with π2's claims holding gives π2's part. -/
  block : T.fold = .block → ∀ (st : Security.Recursion.Setup) (P : Bytes) (head : Head)
    (c : List E) (x : E) (b : Array E) (rho : E) (red : Reduced) (W : WWords (T.instanceAt st))
    (Q : QWords (T.instanceAt st)),
    P.length = 32 → head.hashes.length = 3 → (∀ h ∈ head.hashes, h.length = 40) →
    head.scalars = statementWords P ++ head.hashes.flatMap hashLimbs → head.publicRoots = [] →
    blockTail (T.instanceAt st).spec head c x b rho = some red →
    Holds W red.witness → Holds (setupWords (T.instanceAt st).circuit) red.setup → Holds Q red.quotient →
    ¬ bad.alpha (T.instanceAt st) head.scalars W head.alpha →
    ¬ bad.gamma (T.instanceAt st) head.scalars W head.alpha head.gamma →
    ¬ bad.t (T.instanceAt st) head.scalars W head.alpha head.gamma Q head.t →
    ¬ bad.x (T.instanceAt st) head.scalars W head.alpha head.gamma Q head.t c x →
    ¬ bad.rhoBlock (T.instanceAt st) head.scalars W head.alpha head.gamma Q head.t c x b rho →
    ∃ claims, (T.graph st.fixed).run (T.iv st.fixed) P
        (innerStreamOf (T.cellsAt st.fixed) (positionValues (T.instanceAt st).circuit.logN W.toList)) = some claims ∧
      claims.length = 3 ∧ head.hashes = claims.map Spec.Frame.claimHash

end Chain.Target

end
