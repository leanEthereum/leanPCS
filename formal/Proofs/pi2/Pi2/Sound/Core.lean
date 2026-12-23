module

public import Pi2.Sound.Frame

/-!
# π2's soundness off two events

An accepted outcome of the finer traced experiment has a **view** (`Viewed`): the setups, the PIOP's input, π2's
public input, the verifier's chain and reduction, the openings' verdicts. Two events bound π2 failing
(`fails_imp`):

* `PcsBreak`: the frame is accepted with π2's claims declared last, and they do not hold of the words leanPCS's
  extractor reads at `W` and `Q` (and the setup's honest words, `ClaimsHold`);
* `ChainHit bad`: the frame is accepted, the words are extracted, and a challenge of the chain falls in its bad set.

Off both, `Algebra` gives π2's part (`good_of`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt reduceOf statementOf)
open PcsUse (Always)

/-! ## The view of an accepted outcome -/

/-- **What the verifier saw** of an outcome. -/
structure ViewF where
  st : Setup
  input : Bytes
  statement : Bytes
  publicInput : Bytes
  chain : ChainView
  reduced : Reduced
  verdicts : List Bool

/-- The view's stream: the PIOP's input past the claim. -/
def ViewF.stream (v : ViewF) : Bytes := v.input.drop claimBytesLen

/-- **An outcome's view**: its setups, the PIOP's input and the frame's statement, π2's public input, the chain the
verifier ran and its reduction, the statement the contract returned the frame's, and the block's verdict. -/
def Viewed (fold : Fold) (d : Spec.Recursion.Deployment) (o : OutcomeF) (v : ViewF) : Prop :=
  o.setup = some v.st ∧ Spec.Frame.piopInput o.attempt.data = some v.input ∧
    Spec.Frame.statement o.attempt.data = some v.statement ∧
    publicInputOf (v.input.take claimBytesLen) = some v.publicInput ∧
    o.reads = some ⟨some v.chain, some v.reduced, some v.verdicts⟩ ∧
    v.chain.seedMsg = fold.name ++ (instanceAt d v.st).iv ++ v.input.take claimBytesLen ∧
    v.chain.segs = segs v.stream 0 0 (blocksOf fold) ∧
    verifyCore fold (instanceAt d v.st).spec (statementWords v.publicInput) v.stream v.chain.states =
      some v.reduced ∧
    statementOf (instanceAt d v.st) v.reduced = v.statement ∧ blockOk v.statement o.attempt.openings v.verdicts

/-- **The finer reads are the verifier's**: a reduction read comes with the chain it was read off. -/
def ReadsOk (fold : Fold) (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  ∀ st input r R, o.setup = some st → Spec.Frame.piopInput o.attempt.data = some input → o.reads = some r →
    r.reduced = some R → ∃ c P, r.chain = some c ∧ publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
      verifyCore fold (instanceAt d st).spec (statementWords P) (input.drop claimBytesLen) c.states = some R

/-- Every path ends in a value. -/
theorem always_true {α : Type} : ∀ c : Rpm.Comp α, Always c fun _ ↦ True
  | .pure _ => trivial
  | .query _ k => fun r ↦ always_true (k r)

theorem always_reduceF (fold : Fold) (inst : Instance) (input : Bytes) :
    Always (reduceF fold inst input) fun p ↦ ∀ R, p.2 = some R → ∃ c P, p.1 = some c ∧
      publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = fold.name ++ inst.iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
      verifyCore fold inst.spec (statementWords P) (input.drop claimBytesLen) c.states = some R := by
  unfold reduceF
  split
  · exact fun R h ↦ by cases h
  · rename_i P hP
    refine PcsUse.always_bind (always_true _) fun seed _ ↦ PcsUse.always_bind (always_true _) fun sts _ ↦ ?_
    exact fun R h ↦ ⟨_, P, rfl, hP, rfl, rfl, h⟩

theorem always_acceptsF (fold : Fold) (d : Spec.Recursion.Deployment) (st : Setup)
    (attempt : Security.Frame.Attempt) :
    Always (acceptsF fold d st attempt) fun reads ↦ ∀ input r R, Spec.Frame.piopInput attempt.data = some input →
      reads = some r → r.reduced = some R → ∃ c P, r.chain = some c ∧
        publicInputOf (input.take claimBytesLen) = some P ∧
        c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen ∧
        c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
        verifyCore fold (instanceAt d st).spec (statementWords P) (input.drop claimBytesLen) c.states = some R := by
  unfold acceptsF
  split
  · rename_i input statement hin hst
    refine PcsUse.always_bind (always_reduceF fold _ input) fun p hp ↦ ?_
    obtain ⟨chain, r⟩ := p
    have key : ∀ (r' : ReadsF), r'.chain = chain → r'.reduced = r → ∀ input' r'' R,
        Spec.Frame.piopInput attempt.data = some input' → some r' = some r'' → r''.reduced = some R →
        ∃ c P, r''.chain = some c ∧ publicInputOf (input'.take claimBytesLen) = some P ∧
          c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input'.take claimBytesLen ∧
          c.segs = segs (input'.drop claimBytesLen) 0 0 (blocksOf fold) ∧
          verifyCore fold (instanceAt d st).spec (statementWords P) (input'.drop claimBytesLen) c.states =
            some R := by
      intro r' hc hr input' r'' R hin' he hR
      rw [hin] at hin'
      cases hin'
      cases he
      rw [hr] at hR
      obtain ⟨c, P, h1, h2⟩ := hp R hR
      exact ⟨c, P, by rw [hc]; exact h1, h2⟩
    dsimp only
    rcases r with _ | reduced
    · exact key ⟨chain, none, none⟩ rfl rfl
    · dsimp only
      split
      · exact PcsUse.always_bind (always_true _) fun vs _ ↦ key ⟨chain, some reduced, some vs⟩ rfl rfl
      · exact key ⟨chain, some reduced, none⟩ rfl rfl
  · exact fun _ _ _ _ h ↦ by cases h

/-- **The finer reads are the verifier's**, on every path of the finer traced experiment. -/
theorem always_readsOk (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) : Always (experimentF fold d program adversary) (ReadsOk fold d) := by
  unfold experimentF
  refine PcsUse.always_bind (always_true _) fun s _ ↦ ?_
  rcases s with _ | st
  · exact fun _ _ _ _ h ↦ by cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    refine PcsUse.always_bind (always_acceptsF fold d st q.1) fun reads hr ↦ ?_
    intro st' input r R hst hin hreads hR
    cases hst
    exact hr input r R hin hreads hR

/-- **An accepted outcome whose reads are the verifier's has a view.** -/
theorem viewed_of_accepted {fold : Fold} {d : Spec.Recursion.Deployment} {o : OutcomeF}
    (hacc : o.coarse.accepted d = true) (hok : ReadsOk fold d o) : ∃ v, Viewed fold d o v := by
  unfold OutcomeF.coarse TraceOutcome.accepted at hacc
  rcases hs : o.setup with _ | st
  · rw [hs] at hacc; cases hacc
  rw [hs] at hacc
  dsimp only at hacc
  rcases hr : o.reads with _ | r
  · rw [hr] at hacc; cases hacc
  rw [hr] at hacc
  rcases hR : r.reduced with _ | R
  · simp [ReadsF.coarse, hR, verdict] at hacc
  rcases hv : r.verdicts with _ | vs
  · simp [ReadsF.coarse, hR, hv, verdict] at hacc
  simp only [Option.map_some, ReadsF.coarse, hR, hv, verdict] at hacc
  rcases hin : Spec.Frame.piopInput o.attempt.data with _ | input
  · rw [hin] at hacc; cases hacc
  rcases hst : Spec.Frame.statement o.attempt.data with _ | statement
  · rw [hin, hst] at hacc; cases hacc
  rw [hin, hst] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨c, P, hc, hP, hseed, hsegs, hcore⟩ := hok st input r R hs hin hr hR
  refine ⟨⟨st, input, statement, P, c, R, vs⟩, hs, hin, hst, hP, ?_, hseed, hsegs, hcore, hacc.1, hacc.2⟩
  rw [hr]
  obtain ⟨chain, reduced, verdicts⟩ := r
  simp only at hc hR hv
  rw [hc, hR, hv]

end Pi2.Sound

end
