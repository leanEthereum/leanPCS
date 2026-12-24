-- New here: the hybrids of membership's zero knowledge for several proofs, and the distinguisher cut at a request.
module

public import Membership.Zk.Compose.End.Pre

/-!
# Several proofs: the hybrids and the cut

A distinguisher of several proofs (`Security.Membership.MultiDistinguisher`) interleaves queries of the model with
requests for proofs. In the two-oracle random-oracle model, with an honest prover `honestE` as an environment's
computation (the deployed prover, its tree hash a call of `H`):

* `hyb honestE j D n`: `D` with its requests in scope (`InScope`) counted from `n`, those numbered below `j` answered
  by the simulator's proof (`fakeProof`), the others by `honestE`; a request out of scope answered `none`.
  **`hyb_rest`**: from `j` on, it is `D` with every request honest (`restE`); **`hyb_ideal`**: below `j` requests
  in all, it is `D` with every request simulated (`idealL`, the simulator's ideal world).
* `cut honestE j D n`: `D` up to its request in scope numbered `j`, as an environment's first phase in scope
  (`GoodStart`): the requests before it simulated (`toE fakeProof`), that request's statement and witness, and `D`'s
  continuation with every later request honest; if `D` stops first, its verdict as a constant decision.
  **`cut_honest`**, **`cut_fake`**: hybrid `j` is the cut, then the honest proof, then the decision; hybrid `j + 1`
  the cut, then the simulator's proof, then the decision (`idealWith`), both as the game's output from every state.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open Security.Membership (MultiQuery MultiDistinguisher)
open Membership.Zk.W (wZkLayout)

attribute [local instance] wZkLayout

/-- **A request in scope**: a witness in the relation, a well-formed statement. -/
def InScope (statement : Statement) (witness : Witness) : Prop :=
  Relation statement witness ∧ Security.Membership.WellFormed statement

open Classical in
/-- **The ideal world's answers as the game's**: a query of the model asked, a request in scope answered by the
simulator's proof, another by `none`. -/
noncomputable def idealL : (q : MultiQuery) → OracleComp LSpec q.Answer
  | .model q => askL q
  | .prove statement witness => if InScope statement witness then fakeProof statement else pure none

section Honest

variable (honestE : Statement → Witness → OracleComp ESpec (Option Proof))

open Classical in
/-- **The honest answers as an environment's**: a query of the model asked, a request in scope answered by
`honestE`, another by `none`. -/
noncomputable def answerE : (q : MultiQuery) → OracleComp ESpec q.Answer
  | .model q => askEnv q
  | .prove statement witness => if InScope statement witness then honestE statement witness else pure none

/-- **`D` with every request honest**, as an environment's computation. -/
noncomputable def restE (D : MultiDistinguisher) : OracleComp ESpec Bool := D.interp (answerE honestE)

open Classical in
/-- **Hybrid `j`**: `D` with its requests in scope counted from `n`, those numbered below `j` simulated, the others
honest. -/
noncomputable def hyb (j : Nat) : MultiDistinguisher → Nat → OracleComp LSpec Bool
  | .pure b, _ => pure b
  | .query (.model q) k, n => askL q >>= fun r ↦ hyb j (k r) n
  | .query (.prove statement witness) k, n =>
    if InScope statement witness then
      (if n < j then fakeProof statement else embedE (honestE statement witness)) >>= fun p ↦ hyb j (k p) (n + 1)
    else hyb j (k none) n

open Classical in
/-- **`D` cut at its request in scope numbered `j`** (counted from `n`), as a first phase in scope: the earlier
requests simulated, that request's pair and `D`'s continuation with every later request honest; `D`'s verdict as a
constant decision if it stops first. -/
noncomputable def cut (j : Nat) : MultiDistinguisher → Nat → OracleComp ESpec GoodStart
  | .pure b, _ => pure ⟨(default, default, fun _ ↦ pure b), Or.inr ⟨b, fun _ ↦ rfl⟩⟩
  | .query (.model q) k, n => askEnv q >>= fun r ↦ cut j (k r) n
  | .query (.prove statement witness) k, n =>
    if h : InScope statement witness then
      if n < j then toE (fakeProof statement) >>= fun p ↦ cut j (k p) (n + 1)
      else pure ⟨(statement, witness, fun p ↦ restE honestE (k p)), Or.inl h⟩
    else cut j (k none) n

/-! ## Unfolding -/

/-- `embedE` of the environment's query is the game's query. -/
theorem embedE_askEnv (q : Rpm.Query) : embedE (askEnv q) = askL q := by
  rcases q with n | x | y <;> simp [embedE, askEnv, askE, askL]

theorem interp_query {m : Type → Type} [Monad m] (answer : (q : MultiQuery) → m q.Answer)
    (q : MultiQuery) (k : q.Answer → MultiDistinguisher) :
    Rpm.Free.interp answer (Rpm.Free.query q k : MultiDistinguisher) =
      answer q >>= fun r ↦ Rpm.Free.interp answer (k r) := rfl

/-- **From `j` on, every request is honest.** -/
theorem hyb_rest (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), j ≤ n →
    hyb honestE j D n = embedE (restE honestE D)
  | .pure b, n, _ => by simp only [hyb, restE, Rpm.Free.interp, embedE_pure]
  | .query (.model q) k, n, hn => by
    simp only [hyb, restE, interp_query, answerE, embedE_bind, embedE_askEnv]
    exact bind_congr fun r ↦ hyb_rest j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    have hj : ¬ n < j := by omega
    by_cases h : InScope statement witness
    · simp only [hyb, restE, interp_query, answerE, h, hj, ↓reduceIte, embedE_bind]
      exact bind_congr fun p ↦ hyb_rest j (k p) (n + 1) (by omega)
    · simp only [hyb, restE, interp_query, answerE, h, ↓reduceIte, pure_bind]
      exact hyb_rest j (k none) n hn

/-- **Below `j` requests in all, every request is simulated**: hybrid `j` is `D` with the ideal world's answers. -/
theorem hyb_ideal (j : Nat) : ∀ (D : MultiDistinguisher) (n r : Nat),
    D.QueryCostAtMost MultiQuery.proofCost r → n + r ≤ j → hyb honestE j D n = D.interp idealL
  | .pure b, _, _, _, _ => rfl
  | .query (.model q) k, n, r, hD, hr => by
    simp only [hyb, interp_query, idealL]
    exact bind_congr fun u ↦ hyb_ideal j (k u) n _ (hD.2 u) (by simp only [MultiQuery.proofCost]; omega)
  | .query (.prove statement witness) k, n, r, hD, hr => by
    classical
    have h1 : 1 ≤ r := hD.1
    have hj : n < j := by omega
    by_cases h : InScope statement witness
    · simp only [hyb, interp_query, idealL, h, hj, ↓reduceIte]
      exact bind_congr fun p ↦ hyb_ideal j (k p) (n + 1) _ (hD.2 p) (by simp only [MultiQuery.proofCost]; omega)
    · simp only [hyb, interp_query, idealL, h, ↓reduceIte, pure_bind]
      exact hyb_ideal j (k none) n _ (hD.2 none) (by simp only [MultiQuery.proofCost]; omega)

/-! ## The cut -/

theorem REq.symm {α : Type} {X Y : OracleComp LSpec α} (h : REq X Y) : REq Y X := fun σ c ↦
  relTriple_post_mono (relTriple_symm (h σ c)) fun _ _ e ↦ e.symm

/-- A computation, then a constant, outputs as the constant. -/
theorem OEq.then_const {α : Type} (X : OracleComp LSpec α) (b : Bool) :
    OEq (X >>= fun _ ↦ pure b) (pure b) := fun σ c ↦ by
  rw [runR_bind, runR_pure, show (pure ((b, σ), c) : ProbComp ((Bool × RomSim) × RomCache)) =
    (pure () : ProbComp Unit) >>= fun _ ↦ pure ((b, σ), c) from (pure_bind _ _).symm]
  refine relTriple_bind (R := fun _ _ ↦ True) (relTriple_true _ _) fun z _ _ ↦ ?_
  rw [runR_pure]
  exact relTriple_pure_pure rfl

/-- **Hybrid `j` is the cut at `j`, then the honest proof, then the decision.** -/
theorem cut_honest (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), n ≤ j →
    OEq (hyb honestE j D n) (embedE (cut honestE j D n) >>= fun s ↦
      embedE (honestE s.1.1 s.1.2.1) >>= fun p ↦ embedE (s.1.2.2 p))
  | .pure b, n, _ => by
    simp only [hyb, cut]
    exact OEq.symm (OEq.then_const _ b)
  | .query (.model q) k, n, hn => by
    simp only [hyb, cut]
    rw [embedE_bind, embedE_askEnv, bind_assoc]
    exact OEq.bind (REq.refl _) fun r ↦ cut_honest j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [hyb, cut, h, hj, ↓reduceIte, ↓reduceDIte]
        rw [embedE_bind, bind_assoc]
        exact OEq.bind (REq.symm (REq.toE _)) fun p ↦ cut_honest j (k p) (n + 1) (by omega)
      · simp only [hyb, cut, h, hj, ↓reduceIte, ↓reduceDIte]
        refine OEq.bind (REq.refl _) fun p ↦ ?_
        rw [hyb_rest honestE j (k p) (n + 1) (by omega)]
        exact OEq.refl _
    · simp only [hyb, cut, h, ↓reduceIte, ↓reduceDIte]
      exact cut_honest j (k none) n hn

/-- **Hybrid `j + 1` is the cut at `j`, then the simulator's proof, then the decision.** -/
theorem cut_fake (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat), n ≤ j →
    OEq (hyb honestE (j + 1) D n) (embedE (cut honestE j D n) >>= fun s ↦
      fakeProof s.1.1 >>= fun p ↦ embedE (s.1.2.2 p))
  | .pure b, n, _ => by
    simp only [hyb, cut]
    exact OEq.symm (OEq.then_const _ b)
  | .query (.model q) k, n, hn => by
    simp only [hyb, cut]
    rw [embedE_bind, embedE_askEnv, bind_assoc]
    exact OEq.bind (REq.refl _) fun r ↦ cut_fake j (k r) n hn
  | .query (.prove statement witness) k, n, hn => by
    classical
    have hj1 : n < j + 1 := by omega
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [hyb, cut, h, hj, hj1, ↓reduceIte, ↓reduceDIte]
        rw [embedE_bind, bind_assoc]
        exact OEq.bind (REq.symm (REq.toE _)) fun p ↦ cut_fake j (k p) (n + 1) (by omega)
      · simp only [hyb, cut, h, hj, hj1, ↓reduceIte, ↓reduceDIte]
        refine OEq.bind (REq.refl _) fun p ↦ ?_
        rw [hyb_rest honestE (j + 1) (k p) (n + 1) (by omega)]
        exact OEq.refl _
    · simp only [hyb, cut, h, ↓reduceIte, ↓reduceDIte]
      exact cut_fake j (k none) n hn

/-- A cut's statements are in scope or the default one: of at most `2^80` bytes. -/
theorem cut_bounded (j : Nat) : ∀ (D : MultiDistinguisher) (n : Nat),
    ∀ s ∈ support (cut honestE j D n), s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80
  | .pure b, n, s, hs => by
    simp only [cut, support_pure, Set.mem_singleton_iff] at hs
    subst hs
    show (default : Statement).resolvedClaim.bytes.length ≤ 2 ^ 80
    decide
  | .query (.model q) k, n, s, hs => by
    simp only [cut, support_bind, Set.mem_iUnion] at hs
    obtain ⟨r, -, hs⟩ := hs
    exact cut_bounded j (k r) n s hs
  | .query (.prove statement witness) k, n, s, hs => by
    classical
    by_cases h : InScope statement witness
    · by_cases hj : n < j
      · simp only [cut, h, hj, ↓reduceIte, ↓reduceDIte, support_bind, Set.mem_iUnion] at hs
        obtain ⟨p, -, hs⟩ := hs
        exact cut_bounded j (k p) (n + 1) s hs
      · simp only [cut, h, hj, ↓reduceIte, ↓reduceDIte, support_pure, Set.mem_singleton_iff] at hs
        subst hs
        exact claimBounded _ _ h.1 h.2
    · simp only [cut, h, ↓reduceDIte] at hs
      exact cut_bounded j (k none) n s hs

end Honest

/-- info: 'Membership.Zk.Compose.Multi.cut_honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_honest

/-- info: 'Membership.Zk.Compose.Multi.cut_fake' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_fake

/-- info: 'Membership.Zk.Compose.Multi.hyb_ideal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hyb_ideal

end Membership.Zk.Compose.Multi

end
