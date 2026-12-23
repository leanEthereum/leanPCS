-- New here: π1-rec4's staged experiment as a game of each honest opening.
module

public import Pi1.Complete.End
public import Pi1.Complete.Opening
public import Membership.Completeness.Costs
public import PcsUse.Cost

/-!
# The staged experiment as a game of each opening

What the honest run needs of its phases (`PhaseFacts`; the phases are transcribed separately and never unfolded
here): the trace has the deployment's shape; the combined claims come in the order `C1`, `C2`, the setup (`order`,
on every path of the writer after `C2`'s commitment); `C2`'s shape is valid; and the calls of the writer before
`C2`'s commitment (`front`), after it (`back`) and of the seed are bounded.

With them, the staged experiment (`expS`) is, on every path, the game with `C1`'s opening (`openingGameD`):
**`expS_eq1`**. So `C1`'s opening is refused with probability at most leanPCS's `completenessBound (Q + C₁)`
(**`Pr_refused0_le`**), `C₁` the setup's commitment, the seed, `F`'s and `C2`'s commitments and the writer's calls.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Security.Pi1
open PcsUse (Always)
open Membership.Completeness (AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw mergeE someOr
  bind_congr_always CostE costE_bind costE_lift costE_pure costE_throw costE_someOr costE_mono)

/-- **What the honest run needs of its phases**, at a deployment's shape. -/
structure PhaseFacts (Cfront Cback Cseed Cc2 : Nat) : Prop where
  /-- The placed trace has the shape it is placed at. -/
  traceShape : ∀ shape program publicInput witness trace,
    traceOf shape program publicInput witness = some trace → trace.shape = shape
  /-- The combined claims are `C1`'s, `C2`'s and the setup's, in this order. -/
  order : ∀ shape seed publicInput trace c1w fw c2 alphas beta c2com ch,
    Always ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch)
      fun r ↦ ∀ order point, r.1 = some (order, point) → order = [.c1, .c2, .setup]
  /-- `C2`'s shape is valid, and its commitment within `Cc2` calls. -/
  c2Valid : ∀ shape ∈ shapes, ∀ trace z alphas beta gamma c2, c2Of trace z alphas beta gamma = some c2 →
    (c2Shape shape c2).Valid ∧ LeanPcs.Zk.Masked.Calls.commitCost (c2Shape shape c2) ≤ Cc2
  /-- The writer's calls before `C2`'s commitment. -/
  frontCost : ∀ shape ∈ shapes, ∀ trace z c1 ch,
    ((front Rpm.queryPermutation shape trace z c1).run ch).QueryCostAtMost Rpm.permutationCallCost Cfront
  /-- The writer's calls after `C2`'s commitment. -/
  backCost : ∀ shape ∈ shapes, ∀ seed publicInput trace c1w fw c2 alphas beta c2com ch,
    ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch).QueryCostAtMost
      Rpm.permutationCallCost Cback
  /-- The seed's calls. -/
  seedCost : ∀ shape ∈ shapes, ∀ programIv publicInput f,
    (seedOf Rpm.queryPermutation shape programIv publicInput f).QueryCostAtMost Rpm.permutationCallCost Cseed

/-! ## The openings, as the staged prover makes them -/

/-- An opening made by `openingWith` is leanPCS's proof at the point cut to the stack's variables. -/
theorem openingWith_bind {m : Type → Type} [Monad m] [LawfulMonad m] (pcs : KeccakState → m KeccakState)
    {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape) (point : List E) {β : Type}
    (k : Option (Bytes × Bytes) → m β) :
    openingWith pcs c point >>= k = LeanPcs.Prover.prove pcs c (pointVector point shape.n) >>= fun o ↦
      k (o.map fun proof ↦ (LeanPcs.claimBytes shape c.commitment (c.claimAt (pointVector point shape.n)), proof)) := by
  unfold openingWith
  rw [bind_assoc]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof <;> simp

/-! ## Lifts in `ExceptT` -/

theorem lift_bind_run {ε α β : Type} (x : Rpm.Comp α) (k : α → ExceptT ε Rpm.Comp β) :
    ((liftM x : ExceptT ε Rpm.Comp α) >>= k).run = x >>= fun a ↦ (k a).run :=
  run_lift_bind x k

/-- A commitment's words are the words committed to. -/
theorem lift_commit_bind {ε β : Type} (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n))
    (k : Option (LeanPcs.Prover.Committed shape) → ExceptT ε Rpm.Comp β) :
    (liftM (LeanPcs.Prover.commit Rpm.queryPermutation shape w) : ExceptT ε Rpm.Comp _) >>= k =
      (liftM (LeanPcs.Prover.commit Rpm.queryPermutation shape w) : ExceptT ε Rpm.Comp _) >>= fun o ↦
        k (o.map fun c ↦ ⟨w, c.commitment, c.tree⟩) := by
  apply ExceptT.ext
  rw [lift_bind_run, lift_bind_run]
  conv_lhs => rw [PcsUse.commit_words]
  rw [bind_map_left]

/-- An opening made by `openingWith`, lifted. -/
theorem lift_openingWith_bind {ε β : Type} {shape : LeanPcs.Shape} (c : LeanPcs.Prover.Committed shape)
    (point : List E) (k : Option (Bytes × Bytes) → ExceptT ε Rpm.Comp β) :
    (liftM (openingWith Rpm.queryPermutation c point) : ExceptT ε Rpm.Comp _) >>= k =
      (liftM (LeanPcs.Prover.prove Rpm.queryPermutation c (pointVector point shape.n)) : ExceptT ε Rpm.Comp _) >>=
        fun o ↦ k (o.map fun proof ↦
          (LeanPcs.claimBytes shape c.commitment (c.claimAt (pointVector point shape.n)), proof)) := by
  apply ExceptT.ext
  rw [lift_bind_run, lift_bind_run, openingWith_bind]

/-- Equal continuations on the values a lifted computation can return. -/
theorem lift_bind_congr_always {ε α β : Type} {x : Rpm.Comp α} {P : α → Prop} (h : Always x P)
    {f g : α → ExceptT ε Rpm.Comp β} (hfg : ∀ a, P a → f a = g a) :
    (liftM x : ExceptT ε Rpm.Comp α) >>= f = (liftM x : ExceptT ε Rpm.Comp α) >>= g := by
  apply ExceptT.ext
  rw [lift_bind_run, lift_bind_run]
  exact bind_congr_always h fun a ha ↦ by rw [hfg a ha]

/-! ## `C1`'s opening -/

/-- What the run fixes before `C1`'s commitment: the setup commitment, the choice, the trace. -/
abbrev B1 : Type := LeanPcs.Commitment × CompletenessChoice × Trace

/-- **Before `C1`'s commitment**: the setup, the choice, the placed trace. -/
def pre1 (deployment : Deployment) (adversary : CompletenessAdversary) : ExceptT IOut Rpm.Comp B1 := do
  let b ← stage0 deployment adversary
  let some trace := traceOf deployment.shape deployment.program b.2.publicInput b.2.witness
    | throw (failOut b.2 .trace)
  pure (b.1, b.2, trace)

/-- `C1`'s shape. -/
abbrev shape1 (x : B1) : LeanPcs.Shape := c1Shape x.2.2.shape

/-- `C1`'s words. -/
abbrev words1 (x : B1) : Vector K (2 ^ (shape1 x).n) := c1Words x.2.2 (qflockOf x.2.2)

/-- What the run computes between `C1`'s commitment and its point. -/
structure Mid1 (shape : Shape) where
  f : LeanPcs.Prover.Committed (setupShape shape)
  c2 : C2Data
  c2c : LeanPcs.Prover.Committed (c2Shape shape c2)
  ch : KeccakChannel
  point : List E

/-- **From `C1`'s commitment to its point.** -/
def mid1 (deployment : Deployment) (x : B1) (c1com : LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (Mid1 deployment.shape × Vector E (shape1 x).n) := do
  let f ← commitS Rpm.queryPermutation (failOut x.2.1) (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape)
  let seed ← (seedOf Rpm.queryPermutation deployment.shape deployment.programIv x.2.1.publicInput f.commitment :
    Rpm.Comp _)
  let r ← ((front Rpm.queryPermutation deployment.shape x.2.2 (qflockOf x.2.2) c1com).run
    (KeccakChannel.writer seed) : Rpm.Comp _)
  let some (c2, alphas, beta) := r.1 | throw (failOut x.2.1 .front)
  let c2c ← commitS Rpm.queryPermutation (failOut x.2.1) (c2Shape deployment.shape c2)
    (c2Vector deployment.shape c2)
  let r' ← ((back Rpm.queryPermutation deployment.shape seed x.2.1.publicInput x.2.2 (words1 x).toArray
    f.words.toArray c2 alphas beta c2c.commitment).run r.2 : Rpm.Comp _)
  let some (_, point) := r'.1 | throw (failOut x.2.1 .back)
  pure (⟨f, c2, c2c, r'.2, point⟩, pointVector point (shape1 x).n)

/-- **After `C1`'s opening, made or not**: `C2`'s and the setup's openings, then the check. -/
def rest1 (deployment : Deployment) (x : B1) (c1 : LeanPcs.Prover.Committed (shape1 x))
    (p : Mid1 deployment.shape × Vector E (shape1 x).n) (o : Option Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let o1 := o.map fun proof ↦ (LeanPcs.claimBytes (shape1 x) c1.commitment (c1.claimAt p.2), proof)
  let o2 ← (openingWith Rpm.queryPermutation p.1.c2c p.1.point : Rpm.Comp _)
  let o3 ← (openingWith Rpm.queryPermutation p.1.f p.1.point : Rpm.Comp _)
  match o1, o2, o3 with
  | some a1, some a2, some a3 => frameS deployment x.1 x.2.1 ⟨p.1.ch.stream.toList, [a1, a2, a3]⟩
  | _, _, _ => throw (failOut x.2.1 (.opening o1.isNone o2.isNone o3.isNone))

/-- **The staged experiment is the game of `C1`'s opening.** -/
theorem expS_eq1 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (adversary : CompletenessAdversary) :
    expS deployment adversary = openingGameD shape1 (pre1 deployment adversary) words1 (mid1 deployment)
      (fun x ↦ failOut x.2.1 .commit) (rest1 deployment) := by
  unfold expS openingGameD pre1 mid1 rest1 proveOf proveAll commitS someOrS someOr
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  rcases ht : traceOf deployment.shape deployment.program b.2.publicInput b.2.witness with _ | trace
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  rw [lift_commit_bind]
  conv_rhs => rw [lift_commit_bind]
  refine bind_congr fun o1 ↦ ?_
  rcases o1 with _ | c1
  · simp only [Option.map_none, throw_bind']
  simp only [Option.map_some, pure_bind, bind_assoc]
  refine bind_congr fun of ↦ ?_
  rcases of with _ | f
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  refine bind_congr fun seed ↦ bind_congr fun r ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  refine bind_congr fun oc ↦ ?_
  rcases oc with _ | c2c
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  refine lift_bind_congr_always (hF.order _ _ _ _ _ _ _ _ _ _ _) fun r hr ↦ ?_
  rcases r with ⟨_ | ⟨order, point⟩, ch'⟩
  · simp only [throw_bind']
  obtain rfl := hr order point rfl
  simp only [pure_bind, bind_assoc]
  rw [lift_openingWith_bind]
  refine bind_congr fun o ↦ bind_congr fun o2 ↦ bind_congr fun o3 ↦ ?_
  rcases o with _ | a1 <;> rcases o2 with _ | a2 <;> rcases o3 with _ | a3 <;>
    simp only [Option.map_none, Option.map_some, throw_bind', pure_bind, Option.isNone_none, Option.isNone_some]

end Pi1.Complete

end
