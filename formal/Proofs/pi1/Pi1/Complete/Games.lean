-- New here: π1-rec4's staged experiment as a game of each honest opening.
module

public import Pi1.Complete.End
public import Pi1.Complete.Opening
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Chain
public import PcsUse.Honest
public import PcsUse.Cost
public import Pi1.Sound.Link.Cost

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

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse (Always)
open PcsUse.Honest (AlwaysE alwaysE_bind alwaysE_lift alwaysE_pure alwaysE_throw mergeE someOr
  bind_congr_always CostE costE_bind costE_lift costE_pure costE_throw costE_someOr costE_mono costE_bind_always
  alwaysOk_lift AlwaysOk alwaysOk_bind alwaysOk_true alwaysOk_pure alwaysOk_throw always_and)

/-- **The placed trace is in scope**: the shape's sizes and heights, a public input of 32 bytes. -/
def TraceIn (shape : Shape) (publicInput : Bytes) (trace : Trace) : Prop :=
  trace.shape.logMemory = shape.logMemory ∧ trace.shape.logBytecode = shape.logBytecode ∧
    trace.shape.heights = shape.heights ∧ publicInput.length = 32

/-- **What the honest run needs of its phases**, at a deployment's shape. -/
structure PhaseFacts (Cfront Cback Cseed Cc2 : Nat) : Prop where
  /-- `C1`'s shape at the placed trace is the shape's (the trace keeps the shape's sizes and heights). -/
  traceShape : ∀ shape program publicInput witness trace,
    traceOf shape program publicInput witness = some trace → c1Shape trace.shape = c1Shape shape
  /-- The placed trace is in scope. -/
  traceIn : ∀ shape program publicInput witness trace,
    traceOf shape program publicInput witness = some trace → TraceIn shape publicInput trace
  /-- The combined claims are `C1`'s, `C2`'s and the setup's, in this order. -/
  order : ∀ shape seed publicInput trace c1w fw c2 alphas beta c2com ch,
    Always ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch)
      fun r ↦ ∀ order point, r.1 = some (order, point) → order = [.c1, .c2, .setup]
  /-- `C2`'s shape, as the writer before its commitment leaves it, is valid, and its commitment and opening within
  `Cc2` calls. -/
  c2Valid : ∀ shape ∈ shapes, ∀ program publicInput trace z c1 ch, TraceIn shape publicInput trace →
    Always ((front Rpm.queryPermutation shape program trace z c1).run ch) fun r ↦ ∀ c2 alphas beta,
      r.1 = some (c2, alphas, beta) →
        (c2Shape shape c2).Valid ∧ LeanPcs.Zk.Masked.Calls.commitCost (c2Shape shape c2) ≤ Cc2 ∧
          LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries (c2Shape shape c2) ≤ Cc2
  /-- The writer's calls before `C2`'s commitment, from a seed of 32 bytes. -/
  frontCost : ∀ shape ∈ shapes, ∀ program publicInput trace z c1 (seed : Bytes), TraceIn shape publicInput trace →
    seed.length = 32 →
    ((front Rpm.queryPermutation shape program trace z c1).run (KeccakChannel.writer seed)).QueryCostAtMost
      Rpm.permutationCallCost Cfront
  /-- The writer before `C2`'s commitment leaves a digest as the state and at most `2^12` bytes not absorbed. -/
  frontPost : ∀ shape ∈ shapes, ∀ program publicInput trace z c1 (seed : Bytes), TraceIn shape publicInput trace →
    seed.length = 32 →
    Always ((front Rpm.queryPermutation shape program trace z c1).run (KeccakChannel.writer seed))
      fun r ↦ r.2.state.length = 32 ∧ r.2.cursor - r.2.absorbed ≤ 2 ^ 12
  /-- The writer's calls after `C2`'s commitment, from such a channel and a seed of 32 bytes. -/
  backCost : ∀ shape ∈ shapes, ∀ (seed : Bytes) publicInput trace c1w fw c2 alphas beta c2com (ch : KeccakChannel),
    seed.length = 32 → ch.state.length = 32 → ch.cursor - ch.absorbed ≤ 2 ^ 12 →
    ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch).QueryCostAtMost
      Rpm.permutationCallCost Cback
  /-- The seed's calls, at a program IV and a public input of 32 bytes. -/
  seedCost : ∀ shape ∈ shapes, ∀ (programIv publicInput : Bytes) f, programIv.length = 32 →
    publicInput.length = 32 →
    (seedOf Rpm.queryPermutation shape programIv publicInput f).QueryCostAtMost Rpm.permutationCallCost Cseed

/-- **The seed is a digest.** -/
theorem seedOf_length (shape : Shape) (programIv publicInput : Bytes) (f : LeanPcs.Commitment) :
    Always (seedOf Rpm.queryPermutation shape programIv publicInput f) fun seed ↦ seed.length = 32 := by
  unfold seedOf seedWith
  exact PcsUse.always_bind (Pi1.Sound.always_true _) fun _ _ ↦ Pi1.Sound.Link.length_keccak256With _

theorem programIv_length (deployment : Deployment) : deployment.programIv.length = 32 := rfl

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
  let r ← ((front Rpm.queryPermutation deployment.shape deployment.program x.2.2 (qflockOf x.2.2) c1com).run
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

/-! ## Calls -/

open LeanPcs.Zk.Masked.Calls (commitCost openCost)

/-- The setup's commitment's calls. -/
theorem setup_cost (deployment : Deployment) :
    (setup deployment).QueryCostAtMost Rpm.permutationCallCost (commitCost (setupShape deployment.shape)) := by
  unfold setup Security.Frame.honestCommitment
  refine PcsUse.queryCostAtMost_recorded ?_
  rw [map_eq_bind_pure_comp, ← Nat.add_zero (commitCost _)]
  exact PcsUse.Chain.cost_bind (PcsUse.commit_cost' _ _) fun _ ↦ trivial

theorem stage0_cost (deployment : Deployment) {adversary : CompletenessAdversary} {Q : Nat}
    (hQ : Within adversary Q) :
    CostE (stage0 deployment adversary) (commitCost (setupShape deployment.shape) + Q) := by
  unfold stage0
  refine costE_bind (costE_lift (setup_cost deployment)) fun p ↦ ?_
  obtain ⟨c, l⟩ := p
  rcases c with _ | c
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_throw _ _
  · rw [← Nat.add_zero Q]
    exact costE_bind (costE_lift (hQ _)) fun _ ↦ costE_pure _ _

/-- `pre1` costs at most the setup's `commitCost` plus `Q`. -/
theorem pre1_cost (deployment : Deployment) {adversary : CompletenessAdversary} {Q : Nat}
    (hQ : Within adversary Q) :
    CostE (pre1 deployment adversary) (commitCost (setupShape deployment.shape) + Q) := by
  unfold pre1
  rw [← Nat.add_zero (commitCost _ + Q)]
  refine costE_bind (stage0_cost deployment hQ) fun b ↦ ?_
  split
  · exact costE_pure _ _
  · exact costE_throw _ _

/-- `commitS` costs at most `commitCost shape`. -/
theorem commitS_cost {ε : Type} (err : Fail → ε) (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    CostE (commitS Rpm.queryPermutation err shape w) (commitCost shape) :=
  costE_someOr (PcsUse.commit_cost' shape w) _

/-- `mid1`'s cost is the setup commitment's plus the phases'. -/
theorem mid1_cost {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (x : B1) (hx : TraceIn deployment.shape x.2.1.publicInput x.2.2)
    (c1com : LeanPcs.Commitment) :
    CostE (mid1 deployment x c1com) (commitCost (setupShape deployment.shape) + (Cs + (Cf + (Cc + (Cb + 0))))) := by
  unfold mid1
  refine costE_bind (commitS_cost _ _ _) fun f ↦ ?_
  refine costE_bind_always (costE_lift (hF.seedCost _ hd _ _ _ (programIv_length _) hx.2.2.2))
    (alwaysOk_lift _ (seedOf_length _ _ _ _)) fun seed hseed ↦ ?_
  refine costE_bind_always (costE_lift (hF.frontCost _ hd _ _ _ _ _ _ hx hseed))
    (alwaysOk_lift _ (always_and (hF.c2Valid _ hd _ _ _ _ _ _ hx) (hF.frontPost _ hd _ _ _ _ _ _ hx hseed)))
    fun r hr ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact costE_throw _ _
  dsimp only
  refine costE_bind (costE_mono (commitS_cost _ _ _) (hr.1 c2 alphas beta rfl).2.1) fun c2c ↦ ?_
  refine costE_bind (costE_lift (hF.backCost _ hd _ _ _ _ _ _ _ _ _ _ hseed hr.2.1 hr.2.2)) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact costE_throw _ _
  · exact costE_pure _ _

/-! ## The bound -/

/-- A stop other than an opening's is no opening refused. -/
theorem not_refused_failOut (k : Fin 3) (choice : CompletenessChoice) {f : Fail}
    (h : ∀ b1 b2 b3, f ≠ .opening b1 b2 b3) : ¬ Refused k (failOut choice f) := by
  rintro ⟨b1, b2, b3, hf, -⟩
  exact h b1 b2 b3 (Option.some.inj hf)

/-- A checked proof is no opening refused. -/
theorem always_frameS (k : Fin 3) (deployment : Deployment) (commitment : LeanPcs.Commitment)
    (choice : CompletenessChoice) (proof : Proof) :
    Always (frameS deployment commitment choice proof).run fun r ↦ ¬ Refused k (mergeE r) := by
  unfold frameS
  rw [lift_bind_run]
  exact PcsUse.always_bind (PcsUse.Chain.always_true _) fun _ _ ↦ by
    rintro ⟨b1, b2, b3, hf, -⟩
    cases hf

theorem alwaysE_pre1 (k : Fin 3) (deployment : Deployment) (adversary : CompletenessAdversary) :
    AlwaysE (pre1 deployment adversary) fun z ↦ ¬ Refused k z := by
  unfold pre1 stage0
  refine alwaysE_bind (alwaysE_bind (alwaysE_lift _ _) fun p ↦ ?_) fun b ↦ ?_
  · obtain ⟨c, l⟩ := p
    rcases c with _ | c
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (not_refused_failOut _ _ (by simp))
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  · split
    · exact alwaysE_pure _ _
    · exact alwaysE_throw (not_refused_failOut _ _ (by simp))

/-- `pre1` never fails and returns a trace of the deployed `C1` shape. -/
theorem alwaysOk_pre1 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (adversary : CompletenessAdversary) :
    AlwaysOk (pre1 deployment adversary) fun x ↦ c1Shape x.2.2.shape = c1Shape deployment.shape ∧
      TraceIn deployment.shape x.2.1.publicInput x.2.2 := by
  unfold pre1
  refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
  split
  · rename_i trace ht
    exact alwaysOk_pure ⟨hF.traceShape _ _ _ _ _ ht, hF.traceIn _ _ _ _ _ ht⟩
  · exact alwaysOk_throw _ _

theorem alwaysE_commitS (k : Fin 3) (choice : CompletenessChoice) (shape : LeanPcs.Shape)
    (w : Vector K (2 ^ shape.n)) :
    AlwaysE (commitS Rpm.queryPermutation (failOut choice) shape w) fun z ↦ ¬ Refused k z := by
  unfold commitS someOrS
  refine alwaysE_bind (alwaysE_lift _ _) fun o ↦ ?_
  rcases o with _ | c
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  · exact alwaysE_pure _ _

theorem alwaysE_mid1 (k : Fin 3) (deployment : Deployment) (x : B1) (c1com : LeanPcs.Commitment) :
    AlwaysE (mid1 deployment x c1com) fun z ↦ ¬ Refused k z := by
  unfold mid1
  refine alwaysE_bind (alwaysE_commitS _ _ _ _) fun f ↦ alwaysE_bind (alwaysE_lift _ _) fun seed ↦
    alwaysE_bind (alwaysE_lift _ _) fun r ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  refine alwaysE_bind (alwaysE_commitS _ _ _ _) fun c2c ↦ alwaysE_bind (alwaysE_lift _ _) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  · exact alwaysE_pure _ _

theorem always_rest1 (deployment : Deployment) (x : B1) (c1 : LeanPcs.Prover.Committed (shape1 x))
    (p : Mid1 deployment.shape × Vector E (shape1 x).n) (a : Bytes) :
    Always (rest1 deployment x c1 p (some a)).run fun r ↦ ¬ Refused 0 (mergeE r) := by
  unfold rest1
  simp only [Option.map_some]
  rw [lift_bind_run]
  refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun o2 _ ↦ ?_
  rw [lift_bind_run]
  refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun o3 _ ↦ ?_
  rcases o2 with _ | a2 <;> rcases o3 with _ | a3
  · rw [ExceptT.run_throw]
    rintro ⟨b1, b2, b3, hf, hk⟩
    simp only [mergeE, failOut, Option.some.injEq, Fail.opening.injEq] at hf
    obtain ⟨rfl, -, -⟩ := hf
    simp at hk
  · rw [ExceptT.run_throw]
    rintro ⟨b1, b2, b3, hf, hk⟩
    simp only [mergeE, failOut, Option.some.injEq, Fail.opening.injEq] at hf
    obtain ⟨rfl, -, -⟩ := hf
    simp at hk
  · rw [ExceptT.run_throw]
    rintro ⟨b1, b2, b3, hf, hk⟩
    simp only [mergeE, failOut, Option.some.injEq, Fail.opening.injEq] at hf
    obtain ⟨rfl, -, -⟩ := hf
    simp at hk
  · exact always_frameS 0 _ _ _ _

/-- **`C1`'s opening is refused with probability at most leanPCS's completeness bound** at the adversary's calls,
the setup's commitment's (twice: the setup and the prover's own), the seed's, the writer's and `C2`'s commitment's. -/
theorem Pr_refused0_le {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (hv1 : (c1Shape deployment.shape).Valid) (adversary : CompletenessAdversary)
    (Q : Nat) (hQ : Within adversary Q)
    (hQs : commitCost (setupShape deployment.shape) + Q +
      (commitCost (setupShape deployment.shape) + (Cs + (Cf + (Cc + (Cb + 0))))) < 2 ^ 250) :
    Rpm.Pr (Rpm.run (expI deployment adversary)) (Refused 0) ≤
      LeanPcs.completenessBound (commitCost (setupShape deployment.shape) + Q +
        (commitCost (setupShape deployment.shape) + (Cs + (Cf + (Cc + (Cb + 0)))))) := by
  unfold expI
  rw [expS_eq1 hF]
  exact openingGameD_le shape1 (pre1 deployment adversary) words1 (mid1 deployment) (fun x ↦ failOut x.2.1 .commit)
    (rest1 deployment) (c1Shape deployment.shape) (Refused 0)
    (fun x ↦ c1Shape x.2.2.shape = c1Shape deployment.shape ∧ TraceIn deployment.shape x.2.1.publicInput x.2.2) hv1
    (fun x hx ↦ by simpa only [shape1, hx.1] using hv1) (alwaysE_pre1 0 deployment adversary)
    (alwaysOk_pre1 hF deployment adversary) (fun x ↦ not_refused_failOut _ _ (by simp))
    (fun x c ↦ alwaysE_mid1 0 deployment x c) (fun x c p a ↦ always_rest1 deployment x c p a)
    (pre1_cost deployment hQ) (fun x hx c ↦ mid1_cost hF deployment hd x hx.2 c) hQs

/-! ## The setup's opening -/

/-- What the run fixes before the setup's commitment (in the prover). -/
structure B3 where
  setup : LeanPcs.Commitment
  choice : CompletenessChoice
  trace : Trace
  c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)

/-- **Before the setup's commitment in the prover**: the setup, the choice, the trace, `C1`. -/
def pre3 (deployment : Deployment) (adversary : CompletenessAdversary) : ExceptT IOut Rpm.Comp B3 := do
  let b ← stage0 deployment adversary
  let some trace := traceOf deployment.shape deployment.program b.2.publicInput b.2.witness
    | throw (failOut b.2 .trace)
  let c1 ← commitS Rpm.queryPermutation (failOut b.2) (c1Shape trace.shape) (c1Words trace (qflockOf trace))
  pure ⟨b.1, b.2, trace, ⟨c1Words trace (qflockOf trace), c1.commitment, c1.tree⟩⟩

/-- What the run computes between the setup's commitment and its point. -/
structure Mid3 (shape : Shape) where
  c2 : C2Data
  c2c : LeanPcs.Prover.Committed (c2Shape shape c2)
  ch : KeccakChannel
  point : List E
  o1 : Option (Bytes × Bytes)
  o2 : Option (Bytes × Bytes)

/-- **From the setup's commitment to its point**: `C1`'s and `C2`'s openings made or not. -/
def mid3 (deployment : Deployment) (x : B3) (fcom : LeanPcs.Commitment) (fw : Array K) :
    ExceptT IOut Rpm.Comp (Mid3 deployment.shape × Vector E (setupShape deployment.shape).n) := do
  let seed ← (seedOf Rpm.queryPermutation deployment.shape deployment.programIv x.choice.publicInput fcom :
    Rpm.Comp _)
  let r ← ((front Rpm.queryPermutation deployment.shape deployment.program x.trace (qflockOf x.trace) x.c1.commitment).run
    (KeccakChannel.writer seed) : Rpm.Comp _)
  let some (c2, alphas, beta) := r.1 | throw (failOut x.choice .front)
  let c2c ← commitS Rpm.queryPermutation (failOut x.choice) (c2Shape deployment.shape c2)
    (c2Vector deployment.shape c2)
  let r' ← ((back Rpm.queryPermutation deployment.shape seed x.choice.publicInput x.trace x.c1.words.toArray
    fw c2 alphas beta c2c.commitment).run r.2 : Rpm.Comp _)
  let some (_, point) := r'.1 | throw (failOut x.choice .back)
  let o1 ← (openingWith Rpm.queryPermutation x.c1 point : Rpm.Comp _)
  let o2 ← (openingWith Rpm.queryPermutation c2c point : Rpm.Comp _)
  pure (⟨c2, c2c, r'.2, point, o1, o2⟩, pointVector point (setupShape deployment.shape).n)

/-- **After the setup's opening, made or not**: the check. -/
def rest3 (deployment : Deployment) (x : B3) (f : LeanPcs.Prover.Committed (setupShape deployment.shape))
    (p : Mid3 deployment.shape × Vector E (setupShape deployment.shape).n) (o : Option Bytes) :
    ExceptT IOut Rpm.Comp IOut :=
  let o3 := o.map fun proof ↦ (LeanPcs.claimBytes (setupShape deployment.shape) f.commitment (f.claimAt p.2), proof)
  match p.1.o1, p.1.o2, o3 with
  | some a1, some a2, some a3 => frameS deployment x.setup x.choice ⟨p.1.ch.stream.toList, [a1, a2, a3]⟩
  | _, _, _ => throw (failOut x.choice (.opening p.1.o1.isNone p.1.o2.isNone o3.isNone))

/-- **The staged experiment is the game of the setup's opening.** -/
theorem expS_eq3 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (adversary : CompletenessAdversary) :
    expS deployment adversary = openingGameD (fun _ ↦ setupShape deployment.shape) (pre3 deployment adversary)
      (fun _ ↦ setupWords deployment.program deployment.shape)
      (fun x c ↦ mid3 deployment x c (setupWords deployment.program deployment.shape).toArray)
      (fun x ↦ failOut x.choice .commit) (rest3 deployment) := by
  unfold expS openingGameD pre3 mid3 rest3 proveOf proveAll commitS someOrS someOr
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  rcases ht : traceOf deployment.shape deployment.program b.2.publicInput b.2.witness with _ | trace
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  rw [lift_commit_bind]
  refine bind_congr fun o1 ↦ ?_
  rcases o1 with _ | c1
  · simp only [Option.map_none, throw_bind']
  simp only [Option.map_some, pure_bind, bind_assoc]
  rw [lift_commit_bind]
  conv_rhs => rw [lift_commit_bind]
  refine bind_congr fun of ↦ ?_
  rcases of with _ | f
  · simp only [Option.map_none, throw_bind']
  simp only [Option.map_some, pure_bind, bind_assoc]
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
  refine bind_congr fun o1 ↦ bind_congr fun o2 ↦ ?_
  rw [lift_openingWith_bind]
  refine bind_congr fun o ↦ ?_
  rcases o1 with _ | a1 <;> rcases o2 with _ | a2 <;> rcases o with _ | a3 <;>
    simp only [Option.map_none, Option.map_some, throw_bind', pure_bind, Option.isNone_none, Option.isNone_some]

theorem alwaysE_pre3 (k : Fin 3) (deployment : Deployment) (adversary : CompletenessAdversary) :
    AlwaysE (pre3 deployment adversary) fun z ↦ ¬ Refused k z := by
  unfold pre3
  refine alwaysE_bind (alwaysE_pre1 k deployment adversary |> fun _ ↦ ?_) fun b ↦ ?_
  · unfold stage0
    refine alwaysE_bind (alwaysE_lift _ _) fun p ↦ ?_
    obtain ⟨c, l⟩ := p
    rcases c with _ | c
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (not_refused_failOut _ _ (by simp))
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  · split
    · exact alwaysE_bind (alwaysE_commitS _ _ _ _) fun _ ↦ alwaysE_pure _ _
    · exact alwaysE_throw (not_refused_failOut _ _ (by simp))

theorem alwaysE_mid3 (k : Fin 3) (deployment : Deployment) (x : B3) (fcom : LeanPcs.Commitment) (fw : Array K) :
    AlwaysE (mid3 deployment x fcom fw) fun z ↦ ¬ Refused k z := by
  unfold mid3
  refine alwaysE_bind (alwaysE_lift _ _) fun seed ↦ alwaysE_bind (alwaysE_lift _ _) fun r ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  refine alwaysE_bind (alwaysE_commitS _ _ _ _) fun c2c ↦ alwaysE_bind (alwaysE_lift _ _) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

theorem always_rest3 (deployment : Deployment) (x : B3) (f : LeanPcs.Prover.Committed (setupShape deployment.shape))
    (p : Mid3 deployment.shape × Vector E (setupShape deployment.shape).n) (a : Bytes) :
    Always (rest3 deployment x f p (some a)).run fun r ↦ ¬ Refused 2 (mergeE r) := by
  unfold rest3
  simp only [Option.map_some]
  rcases p.1.o1 with _ | a1 <;> rcases p.1.o2 with _ | a2
  all_goals first
    | exact always_frameS 2 _ _ _ _
    | (rw [ExceptT.run_throw]
       rintro ⟨b1, b2, b3, hf, hk⟩
       simp only [mergeE, failOut, Option.some.injEq, Fail.opening.injEq] at hf
       obtain ⟨-, -, rfl⟩ := hf
       simp at hk)

/-- An opening costs at most `openCost`. -/
theorem openingWith_cost {shape : LeanPcs.Shape} (hv : shape.Valid) (c : LeanPcs.Prover.Committed shape)
    (point : List E) :
    (openingWith Rpm.queryPermutation c point).QueryCostAtMost Rpm.permutationCallCost
      (openCost LeanVM.Prover.grindTries shape) := by
  unfold openingWith
  rw [← Nat.add_zero (openCost _ _)]
  refine PcsUse.Chain.cost_bind (PcsUse.prove_cost' hv c _) fun o ↦ ?_
  rcases o with _ | proof <;> exact trivial

theorem pre3_cost {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    {adversary : CompletenessAdversary} {Q : Nat} (hQ : Within adversary Q) :
    CostE (pre3 deployment adversary)
      (commitCost (setupShape deployment.shape) + Q + (commitCost (c1Shape deployment.shape) + 0)) := by
  unfold pre3
  refine costE_bind (stage0_cost deployment hQ) fun b ↦ ?_
  split
  · rename_i trace ht
    rw [← hF.traceShape _ _ _ _ _ ht]
    exact costE_bind (commitS_cost _ _ _) fun _ ↦ costE_pure _ _
  · exact costE_throw _ _

theorem mid3_cost {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (hv1 : (c1Shape deployment.shape).Valid) (x : B3)
    (hx : c1Shape x.trace.shape = c1Shape deployment.shape ∧ TraceIn deployment.shape x.choice.publicInput x.trace)
    (fcom : LeanPcs.Commitment) (fw : Array K) :
    CostE (mid3 deployment x fcom fw)
      (Cs + (Cf + (Cc + (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + (Cc + 0)))))) := by
  unfold mid3
  refine costE_bind_always (costE_lift (hF.seedCost _ hd _ _ _ (programIv_length _) hx.2.2.2.2))
    (alwaysOk_lift _ (seedOf_length _ _ _ _)) fun seed hseed ↦ ?_
  refine costE_bind_always (costE_lift (hF.frontCost _ hd _ _ _ _ _ _ hx.2 hseed))
    (alwaysOk_lift _ (always_and (hF.c2Valid _ hd _ _ _ _ _ _ hx.2) (hF.frontPost _ hd _ _ _ _ _ _ hx.2 hseed)))
    fun r hr ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact costE_throw _ _
  dsimp only
  have h2 := hr.1 c2 alphas beta rfl
  refine costE_bind (costE_mono (commitS_cost _ _ _) h2.2.1) fun c2c ↦ ?_
  refine costE_bind (costE_lift (hF.backCost _ hd _ _ _ _ _ _ _ _ _ _ hseed hr.2.1 hr.2.2)) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact costE_throw _ _
  dsimp only
  have hv1' : (c1Shape x.trace.shape).Valid := by rw [hx.1]; exact hv1
  refine costE_bind (costE_lift ?_) fun _ ↦ costE_bind (costE_lift (PcsUse.Chain.cost_mono
    (openingWith_cost h2.1 _ _) h2.2.2)) fun _ ↦ costE_pure _ _
  have := openingWith_cost hv1' x.c1 point
  have e : openCost LeanVM.Prover.grindTries (c1Shape x.trace.shape) =
      openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) := by rw [hx.1]
  rwa [e] at this

theorem alwaysOk_pre3 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (adversary : CompletenessAdversary) :
    AlwaysOk (pre3 deployment adversary) fun x ↦ c1Shape x.trace.shape = c1Shape deployment.shape ∧
      TraceIn deployment.shape x.choice.publicInput x.trace := by
  unfold pre3
  refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
  split
  · rename_i trace ht
    exact alwaysOk_bind (alwaysOk_true _) fun _ _ ↦
      alwaysOk_pure ⟨hF.traceShape _ _ _ _ _ ht, hF.traceIn _ _ _ _ _ ht⟩
  · exact alwaysOk_throw _ _

/-- **The setup's opening is refused with probability at most leanPCS's completeness bound** at the adversary's
calls, the setup's and `C1`'s commitments', the seed's, the writer's, `C2`'s commitment's and `C1`'s and `C2`'s
openings'. -/
theorem Pr_refused2_le {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (hv1 : (c1Shape deployment.shape).Valid)
    (hvf : (setupShape deployment.shape).Valid) (adversary : CompletenessAdversary) (Q : Nat)
    (hQ : Within adversary Q)
    (hQs : commitCost (setupShape deployment.shape) + Q + (commitCost (c1Shape deployment.shape) + 0) +
      (Cs + (Cf + (Cc + (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + (Cc + 0)))))) <
        2 ^ 250) :
    Rpm.Pr (Rpm.run (expI deployment adversary)) (Refused 2) ≤
      LeanPcs.completenessBound (commitCost (setupShape deployment.shape) + Q +
        (commitCost (c1Shape deployment.shape) + 0) +
        (Cs + (Cf + (Cc + (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + (Cc + 0))))))) := by
  unfold expI
  rw [expS_eq3 hF]
  exact openingGameD_le (fun _ ↦ setupShape deployment.shape) (pre3 deployment adversary)
    (fun _ ↦ setupWords deployment.program deployment.shape)
    (fun x c ↦ mid3 deployment x c (setupWords deployment.program deployment.shape).toArray)
    (fun x ↦ failOut x.choice .commit) (rest3 deployment) (setupShape deployment.shape) (Refused 2)
    (fun x ↦ c1Shape x.trace.shape = c1Shape deployment.shape ∧ TraceIn deployment.shape x.choice.publicInput x.trace)
    hvf (fun _ _ ↦ hvf) (alwaysE_pre3 2 deployment adversary)
    (alwaysOk_pre3 hF deployment adversary) (fun x ↦ not_refused_failOut _ _ (by simp))
    (fun x c ↦ alwaysE_mid3 2 deployment x c _) (fun x c p a ↦ always_rest3 deployment x c p a)
    (pre3_cost hF deployment hQ) (fun x hx c ↦ mid3_cost hF deployment hd hv1 x hx c _) hQs

/-! ## `C2`'s opening -/

/-- What the run fixes before `C2`'s commitment. -/
structure B2 (shape : Shape) where
  setup : LeanPcs.Commitment
  choice : CompletenessChoice
  trace : Trace
  c1 : LeanPcs.Prover.Committed (c1Shape trace.shape)
  f : LeanPcs.Prover.Committed (setupShape shape)
  seed : Bytes
  ch : KeccakChannel
  c2 : C2Data
  alphas : List E
  beta : E

/-- **Before `C2`'s commitment**: the setup, the choice, the trace, `C1`, the setup in the prover, the seed, the
writer up to `C2`'s data. -/
def pre2 (deployment : Deployment) (adversary : CompletenessAdversary) : ExceptT IOut Rpm.Comp (B2 deployment.shape) := do
  let b ← stage0 deployment adversary
  let some trace := traceOf deployment.shape deployment.program b.2.publicInput b.2.witness
    | throw (failOut b.2 .trace)
  let c1 ← commitS Rpm.queryPermutation (failOut b.2) (c1Shape trace.shape) (c1Words trace (qflockOf trace))
  let f ← commitS Rpm.queryPermutation (failOut b.2) (setupShape deployment.shape)
    (setupWords deployment.program deployment.shape)
  let seed ← (seedOf Rpm.queryPermutation deployment.shape deployment.programIv b.2.publicInput f.commitment :
    Rpm.Comp _)
  let r ← ((front Rpm.queryPermutation deployment.shape deployment.program trace (qflockOf trace) c1.commitment).run
    (KeccakChannel.writer seed) : Rpm.Comp _)
  let some (c2, alphas, beta) := r.1 | throw (failOut b.2 .front)
  pure ⟨b.1, b.2, trace, ⟨c1Words trace (qflockOf trace), c1.commitment, c1.tree⟩,
    ⟨setupWords deployment.program deployment.shape, f.commitment, f.tree⟩, seed, r.2, c2, alphas, beta⟩

/-- What the run computes between `C2`'s commitment and its point. -/
structure Mid2 where
  ch : KeccakChannel
  point : List E
  o1 : Option (Bytes × Bytes)

/-- **From `C2`'s commitment to its point**: the writer after it, `C1`'s opening made or not. -/
def mid2 (deployment : Deployment) (x : B2 deployment.shape) (c2com : LeanPcs.Commitment) :
    ExceptT IOut Rpm.Comp (Mid2 × Vector E (c2Shape deployment.shape x.c2).n) := do
  let r' ← ((back Rpm.queryPermutation deployment.shape x.seed x.choice.publicInput x.trace x.c1.words.toArray
    x.f.words.toArray x.c2 x.alphas x.beta c2com).run x.ch : Rpm.Comp _)
  let some (_, point) := r'.1 | throw (failOut x.choice .back)
  let o1 ← (openingWith Rpm.queryPermutation x.c1 point : Rpm.Comp _)
  pure (⟨r'.2, point, o1⟩, pointVector point (c2Shape deployment.shape x.c2).n)

/-- **After `C2`'s opening, made or not**: the setup's opening, then the check. -/
def rest2 (deployment : Deployment) (x : B2 deployment.shape)
    (c2c : LeanPcs.Prover.Committed (c2Shape deployment.shape x.c2))
    (p : Mid2 × Vector E (c2Shape deployment.shape x.c2).n) (o : Option Bytes) : ExceptT IOut Rpm.Comp IOut := do
  let o2 := o.map fun proof ↦
    (LeanPcs.claimBytes (c2Shape deployment.shape x.c2) c2c.commitment (c2c.claimAt p.2), proof)
  let o3 ← (openingWith Rpm.queryPermutation x.f p.1.point : Rpm.Comp _)
  match p.1.o1, o2, o3 with
  | some a1, some a2, some a3 => frameS deployment x.setup x.choice ⟨p.1.ch.stream.toList, [a1, a2, a3]⟩
  | _, _, _ => throw (failOut x.choice (.opening p.1.o1.isNone o2.isNone o3.isNone))

/-- **The staged experiment is the game of `C2`'s opening.** -/
theorem expS_eq2 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (adversary : CompletenessAdversary) :
    expS deployment adversary = openingGameD (fun x : B2 deployment.shape ↦ c2Shape deployment.shape x.c2)
      (pre2 deployment adversary) (fun x : B2 deployment.shape ↦ c2Vector deployment.shape x.c2) (mid2 deployment)
      (fun x : B2 deployment.shape ↦ failOut x.choice .commit) (rest2 deployment) := by
  unfold expS openingGameD pre2 mid2 rest2 proveOf proveAll commitS someOrS someOr
  simp only [bind_assoc]
  refine bind_congr fun b ↦ ?_
  rcases ht : traceOf deployment.shape deployment.program b.2.publicInput b.2.witness with _ | trace
  · simp only [throw_bind']
  simp only [pure_bind, bind_assoc]
  rw [lift_commit_bind]
  refine bind_congr fun o1 ↦ ?_
  rcases o1 with _ | c1
  · simp only [Option.map_none, throw_bind']
  simp only [Option.map_some, pure_bind, bind_assoc]
  rw [lift_commit_bind]
  refine bind_congr fun of ↦ ?_
  rcases of with _ | f
  · simp only [Option.map_none, throw_bind']
  simp only [Option.map_some, pure_bind, bind_assoc]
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
  refine bind_congr fun o1 ↦ ?_
  rw [lift_openingWith_bind]
  refine bind_congr fun o ↦ bind_congr fun o3 ↦ ?_
  rcases o1 with _ | a1 <;> rcases o with _ | a2 <;> rcases o3 with _ | a3 <;>
    simp only [Option.map_none, Option.map_some, throw_bind', pure_bind, Option.isNone_none, Option.isNone_some]

theorem alwaysE_pre2 (k : Fin 3) (deployment : Deployment) (adversary : CompletenessAdversary) :
    AlwaysE (pre2 deployment adversary) fun z ↦ ¬ Refused k z := by
  unfold pre2
  refine alwaysE_bind ?_ fun b ↦ ?_
  · unfold stage0
    refine alwaysE_bind (alwaysE_lift _ _) fun p ↦ ?_
    obtain ⟨c, l⟩ := p
    rcases c with _ | c
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_throw (not_refused_failOut _ _ (by simp))
    · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _
  · split
    · refine alwaysE_bind (alwaysE_commitS _ _ _ _) fun _ ↦ alwaysE_bind (alwaysE_commitS _ _ _ _) fun _ ↦
        alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_bind (alwaysE_lift _ _) fun r ↦ ?_
      rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
      · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
      · exact alwaysE_pure _ _
    · exact alwaysE_throw (not_refused_failOut _ _ (by simp))

theorem alwaysE_mid2 (k : Fin 3) (deployment : Deployment) (x : B2 deployment.shape) (c2com : LeanPcs.Commitment) :
    AlwaysE (mid2 deployment x c2com) fun z ↦ ¬ Refused k z := by
  unfold mid2
  refine alwaysE_bind (alwaysE_lift _ _) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact alwaysE_throw (not_refused_failOut _ _ (by simp))
  · exact alwaysE_bind (alwaysE_lift _ _) fun _ ↦ alwaysE_pure _ _

theorem always_rest2 (deployment : Deployment) (x : B2 deployment.shape)
    (c2c : LeanPcs.Prover.Committed (c2Shape deployment.shape x.c2))
    (p : Mid2 × Vector E (c2Shape deployment.shape x.c2).n) (a : Bytes) :
    Always (rest2 deployment x c2c p (some a)).run fun r ↦ ¬ Refused 1 (mergeE r) := by
  unfold rest2
  simp only [Option.map_some]
  rw [lift_bind_run]
  refine PcsUse.always_bind (PcsUse.Chain.always_true _) fun o3 _ ↦ ?_
  rcases p.1.o1 with _ | a1 <;> rcases o3 with _ | a3
  all_goals first
    | exact always_frameS 1 _ _ _ _
    | (rw [ExceptT.run_throw]
       rintro ⟨b1, b2, b3, hf, hk⟩
       simp only [mergeE, failOut, Option.some.injEq, Fail.opening.injEq] at hf
       obtain ⟨-, rfl, -⟩ := hf
       simp at hk)

theorem alwaysOk_pre2 {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (adversary : CompletenessAdversary) :
    AlwaysOk (pre2 deployment adversary) fun x ↦ c1Shape x.trace.shape = c1Shape deployment.shape ∧
      (c2Shape deployment.shape x.c2).Valid ∧ x.seed.length = 32 ∧ x.ch.state.length = 32 ∧
        x.ch.cursor - x.ch.absorbed ≤ 2 ^ 12 := by
  unfold pre2
  refine alwaysOk_bind (alwaysOk_true _) fun b _ ↦ ?_
  split
  · rename_i trace ht
    have htr := hF.traceIn _ _ _ _ _ ht
    refine alwaysOk_bind (alwaysOk_true _) fun _ _ ↦ alwaysOk_bind (alwaysOk_true _) fun _ _ ↦
      alwaysOk_bind (alwaysOk_lift _ (seedOf_length _ _ _ _)) fun seed hseed ↦ alwaysOk_bind (alwaysOk_lift _
        (always_and (hF.c2Valid _ hd _ _ _ _ _ _ htr) (hF.frontPost _ hd _ _ _ _ _ _ htr hseed))) fun r hr ↦ ?_
    rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
    · exact alwaysOk_throw _ _
    · exact alwaysOk_pure ⟨hF.traceShape _ _ _ _ _ ht, (hr.1 c2 alphas beta rfl).1, hseed, hr.2.1, hr.2.2⟩
  · exact alwaysOk_throw _ _

theorem pre2_cost {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) {adversary : CompletenessAdversary} {Q : Nat} (hQ : Within adversary Q) :
    CostE (pre2 deployment adversary)
      (commitCost (setupShape deployment.shape) + Q + (commitCost (c1Shape deployment.shape) +
        (commitCost (setupShape deployment.shape) + (Cs + (Cf + 0))))) := by
  unfold pre2
  refine costE_bind (stage0_cost deployment hQ) fun b ↦ ?_
  split
  · rename_i trace ht
    have hs := hF.traceShape _ _ _ _ _ ht
    refine costE_bind (costE_mono (commitS_cost _ _ _) (le_of_eq (by rw [hs]))) fun _ ↦
      costE_bind (commitS_cost _ _ _) fun _ ↦ ?_
    have htr := hF.traceIn _ _ _ _ _ ht
    refine costE_bind_always (costE_lift (hF.seedCost _ hd _ _ _ (programIv_length _) htr.2.2.2))
      (alwaysOk_lift _ (seedOf_length _ _ _ _)) fun seed hseed ↦
      costE_bind (costE_lift (hF.frontCost _ hd _ _ _ _ _ _ htr hseed)) fun r ↦ ?_
    rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
    · exact costE_throw _ _
    · exact costE_pure _ _
  · exact costE_throw _ _

theorem mid2_cost {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (hv1 : (c1Shape deployment.shape).Valid) (x : B2 deployment.shape)
    (hx : c1Shape x.trace.shape = c1Shape deployment.shape ∧ x.seed.length = 32 ∧ x.ch.state.length = 32 ∧
      x.ch.cursor - x.ch.absorbed ≤ 2 ^ 12) (c2com : LeanPcs.Commitment) :
    CostE (mid2 deployment x c2com)
      (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + 0)) := by
  unfold mid2
  refine costE_bind (costE_lift (hF.backCost _ hd _ _ _ _ _ _ _ _ _ _ hx.2.1 hx.2.2.1 hx.2.2.2)) fun r' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact costE_throw _ _
  dsimp only
  have hv1' : (c1Shape x.trace.shape).Valid := by rw [hx.1]; exact hv1
  have := openingWith_cost hv1' x.c1 point
  have e : openCost LeanVM.Prover.grindTries (c1Shape x.trace.shape) =
      openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) := by rw [hx.1]
  rw [e] at this
  exact costE_bind (costE_lift this) fun _ ↦ costE_pure _ _

/-- **`C2`'s opening is refused with probability at most leanPCS's completeness bound** at the adversary's calls,
the setup's (twice), `C1`'s commitments', the seed's, the writer's and `C1`'s opening's. -/
theorem Pr_refused1_le {Cf Cb Cs Cc : Nat} (hF : PhaseFacts Cf Cb Cs Cc) (deployment : Deployment)
    (hd : deployment.shape ∈ shapes) (hv1 : (c1Shape deployment.shape).Valid) (adversary : CompletenessAdversary)
    (Q : Nat) (hQ : Within adversary Q)
    (hQs : commitCost (setupShape deployment.shape) + Q + (commitCost (c1Shape deployment.shape) +
        (commitCost (setupShape deployment.shape) + (Cs + (Cf + 0)))) +
      (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + 0)) < 2 ^ 250) :
    Rpm.Pr (Rpm.run (expI deployment adversary)) (Refused 1) ≤
      LeanPcs.completenessBound (commitCost (setupShape deployment.shape) + Q +
        (commitCost (c1Shape deployment.shape) + (commitCost (setupShape deployment.shape) + (Cs + (Cf + 0)))) +
        (Cb + (openCost LeanVM.Prover.grindTries (c1Shape deployment.shape) + 0))) := by
  unfold expI
  rw [expS_eq2 hF]
  exact openingGameD_le (fun x : B2 deployment.shape ↦ c2Shape deployment.shape x.c2) (pre2 deployment adversary)
    (fun x : B2 deployment.shape ↦ c2Vector deployment.shape x.c2) (mid2 deployment)
    (fun x : B2 deployment.shape ↦ failOut x.choice .commit) (rest2 deployment)
    (c1Shape deployment.shape) (Refused 1)
    (fun x : B2 deployment.shape ↦ c1Shape x.trace.shape = c1Shape deployment.shape ∧
      (c2Shape deployment.shape x.c2).Valid ∧ x.seed.length = 32 ∧ x.ch.state.length = 32 ∧
        x.ch.cursor - x.ch.absorbed ≤ 2 ^ 12) hv1
    (fun _ hx ↦ hx.2.1)
    (alwaysE_pre2 1 deployment adversary) (alwaysOk_pre2 hF deployment hd adversary)
    (fun x ↦ not_refused_failOut _ _ (by simp)) (fun x c ↦ alwaysE_mid2 1 deployment x c)
    (fun x c p a ↦ always_rest2 deployment x c p a) (pre2_cost hF deployment hd hQ)
    (fun x hx c ↦ mid2_cost hF deployment hd hv1 x ⟨hx.1, hx.2.2⟩ c) hQs

end Pi1.Complete

end

/-- info: 'Pi1.Complete.Pr_refused0_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.Pr_refused0_le

/-- info: 'Pi1.Complete.Pr_refused2_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.Pr_refused2_le

/-- info: 'Pi1.Complete.Pr_refused1_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.Pr_refused1_le
