-- New here: π1-rec4's staged honest prover and its acceptance through a monad morphism.
module

public import Pi1.Complete.NaturalC
public import Pi1.Complete.Experiment

/-!
# The staged prover and the verdict through a monad morphism

The writer before and after `C2`'s commitment (`front_natural`, `back_natural`), the openings (`openingWith_natural`),
the staged prover (`proveAll_natural`: its run over `fs` and `pcs`, mapped by `φ`, is its run over `φ ∘ fs` and
`φ ∘ pcs`) and π1's acceptance (`acceptsG_natural`).
-/

@[expose] public section

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Protocol.KeccakHash LeanVM.Semantics LeanVM.Arithmetization Spec Spec.Pi1 Spec.Pi1.Prover
  Security.Pi1 LeanPcs.Field

variable {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
  (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
  (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))

include hpure hbind

/-- One step of the writer's walk. -/
macro "natw_step" : tactic => `(tactic| first
  | with_reducible refine natW_bind @φ hpure hbind ?_ fun _ ↦ ?_
  | with_reducible exact natW_pure @φ hpure hbind _
  | with_reducible refine natW_forIn @φ hpure hbind _ _ _ _ fun _ _ ↦ ?_
  | with_reducible exact natW_send @φ hpure hbind _
  | with_reducible exact natW_sendRoot @φ hpure hbind _
  | with_reducible exact natW_sendInteger @φ hpure hbind _ _
  | with_reducible exact natW_sendAll @φ hpure hbind _
  | with_reducible exact natW_sampleWideW @φ hpure hbind _ _
  | with_reducible exact natW_get @φ hpure hbind
  | with_reducible exact flockProve_natural @φ hpure hbind _ _ _ _
  | with_reducible exact batchProve_natural @φ hpure hbind _ _ _ _ _ _
  | split
  | simp only [])

/-- **The writer before `C2`'s commitment through a monad morphism.** -/
theorem front_natural (fs : KeccakState → m KeccakState) (shape : Shape) (program : Spec.KeccakVm.Program)
    (trace : Trace) (z : Array K) (c1 : Spec.LeanPcs.Commitment) :
    NatW (n := n) @φ (front fs shape program trace z c1) (front (fun x ↦ φ (fs x)) shape program trace z c1) := by
  unfold front
  repeat' natw_step

/-- **The writer after `C2`'s commitment through a monad morphism.** -/
theorem back_natural (fs : KeccakState → m KeccakState) (shape : Shape) (seed publicInput : Bytes) (trace : Trace)
    (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (c2com : Spec.LeanPcs.Commitment) :
    NatW (n := n) @φ (back fs shape seed publicInput trace c1w fw c2 alphas beta c2com)
      (back (fun x ↦ φ (fs x)) shape seed publicInput trace c1w fw c2 alphas beta c2com) := by
  unfold back
  repeat' (first
    | natw_step
    | exact natW_lift @φ hpure hbind (combinedOn_natural @φ hpure hbind fs _ _ _ _))

/-- **An opening through a monad morphism.** -/
theorem openingWith_natural (pcs : KeccakState → m KeccakState) {shape : Spec.LeanPcs.Shape}
    (committed : Spec.LeanPcs.Prover.Committed shape) (point : List E) :
    φ (openingWith pcs committed point) = openingWith (fun x ↦ φ (pcs x)) committed point := by
  unfold openingWith
  rw [hbind, LeanPcs.Natural.prove_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | proof <;> exact hpure _

omit hpure hbind in
/-- **A staged computation through `φ`**: its run, mapped by `φ`, is `y`'s run. -/
def NatE {ε α : Type} (x : ExceptT ε m α) (y : ExceptT ε n α) : Prop := φ x.run = y.run

omit [LawfulMonad m] [LawfulMonad n] in
/-- Binds of related staged computations are related. -/
theorem natE_bind {ε α β : Type} {x : ExceptT ε m α} {y : ExceptT ε n α} {f : α → ExceptT ε m β}
    {g : α → ExceptT ε n β} (hx : NatE @φ x y) (hf : ∀ a, NatE @φ (f a) (g a)) : NatE @φ (x >>= f) (y >>= g) := by
  unfold NatE at *
  simp only [ExceptT.run_bind, hbind]
  rw [hx]
  refine bind_congr fun r ↦ ?_
  cases r with
  | ok a => exact hf a
  | error e => exact hpure _

omit [LawfulMonad m] [LawfulMonad n] hbind in
/-- `pure` is related to `pure`. -/
theorem natE_pure {ε α : Type} (a : α) : NatE @φ (pure a : ExceptT ε m α) (pure a) := by
  unfold NatE; simp only [ExceptT.run_pure, hpure]

omit [LawfulMonad m] [LawfulMonad n] hbind in
theorem natE_throw {ε α : Type} (e : ε) : NatE @φ (throw e : ExceptT ε m α) (throw e) := by
  unfold NatE; simp only [ExceptT.run_throw, hpure]

/-- A lift of `x` with `φ x = y` is related to the lift of `y`. -/
theorem natE_lift {ε α : Type} {x : m α} {y : n α} (h : φ x = y) :
    NatE @φ (monadLift x : ExceptT ε m α) (monadLift y) := by
  unfold NatE
  simp only [ExceptT.run_monadLift, monadLift_self, HashSig.OverPermutation.map_natural φ hpure hbind, h]

theorem mapM_natural' {α β : Type} (f : α → m β) (g : α → n β) (h : ∀ a, φ (f a) = g a) :
    ∀ l : List α, φ (l.mapM f) = l.mapM g
  | [] => hpure _
  | a :: l => by
    simp only [List.mapM_cons, hbind, h a]
    refine bind_congr fun b ↦ ?_
    rw [mapM_natural' f g h l]
    exact bind_congr fun _ ↦ hpure _

/-- **The staged prover through a monad morphism.** -/
theorem proveAll_natural {ε : Type} (fs pcs : KeccakState → m KeccakState) (err : Fail → ε) (shape : Shape)
    (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    φ (proveAll fs pcs err shape programIv program publicInput witness).run =
      (proveAll (fun x ↦ φ (fs x)) (fun x ↦ φ (pcs x)) err shape programIv program publicInput witness).run := by
  show NatE @φ _ _
  unfold proveAll commitS someOrS
  rcases h : traceOf shape program publicInput witness with _ | trace <;> simp only []
  · exact natE_throw @φ hpure _
  repeat' (first
    | with_reducible refine natE_bind @φ hpure hbind ?_ fun _ ↦ ?_
    | with_reducible exact natE_pure @φ hpure _
    | with_reducible exact natE_throw @φ hpure _
    | with_reducible refine natE_lift @φ hpure hbind ?_
    | exact LeanPcs.Natural.commit_natural φ hpure hbind _ _ _
    | exact seedOf_natural φ hpure hbind _ _ _ _ _
    | exact front_natural @φ hpure hbind _ _ _ _ _ _ _
    | exact back_natural @φ hpure hbind _ _ _ _ _ _ _ _ _ _ _ _
    | exact openingWith_natural φ hpure hbind _ _ _
    | exact mapM_natural' φ hpure hbind _ _ (fun c ↦ by
        cases c <;> exact openingWith_natural φ hpure hbind _ _ _) _
    | split)

/-- **π1's acceptance through a monad morphism.** -/
theorem acceptsG_natural (π : KeccakState → m KeccakState) (deployment : Deployment) (setup : Spec.LeanPcs.Commitment)
    (attempt : Attempt) :
    φ (acceptsG π deployment setup attempt) = acceptsG (fun x ↦ φ (π x)) deployment setup attempt := by
  unfold acceptsG
  rw [hbind, verifyWith_natural φ hpure hbind]
  refine bind_congr fun o ↦ ?_
  rcases o with _ | claims
  · exact hpure _
  · rw [hbind, mapM_natural' φ hpure hbind _ _ (fun _ ↦
      PcsUse.Honest.verifyBytesWith_natural φ hpure hbind π _ _ _)]
    exact bind_congr fun _ ↦ hpure _

end Pi1.Complete

end
