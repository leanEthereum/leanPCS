module

public import Recursion.Complete.Defs

/-!
# π1-rec4's honest prover in the recursion (`Pi1Honest`)

The recursion runs π1's honest prover (`Spec.Pi1.proveWith`) with its Fiat–Shamir at Keccak-f[1600] and its
commitments and openings over the permutation. From π1's completeness (`Pi1.Complete`: the staged prover `proveAll`,
`proveWith_eq`, its naturality, the phases' facts `phaseFacts`, the reference shapes' calls `shapes_facts`):

* `natural`: the prover through a monad morphism (`proveAll_natural`);
* with Keccak-f[1600] as the Fiat–Shamir, the writer's runs make no call: in the model they are `liftI` of their run
  in `Id`, which is the model's run with every call answered by Keccak-f[1600] (`runAt`), so what holds on every
  path of the model's (the claims' order, `C2`'s shape: `back_order`, `front_c2Valid`) holds of it;
* `three`: a proof has three openings, the combined claims being `C1`'s, `C2`'s and the setup's;
* `accepted`: at the reference shapes, each opening is leanPCS's honest opening of an honest commitment at `g`,
  accepted at `g` (`LeanPcs.Complete.verifyFoldsWith_prove`);
* `cost`: at the reference shapes, at most `2^34` calls (the three commitments and three openings).
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Recursion.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover PcsUse Pi1.Complete
open Membership.Completeness (AlwaysOk alwaysOk_bind alwaysOk_lift alwaysOk_pure alwaysOk_throw alwaysOk_true CostE costE_bind
  costE_lift costE_pure costE_throw costE_mono costE_bind_always)

/-! ## Two monad morphisms -/

/-- An `Id` computation in the model: it makes no call. -/
def liftI {α : Type} (x : Id α) : Rpm.Comp α := pure x.run

theorem liftI_pure {α : Type} (a : α) : liftI (pure a : Id α) = pure a := rfl

theorem liftI_bind {α β : Type} (x : Id α) (f : α → Id β) : liftI (x >>= f) = liftI x >>= fun a ↦ liftI (f a) := rfl

/-- Every call answered by `h` (a coin by `0`). -/
def ansOf (h : KeccakState → KeccakState) : (q : Rpm.Query) → Id q.Answer
  | .coin _ => (0 : Fin _)
  | .permutation (.forward x) => h x
  | .permutation (.inverse y) => h y

/-- **A model computation run in `Id`**, every call of `π` answered by `h`. -/
def runAt (h : KeccakState → KeccakState) {α : Type} (c : Rpm.Comp α) : Id α := c.interp (ansOf h)

theorem runAt_pure (h : KeccakState → KeccakState) {α : Type} (a : α) : runAt h (pure a : Rpm.Comp α) = pure a := rfl

theorem runAt_bind (h : KeccakState → KeccakState) {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) :
    runAt h (x >>= f) = runAt h x >>= fun a ↦ runAt h (f a) :=
  Rpm.Free.interp_bind _ x f

/-- **What holds on every path holds of one run.** -/
theorem always_runAt (h : KeccakState → KeccakState) {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → P (Id.run (runAt h c))
  | .pure _, hc => hc
  | .query q k, hc => always_runAt h (c := k (ansOf h q)) (hc _)

/-- A computation that makes no call has its value on every path. -/
theorem always_liftI {α : Type} {P : α → Prop} {x : Id α} (h : P x.run) : Always (liftI x) P := h

theorem liftI_cost {α : Type} (x : Id α) : (liftI x).QueryCostAtMost Rpm.permutationCallCost 0 := trivial

/-! ## The writer at Keccak-f[1600] -/

/-- **The combined claims' order**, with Keccak-f[1600] as the Fiat–Shamir. -/
theorem back_order_k (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (ch : KeccakChannel) :
    Always ((back Frame.keccakPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch)
      fun r ↦ ∀ order point, r.1 = some (order, point) → order = [.c1, .c2, .setup] := by
  have e1 : (back Frame.keccakPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch =
      liftI ((back keccakPerm shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch) :=
    (back_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind keccakPerm shape seed publicInput
      trace c1w fw c2 alphas beta c2com ch).symm
  have e2 : (back keccakPerm shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch =
      runAt keccakF1600 ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run
        ch) :=
    (back_natural (n := Id) (fun {_} x ↦ runAt keccakF1600 x) (runAt_pure _) (runAt_bind _) Rpm.queryPermutation
      shape seed publicInput trace c1w fw c2 alphas beta c2com ch).symm
  rw [e1]
  refine always_liftI ?_
  rw [e2]
  exact always_runAt _ (back_order shape seed publicInput trace c1w fw c2 alphas beta c2com ch)

/-- **`C2`'s shape** at a reference shape, with Keccak-f[1600] as the Fiat–Shamir. -/
theorem front_c2Valid_k (shape : Shape) (hs : shape ∈ Security.Pi1.shapes) (program : Spec.KeccakVm.Program)
    (publicInput : Bytes) (trace : Trace) (z : Array K) (c1 : LeanPcs.Commitment) (ch : KeccakChannel)
    (ht : TraceIn shape publicInput trace) :
    Always ((front Frame.keccakPermutation shape program trace z c1).run ch) fun r ↦ ∀ c2 alphas beta,
      r.1 = some (c2, alphas, beta) →
        (c2Shape shape c2).Valid ∧ LeanPcs.Zk.Masked.Calls.commitCost (c2Shape shape c2) ≤ 2 ^ 31 ∧
          LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries (c2Shape shape c2) ≤ 2 ^ 31 := by
  have e1 : (front Frame.keccakPermutation shape program trace z c1).run ch =
      liftI ((front keccakPerm shape program trace z c1).run ch) :=
    (front_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind keccakPerm shape program trace z c1
      ch).symm
  have e2 : (front keccakPerm shape program trace z c1).run ch =
      runAt keccakF1600 ((front Rpm.queryPermutation shape program trace z c1).run ch) :=
    (front_natural (n := Id) (fun {_} x ↦ runAt keccakF1600 x) (runAt_pure _) (runAt_bind _) Rpm.queryPermutation
      shape program trace z c1 ch).symm
  rw [e1]
  refine always_liftI ?_
  rw [e2]
  exact always_runAt _ (front_c2Valid shape hs program publicInput trace z c1 ch ht)

/-- The seed, with Keccak-f[1600], makes no call. -/
theorem seedOf_k (shape : Shape) (programIv publicInput : Bytes) (f : LeanPcs.Commitment) :
    seedOf Frame.keccakPermutation shape programIv publicInput f =
      liftI (seedOf keccakPerm shape programIv publicInput f) :=
  (seedOf_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind keccakPerm shape programIv publicInput
    f).symm

theorem front_k (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace) (z : Array K)
    (c1 : LeanPcs.Commitment) (ch : KeccakChannel) :
    (front Frame.keccakPermutation shape program trace z c1).run ch =
      liftI ((front keccakPerm shape program trace z c1).run ch) :=
  (front_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind keccakPerm shape program trace z c1
    ch).symm

theorem back_k (shape : Shape) (seed publicInput : Bytes) (trace : Trace) (c1w fw : Array K) (c2 : C2Data)
    (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (ch : KeccakChannel) :
    (back Frame.keccakPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch =
      liftI ((back keccakPerm shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch) :=
  (back_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind keccakPerm shape seed publicInput
    trace c1w fw c2 alphas beta c2com ch).symm

/-! ## The staged prover's proofs -/

section Walk

variable {ε : Type} (err : Fail → ε)

/-- **A proof has three openings**, with Keccak-f[1600] as the Fiat–Shamir, over any `pcs`. -/
theorem alwaysOk_proveAll_three (pcs : KeccakState → Rpm.Comp KeccakState) (shape : Shape) (programIv : Bytes)
    (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    AlwaysOk (proveAll Frame.keccakPermutation pcs err shape programIv program publicInput witness)
      fun proof ↦ proof.openings.length = 3 := by
  unfold proveAll commitS someOrS
  split
  swap
  · exact alwaysOk_throw _ _
  refine alwaysOk_bind (alwaysOk_true _) fun c1 _ ↦ alwaysOk_bind (alwaysOk_true _) fun f _ ↦
    alwaysOk_bind (alwaysOk_true _) fun seed _ ↦ alwaysOk_bind (alwaysOk_true _) fun r _ ↦ ?_
  split
  · refine alwaysOk_bind (alwaysOk_true _) fun c2c _ ↦ ?_
    refine alwaysOk_bind (alwaysOk_lift _ (back_order_k _ _ _ _ _ _ _ _ _ _ _)) fun r' hr' ↦ ?_
    split
    · rename_i order point hrp
      have ho := hr' order point hrp
      subst ho
      refine alwaysOk_bind (alwaysOk_true _) fun o1 _ ↦ alwaysOk_bind (alwaysOk_true _) fun o2 _ ↦
        alwaysOk_bind (alwaysOk_true _) fun o3 _ ↦ ?_
      split
      · exact alwaysOk_pure rfl
      · exact alwaysOk_throw _ _
    · exact alwaysOk_throw _ _
  · exact alwaysOk_throw _ _

/-! ## The openings at a permutation -/

/-- **An opening accepted at `g`**: its claim well-formed and accepted by leanPCS's verifier at `g`. -/
def GoodAt (g : KeccakState → KeccakState) (o : Bytes × Bytes) : Prop :=
  Frame.wellFormed o.1 = true ∧
    Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Frame.logInvRate o.1 o.2) = true

/-- `π` at `g`, in the model: no call. -/
abbrev pcsAt (g : KeccakState → KeccakState) : KeccakState → Rpm.Comp KeccakState := fun x ↦ pure (g x)

/-- **A commitment at `g`**, in the model, is the commitment at `g` in `Id`. -/
theorem commitS_at (g : KeccakState → KeccakState) (shape : LeanPcs.Shape) (w : Vector K (2 ^ shape.n)) :
    AlwaysOk (commitS (pcsAt g) err shape w) fun c ↦
      LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape w = some c := by
  have e : LeanPcs.Prover.commit (pcsAt g) shape w =
      liftI (LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape w) :=
    (LeanPcs.Natural.commit_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind
      (fun x ↦ (pure (g x) : Id KeccakState)) shape w).symm
  have hcm : Always (LeanPcs.Prover.commit (pcsAt g) shape w)
      fun o ↦ o = LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape w := by
    rw [e]; exact rfl
  unfold commitS someOrS
  refine alwaysOk_bind (alwaysOk_lift _ hcm) fun o ho ↦ ?_
  split
  · rename_i a
    exact alwaysOk_pure ho.symm
  · exact alwaysOk_throw _ _

/-- **An honest opening at `g`** of an honest commitment at `g`, at a valid shape of leanPCS's rate, is accepted. -/
theorem openingWith_at (g : KeccakState → KeccakState) {shape : LeanPcs.Shape} (hv : shape.Valid)
    (hr : shape.logInvRate = Frame.logInvRate) {w : Vector K (2 ^ shape.n)} {c : LeanPcs.Prover.Committed shape}
    (hc : LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape w = some c) (point : List E) :
    Always (openingWith (pcsAt g) c point) fun o ↦ ∀ a, o = some a → GoodAt g a := by
  have e : openingWith (pcsAt g) c point = liftI (openingWith (fun x ↦ (pure (g x) : Id KeccakState)) c point) :=
    (openingWith_natural (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind
      (fun x ↦ (pure (g x) : Id KeccakState)) c point).symm
  rw [e]
  refine always_liftI ?_
  intro a ha
  unfold openingWith at ha
  dsimp only at ha
  rcases hp : LeanPcs.Prover.prove (M := Id) (fun x ↦ pure (g x)) c (pointVector point shape.n) with _ | prf
  · rw [hp] at ha; cases ha
  · rw [hp] at ha
    cases ha
    refine ⟨Membership.Completeness.wellFormed_claimBytes hv _ _, ?_⟩
    obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove (fun x ↦ pure (g x)) hv w hc _ hp
    show Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Frame.logInvRate
      (LeanPcs.claimBytes shape c.commitment (c.claimAt (pointVector point shape.n))) prf) = true
    rw [← hr, PcsUse.verifyBytesWith_claimBytes (fun x ↦ (pure (g x) : Id KeccakState)) hv]
    simp only [LeanPcs.verifyWith]
    rw [hf]
    rfl

/-- At a reference shape, the setup's opening is within `2^31` calls. -/
theorem setup_open_le (shape : Shape) (hs : shape ∈ Security.Pi1.shapes) :
    LeanPcs.Zk.Masked.Calls.openCost LeanVM.Prover.grindTries (setupShape shape) ≤ 2 ^ 31 := by
  simp only [Security.Pi1.shapes, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · rw [setupShape_reference]; exact openCost_23
  · rw [setupShape_bench8]; exact openCost_23

/-- The commitments' shapes are at leanPCS's rate. -/
theorem c1Shape_rate (shape : Shape) : (c1Shape shape).logInvRate = Frame.logInvRate := rfl
theorem c2Shape_rate (shape : Shape) (c2 : C2Data) : (c2Shape shape c2).logInvRate = Frame.logInvRate := rfl
theorem setupShape_rate (shape : Shape) : (setupShape shape).logInvRate = Frame.logInvRate := rfl

/-- **At a reference shape, every opening of a proof is accepted at `g`**, with Keccak-f[1600] as the Fiat–Shamir
and the commitments and openings at `g`. -/
theorem alwaysOk_proveAll_good (g : KeccakState → KeccakState) (shape : Shape) (hs : shape ∈ Security.Pi1.shapes)
    (programIv : Bytes) (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    AlwaysOk (proveAll Frame.keccakPermutation (pcsAt g) err shape programIv program publicInput witness)
      fun proof ↦ ∀ o ∈ proof.openings, GoodAt g o := by
  obtain ⟨hv1, hvf, -, -, -⟩ := shapes_facts shape hs
  unfold proveAll
  split
  swap
  · exact alwaysOk_throw _ _
  rename_i trace htr
  have hts := phaseFacts.traceShape shape program publicInput witness trace htr
  have hti := phaseFacts.traceIn shape program publicInput witness trace htr
  refine alwaysOk_bind (commitS_at err g _ _) fun c1 hc1 ↦ alwaysOk_bind (commitS_at err g _ _) fun f hf ↦
    alwaysOk_bind (alwaysOk_true _) fun seed _ ↦
    alwaysOk_bind (alwaysOk_lift _ (front_c2Valid_k shape hs program publicInput trace _ _ _ hti)) fun r hr ↦ ?_
  split
  · rename_i c2 alphas beta hrr
    obtain ⟨hv2, -, -⟩ := hr c2 alphas beta hrr
    refine alwaysOk_bind (commitS_at err g _ _) fun c2c hc2 ↦ ?_
    refine alwaysOk_bind (alwaysOk_lift _ (back_order_k _ _ _ _ _ _ _ _ _ _ _)) fun r' hr' ↦ ?_
    split
    · rename_i order point hrp
      have ho := hr' order point hrp
      subst ho
      have hv1' : (c1Shape trace.shape).Valid := by rw [hts]; exact hv1
      refine alwaysOk_bind (alwaysOk_lift _ (openingWith_at g hv1' (c1Shape_rate _) hc1 point)) fun o1 h1 ↦
        alwaysOk_bind (alwaysOk_lift _ (openingWith_at g hv2 (c2Shape_rate _ _) hc2 point)) fun o2 h2 ↦
        alwaysOk_bind (alwaysOk_lift _ (openingWith_at g hvf (setupShape_rate _) hf point)) fun o3 h3 ↦ ?_
      split
      · rename_i a1 a2 a3
        refine alwaysOk_pure fun o ho ↦ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl
        · exact h1 _ rfl
        · exact h2 _ rfl
        · exact h3 _ rfl
      · exact alwaysOk_throw _ _
    · exact alwaysOk_throw _ _
  · exact alwaysOk_throw _ _

/-! ## The calls -/

/-- **π1's honest prover's calls** at a reference shape, Keccak-f[1600] its Fiat–Shamir: `C1`'s and the setup's
commitments (`2^25` each), `C2`'s (`2^31`) and the three openings (`2^31` each). -/
def pi1Calls : Nat := 2 ^ 34

theorem cost_proveAll (shape : Shape) (hs : shape ∈ Security.Pi1.shapes) (programIv : Bytes)
    (program : Spec.KeccakVm.Program) (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    CostE (proveAll Frame.keccakPermutation Rpm.queryPermutation err shape programIv program publicInput witness)
      pi1Calls := by
  obtain ⟨hv1, hvf, hcf, hc1c, ho1⟩ := shapes_facts shape hs
  unfold proveAll
  split
  swap
  · exact costE_throw _ _
  rename_i trace htr
  have hts := phaseFacts.traceShape shape program publicInput witness trace htr
  have hti := phaseFacts.traceIn shape program publicInput witness trace htr
  have h1 : CostE (commitS Rpm.queryPermutation err (c1Shape trace.shape) (c1Words trace (qflockOf trace))) (2 ^ 25) :=
    costE_mono (commitS_cost err _ _) (by rw [hts]; exact hc1c)
  have h2 : CostE (commitS Rpm.queryPermutation err (setupShape shape) (setupWords program shape)) (2 ^ 25) :=
    costE_mono (commitS_cost err _ _) hcf
  refine costE_mono (a := 2 ^ 25 + (2 ^ 25 + (0 + (0 + (2 ^ 31 + (0 + (2 ^ 31 + (2 ^ 31 + (2 ^ 31 + 0)))))))))
    (costE_bind h1 fun c1 ↦ costE_bind h2 fun f ↦ ?_) (by unfold pi1Calls; norm_num)
  rw [seedOf_k]
  refine costE_bind (costE_lift (liftI_cost _)) fun seed ↦ ?_
  refine costE_bind_always (costE_lift (by rw [front_k]; exact liftI_cost _))
    (alwaysOk_lift _ (front_c2Valid_k shape hs program publicInput trace _ _ _ hti)) fun r hr ↦ ?_
  split
  swap
  · exact costE_throw _ _
  rename_i c2 alphas beta hrr
  obtain ⟨hv2, hcc2, hoc2⟩ := hr c2 alphas beta hrr
  refine costE_bind (costE_mono (commitS_cost err _ _) hcc2) fun c2c ↦ ?_
  refine costE_bind_always (costE_lift (by rw [back_k]; exact liftI_cost _))
    (alwaysOk_lift _ (back_order_k _ _ _ _ _ _ _ _ _ _ _)) fun r' hr' ↦ ?_
  split
  swap
  · exact costE_throw _ _
  rename_i order point hrp
  have ho := hr' order point hrp
  subst ho
  have hv1' : (c1Shape trace.shape).Valid := by rw [hts]; exact hv1
  refine costE_bind (costE_mono (costE_lift (openingWith_cost hv1' c1 point)) (by rw [hts]; exact ho1)) fun o1 ↦
    costE_bind (costE_mono (costE_lift (openingWith_cost hv2 c2c point)) hoc2) fun o2 ↦
    costE_bind (costE_mono (costE_lift (openingWith_cost hvf f point)) (setup_open_le shape hs)) fun o3 ↦ ?_
  split
  · exact costE_pure _ _
  · exact costE_throw _ _

end Walk

/-! ## `Pi1Honest` -/

/-- A staged run's outcome as an option, on every path: what holds of its values holds of the option's. -/
theorem always_toOption {α : Type} {x : ExceptT Fail Rpm.Comp α} {P : α → Prop} (h : AlwaysOk x P) :
    Always (Except.toOption <$> x.run) fun o ↦ ∀ a, o = some a → P a := by
  rw [map_eq_bind_pure_comp]
  refine PcsUse.always_bind h fun r hr a ha ↦ ?_
  rcases r with e | v
  · cases ha
  · cases ha; exact hr _ rfl

/-- **π1's honest prover through a monad morphism** (`proveWith_eq`, `proveAll_natural`). -/
theorem proveWith_natural' {m n : Type → Type} [Monad m] [Monad n] [LawfulMonad m] [LawfulMonad n]
    (φ : ∀ {α : Type}, m α → n α) (hpure : ∀ {α : Type} (a : α), φ (pure a) = pure a)
    (hbind : ∀ {α β : Type} (x : m α) (f : α → m β), φ (x >>= f) = φ x >>= fun a ↦ φ (f a))
    (fs pcs : KeccakState → m KeccakState) (shape : Shape) (programIv : Bytes) (program : Spec.KeccakVm.Program)
    (publicInput : Bytes) (witness : Spec.KeccakVm.Witness) :
    φ (Spec.Pi1.proveWith fs pcs shape programIv program publicInput witness) =
      Spec.Pi1.proveWith (fun x ↦ φ (fs x)) (fun x ↦ φ (pcs x)) shape programIv program publicInput witness := by
  rw [proveWith_eq fs pcs (id : Fail → Fail), proveWith_eq _ _ (id : Fail → Fail), map_eq_bind_pure_comp, hbind,
    proveAll_natural @φ hpure hbind, map_eq_bind_pure_comp]
  exact bind_congr fun _ ↦ hpure _

/-- **π1-rec4's honest prover gives the recursion what it takes**, from π1's completeness (`Pi1.Complete`). -/
theorem pi1Honest : Pi1Honest where
  natural := fun φ hpure hbind ↦ proveWith_natural' φ hpure hbind
  cost := by
    intro shape hs programIv program publicInput witness
    rw [proveWith_eq _ _ (id : Fail → Fail), map_eq_bind_pure_comp, ← Nat.add_zero (2 ^ 34)]
    exact Membership.Soundness.cost_bind (cost_proveAll id shape hs programIv program publicInput witness)
      fun _ ↦ trivial
  three := by
    intro shape programIv program publicInput witness
    rw [proveWith_eq _ _ (id : Fail → Fail)]
    exact always_toOption (alwaysOk_proveAll_three id _ shape programIv program publicInput witness)
  accepted := by
    intro g shape hs programIv program publicInput witness proof h
    have e : liftI (Spec.Pi1.proveWith keccakPerm (fun x ↦ (pure (g x) : Id KeccakState)) shape programIv program
        publicInput witness) =
        Spec.Pi1.proveWith Frame.keccakPermutation (pcsAt g) shape programIv program publicInput witness :=
      proveWith_natural' (n := Rpm.Comp) (fun {_} x ↦ liftI x) liftI_pure liftI_bind _ _ _ _ _ _ _
    have h3 := always_toOption (alwaysOk_proveAll_three id (pcsAt g) shape programIv program publicInput witness)
    have hg := always_toOption (alwaysOk_proveAll_good id g shape hs programIv program publicInput witness)
    rw [← proveWith_eq, ← e] at h3 hg
    exact ⟨h3 proof h, fun o ho ↦ hg proof h o ho⟩

end Recursion.Complete

end

/-- info: 'Recursion.Complete.pi1Honest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Recursion.Complete.pi1Honest
