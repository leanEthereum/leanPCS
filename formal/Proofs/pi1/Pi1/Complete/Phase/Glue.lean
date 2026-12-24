-- New here: from the deterministic core to π1-rec4's completeness.
module

public import Pi1.Complete.Phase.Facts
public import Pi1.Complete.Residual
public import Pi1.Complete.NaturalProver
public import PcsUse.Claim

/-!
# From the deterministic core to completeness

* **At a function** (`atG`): a computation of the model run with `π` answered by `g`; it commutes with the prover's
  phases (`front_atG`, `back_atG`, by their naturality), and what holds on every path holds there (`always_atG`). So
  the writer at `g` makes `C2` by `c2Of` and claims in the order `C1`, `C2`, the setup.
* **The openings at a function verify there** (`openingWith_verifies`: leanPCS's honest opening,
  `LeanPcs.Complete.verifyFoldsWith_prove`), at valid shapes: every opening of an honest proof at `g` is accepted at
  `g` (`proveAt_openings`).
* **`coreAccepts_of_coreFacts`**: `CoreFacts → CoreAccepts`; so **`completeness_of_coreFacts`**:
  `Security.Pi1.Completeness` from `CoreFacts Bad` and `BadBound Bad badBound2`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Pi1.Complete

open LeanVM.Parameters LeanVM.Semantics Spec Spec.Pi1 Spec.Pi1.Prover Security.Pi1
open PcsUse (Always always_bind always_pure)
open Membership.Completeness (mergeE)

/-! ## At a function -/

/-- The model's queries answered at `g`: `π` by `g`, `π⁻¹` and the coins by anything. -/
def answerAt (g : KeccakState → KeccakState) : (q : Rpm.Query) → Id q.Answer
  | .coin _ => (0 : Fin _)
  | .permutation (.forward x) => g x
  | .permutation (.inverse y) => y

/-- **A computation of the model at `g`.** -/
def atG (g : KeccakState → KeccakState) {α : Type} (c : Rpm.Comp α) : Id α := c.interp (answerAt g)

theorem atG_pure (g : KeccakState → KeccakState) {α : Type} (a : α) : atG g (pure a : Rpm.Comp α) = pure a := rfl

theorem atG_bind (g : KeccakState → KeccakState) {α β : Type} (x : Rpm.Comp α) (f : α → Rpm.Comp β) :
    atG g (x >>= f) = atG g x >>= fun a ↦ atG g (f a) := by
  unfold atG
  rw [Rpm.Free.bind_def, Rpm.Free.interp_bind]

theorem atG_queryPermutation (g : KeccakState → KeccakState) :
    (fun x ↦ atG g (Rpm.queryPermutation x)) = fun x ↦ (pure (g x) : Id KeccakState) := rfl

/-- **What holds on every path holds at `g`.** -/
theorem always_atG (g : KeccakState → KeccakState) {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → P (Id.run (atG g c))
  | .pure _, h => h
  | .query q k, h => always_atG g (c := k (answerAt g q)) (h _)

/-- The writer before `C2`'s commitment at `g`. -/
theorem front_atG (g : KeccakState → KeccakState) (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace)
    (z : Array K) (c1 : LeanPcs.Commitment) (ch : KeccakChannel) :
    (front (fun x ↦ pure (g x)) shape program trace z c1).run ch =
      atG g ((front Rpm.queryPermutation shape program trace z c1).run ch) := by
  exact (front_natural (fun {_} x ↦ atG g x) (atG_pure g) (atG_bind g) Rpm.queryPermutation shape program trace z
    c1 ch).symm

/-- The writer after `C2`'s commitment at `g`. -/
theorem back_atG (g : KeccakState → KeccakState) (shape : Shape) (seed publicInput : Bytes) (trace : Trace)
    (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (ch : KeccakChannel) :
    (back (fun x ↦ pure (g x)) shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch =
      atG g ((back Rpm.queryPermutation shape seed publicInput trace c1w fw c2 alphas beta c2com).run ch) := by
  exact (back_natural (fun {_} x ↦ atG g x) (atG_pure g) (atG_bind g) Rpm.queryPermutation shape seed publicInput
    trace c1w fw c2 alphas beta c2com ch).symm

/-- **At `g`, `C2` comes from `c2Of`.** -/
theorem front_c2_at (g : KeccakState → KeccakState) (shape : Shape) (program : Spec.KeccakVm.Program) (trace : Trace)
    (z : Array K) (c1 : LeanPcs.Commitment) (ch : KeccakChannel) {c2 : C2Data} {alphas : List E} {beta : E}
    (h : (Id.run ((front (m := Id) (fun x ↦ pure (g x)) shape program trace z c1).run ch)).1 =
      some (c2, alphas, beta)) :
    ∃ a b γ, c2Of trace program z a b γ = some c2 := by
  rw [front_atG] at h
  exact always_atG g (front_c2 shape program trace z c1 ch) c2 alphas beta h

/-- **At `g`, the claims are in the order `C1`, `C2`, the setup.** -/
theorem back_order_at (g : KeccakState → KeccakState) (shape : Shape) (seed publicInput : Bytes) (trace : Trace)
    (c1w fw : Array K) (c2 : C2Data) (alphas : List E) (beta : E) (c2com : LeanPcs.Commitment) (ch : KeccakChannel)
    {order : List Commitment} {point : List E}
    (h : (Id.run ((back (m := Id) (fun x ↦ pure (g x)) shape seed publicInput trace c1w fw c2 alphas beta c2com).run
      ch)).1 =
      some (order, point)) : order = [.c1, .c2, .setup] := by
  rw [back_atG] at h
  exact always_atG g (back_order shape seed publicInput trace c1w fw c2 alphas beta c2com ch) order point h

/-! ## The openings at a function -/

/-- **An honest opening at `g` is accepted at `g`**, at a valid shape. -/
theorem openingWith_verifies (g : KeccakState → KeccakState) {shape : LeanPcs.Shape} (hv : shape.Valid)
    (hr : shape.logInvRate = Frame.logInvRate) {words : Vector K (2 ^ shape.n)} {c : LeanPcs.Prover.Committed shape}
    (hc : LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape words = some c) (point : List E)
    {o : Bytes × Bytes} (ho : openingWith (m := Id) (fun x ↦ pure (g x)) c point = some o) :
    Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Frame.logInvRate o.1 o.2) = true := by
  unfold openingWith at ho
  dsimp only at ho
  generalize hp : LeanPcs.Prover.prove (M := Id) (fun x ↦ pure (g x)) c (pointVector point shape.n) = op at ho
  rcases op with _ | proof
  · replace ho : (none : Option (Bytes × Bytes)) = some o := ho
    cases ho
  · replace ho : some (LeanPcs.claimBytes shape c.commitment (c.claimAt (pointVector point shape.n)), proof) =
      some o := ho
    have ho' := (Option.some.inj ho).symm
    subst ho'
    obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove (fun x ↦ pure (g x)) hv words hc _ hp
    unfold LeanPcs.verifyBytesWith
    rw [← hr, PcsUse.decodeClaim_claimBytes hv]
    simp only [LeanPcs.verifyWith]
    show (LeanPcs.verifyFoldsWith (M := Id) (fun x ↦ pure (g x)) shape c.commitment _ proof).isSome = true
    rw [hf]
    rfl

/-! ## The honest proof's openings at a function -/

/-- Every value of a staged computation in `Id` satisfies `P`. -/
def OkIs {ε α : Type} (x : ExceptT ε Id α) (P : α → Prop) : Prop := ∀ a, x.run = .ok a → P a

theorem okIs_bind {ε α β : Type} {x : ExceptT ε Id α} {f : α → ExceptT ε Id β} {Q : α → Prop} {P : β → Prop}
    (hx : OkIs x Q) (hf : ∀ a, Q a → OkIs (f a) P) : OkIs (x >>= f) P := fun b hb ↦ by
  rw [ExceptT.run_bind] at hb
  rcases h : x.run with e' | a
  · rw [h] at hb
    cases hb
  · rw [h] at hb
    exact hf a (hx a h) b hb

theorem okIs_pure {ε α : Type} {a : α} {P : α → Prop} (h : P a) : OkIs (pure a : ExceptT ε Id α) P := fun b hb ↦ by
  cases hb
  exact h

theorem okIs_throw {ε α : Type} (e : ε) (P : α → Prop) : OkIs (throw e : ExceptT ε Id α) P := fun _ hb ↦ by
  cases hb

theorem okIs_liftM {ε α : Type} (x : Id α) : OkIs (liftM x : ExceptT ε Id α) fun a ↦ a = Id.run x := fun _ hb ↦ by
  cases hb
  rfl

theorem okIs_commitS {ε : Type} (g : KeccakState → KeccakState) (err : Fail → ε) (shape : LeanPcs.Shape)
    (w : Vector K (2 ^ shape.n)) :
    OkIs (commitS (m := Id) (fun x ↦ pure (g x)) err shape w) fun c ↦
      LeanPcs.Prover.commit (M := Id) (fun x ↦ pure (g x)) shape w = some c := by
  unfold commitS someOrS
  refine okIs_bind (okIs_liftM _) fun o ho ↦ ?_
  rcases o with _ | c
  · exact okIs_throw _ _
  · exact okIs_pure ho.symm

/-- **Every opening of the honest proof at `g` is accepted at `g`.** -/
theorem proveAll_openings (g : KeccakState → KeccakState) (deployment : Deployment) (hd : deployment.shape ∈ shapes)
    (choice : CompletenessChoice) :
    OkIs (proveAll (m := Id) (fun x ↦ pure (g x)) (fun x ↦ pure (g x)) (failOut choice) deployment.shape
        deployment.programIv deployment.program choice.publicInput choice.witness)
      fun proof ↦ ∀ o ∈ proof.openings,
        Id.run (LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Frame.logInvRate o.1 o.2) = true := by
  obtain ⟨hv1, hvf, -, -, -⟩ := shapes_facts _ hd
  unfold proveAll
  split
  rotate_left
  · exact okIs_throw _ _
  rename_i trace ht
  have hin := traceIn_of_traceOf ht
  have hv1' : (c1Shape trace.shape).Valid := by rw [c1Shape_traceOf ht]; exact hv1
  refine okIs_bind (okIs_commitS _ _ _ _) fun c1 hc1 ↦ okIs_bind (okIs_commitS _ _ _ _) fun f hf ↦
    okIs_bind (okIs_liftM _) fun seed _ ↦ okIs_bind (okIs_liftM _) fun r hr ↦ ?_
  rcases r with ⟨_ | ⟨c2, alphas, beta⟩, ch⟩
  · exact okIs_throw _ _
  have hfr := congrArg Prod.fst hr.symm
  obtain ⟨a, b, γ, hc2⟩ := front_c2_at g deployment.shape deployment.program trace (qflockOf trace) c1.commitment
    (KeccakChannel.writer seed) hfr
  have hv2 : (c2Shape deployment.shape c2).Valid := by
    rw [c2Shape_of_c2Of hin hc2]
    exact (c2Shape_facts _ hd).1
  refine okIs_bind (okIs_commitS _ _ _ _) fun c2c hc2c ↦ okIs_bind (okIs_liftM _) fun r' hr' ↦ ?_
  rcases r' with ⟨_ | ⟨order, point⟩, ch'⟩
  · exact okIs_throw _ _
  have hord := back_order_at g deployment.shape seed choice.publicInput trace c1.words.toArray f.words.toArray c2
    alphas beta c2c.commitment ch (congrArg Prod.fst hr'.symm)
  dsimp only
  subst hord
  refine okIs_bind (okIs_liftM _) fun o1 ho1 ↦ okIs_bind (okIs_liftM _) fun o2 ho2 ↦
    okIs_bind (okIs_liftM _) fun o3 ho3 ↦ ?_
  rcases o1 with _ | a1 <;> rcases o2 with _ | a2 <;> rcases o3 with _ | a3 <;>
    try exact okIs_throw _ _
  refine okIs_pure fun o ho ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · exact openingWith_verifies g hv1' rfl hc1 point ho1.symm
  · exact openingWith_verifies g hv2 rfl hc2c point ho2.symm
  · exact openingWith_verifies g hvf rfl hf point ho3.symm

/-! ## The core, accepted -/

/-- `mapM` in `Id`. -/
theorem mapM_id {α β : Type} (f : α → Id β) : ∀ l : List α, Id.run (l.mapM f) = l.map fun a ↦ Id.run (f a)
  | [] => rfl
  | a :: l => by
    rw [List.mapM_cons, List.map_cons, ← mapM_id f l]
    rfl

/-- **The honest tail at `g`, when the core holds there**: accepted, or an opening refused. -/
theorem coreAccepts_of_coreFacts {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    (hC : CoreFacts Bad) : CoreAccepts Bad := by
  intro deployment hd g choice hv hb setup hs
  obtain ⟨herr, hok⟩ := hC deployment hd g choice hv hb
  have hrun : ∀ (x : ExceptT IOut Id Proof) (k : Proof → ExceptT IOut Id IOut),
      Id.run (mergeE <$> (x >>= k).run) = match x.run with
        | .ok proof => Id.run (mergeE <$> (k proof).run)
        | .error e => e := by
    intro x k
    rw [ExceptT.run_bind]
    rcases x.run with e | proof <;> rfl
  unfold tailG
  rw [hrun]
  rcases h : (proveAll (m := Id) (fun x ↦ pure (g x)) (fun x ↦ pure (g x)) (failOut choice) deployment.shape
      deployment.programIv deployment.program choice.publicInput choice.witness).run with e | proof
  · right
    obtain ⟨b1, b2, b3, hfail⟩ := herr e h
    obtain ⟨f, rfl, hf⟩ := errIs_proveAll _ _ _ _ _ _ _ _ e h
    cases hfail
    have hor := hf b1 b2 b3 rfl
    refine ⟨if b1 then 0 else if b2 then 1 else 2, b1, b2, b3, rfl, ?_⟩
    cases b1 <;> cases b2 <;> cases b3 <;> simp_all
  · left
    obtain ⟨setup', hs', hver, hwf⟩ := hok proof h
    have e : setup' = setup := Option.some.inj (hs'.symm.trans hs)
    subst e
    have hops := proveAll_openings g deployment hd choice proof h
    show acceptsG (m := Id) (fun x ↦ pure (g x)) deployment setup'.commitment
      ⟨choice.publicInput, proof.stream, proof.openings⟩ = true
    unfold acceptsG
    rw [show Spec.Pi1.verifyWith (m := Id) (fun x ↦ pure (g x)) deployment.shape setup'.commitment
      deployment.programIv choice.publicInput proof.stream = some (proof.openings.map Prod.fst) from hver]
    show (proof.openings.map Prod.fst == proof.openings.map Prod.fst &&
      (proof.openings.map Prod.fst).all Spec.Frame.wellFormed &&
      (Id.run (proof.openings.mapM fun (claim, pf) ↦
        LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Spec.Frame.logInvRate claim pf)).all id) = true
    rw [mapM_id, hwf]
    simp only [beq_self_eq_true, Bool.true_and, List.all_map, List.all_eq_true, Function.comp_apply, id_eq]
    intro o ho
    exact hops o ho

/-- **π1-rec4's completeness from the deterministic core** and the degenerate challenges' bound: everything else (the
staged run, the games, the three openings at `2^33` honest calls, the residual at a function) proved. -/
theorem completeness_of_coreFacts {Bad : (KeccakState → KeccakState) → Deployment → CompletenessChoice → Prop}
    (hC : CoreFacts Bad) (hB : BadBound Bad badBound2) : Security.Pi1.Completeness :=
  completeness_of_core' (coreAccepts_of_coreFacts hC) hB openingBounds proverCalls_le

end Pi1.Complete

end

/-- info: 'Pi1.Complete.coreAccepts_of_coreFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.coreAccepts_of_coreFacts

/-- info: 'Pi1.Complete.completeness_of_coreFacts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi1.Complete.completeness_of_coreFacts
