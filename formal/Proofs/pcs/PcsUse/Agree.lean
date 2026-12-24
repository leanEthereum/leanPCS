-- New here: on a capacity-fresh transcript the forward answers are a function, and leanPCS's honest commitment,
-- opening and verifier run computed in a recorded game return what they return in `Id` at that function.
module

public import PcsUse.Sponge
public import PcsUse.FrameRpm
public import LeanVM.Pcs.Zk.WithHash
public import LeanVM.Pcs.Complete.Deterministic

/-!
# Honest commitments and openings on a capacity-fresh transcript

A transcript whose replay is capacity-fresh (`¬ CapBad T`) answers each forward query by one state: its forward
answers agree with a function (`exists_fwdAgree`). A computation of the model run with its forward answers given by a
function `f` is `evalF f` (coins and inverse calls give none). Recorded, a computation returns, on a transcript whose
forward answers agree with `f`, the value `evalF f` gives (`always_recorded_evalF`).

leanPCS's commitment, opening and verifier run (`LeanPcs.Prover.commitH`, `LeanPcs.Prover.proveH`,
`LeanPcs.verifyFoldsH`) at SHAKE256-320 over the model's `π` make only forward calls, and `evalF f` of them is their run
in `Id` over `f` (the monad morphisms `evalF f` and `Id` into `Option`): so in a recorded game they return their run in
`Id` over any function agreeing with the transcript (`always_recorded_commitH_agree`, `always_recorded_proveH_agree`,
`always_recorded_verifyFoldsH_agree`). In `Id`, on a valid shape, the commitment is made (`commitH_id_isSome`) and
the verifier accepts the honest opening (`verifyFoldsH_id_proveH`, from `LeanPcs.Complete.verifyFoldsWith_prove`).
-/

@[expose] public section

namespace PcsUse

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanPcs
open LeanVM.Prover (grindTries)
open Security.Frame (recorded)

/-! ## Forward answers agreeing with a function -/

/-- **The transcript's forward answers agree with `f`.** -/
def FwdAgree (f : KeccakState → KeccakState) (T : PermutationTranscript) : Prop :=
  ∀ x y, (Common.PermutationQuery.forward x, y) ∈ T → f x = y

/-- Fewer entries, still agreeing. -/
theorem FwdAgree.mono {f : KeccakState → KeccakState} {T T' : PermutationTranscript} (h : ∀ e ∈ T, e ∈ T')
    (hf : FwdAgree f T') : FwdAgree f T :=
  fun x y hxy ↦ hf x y (h _ hxy)

/-- Edges with distinct sources. -/
def Functional (E : List (SpSt × SpSt)) : Prop :=
  ∀ x y y', (x, y) ∈ E → (x, y') ∈ E → y = y'

theorem functional_cons {E : List (SpSt × SpSt)} (hF : Functional E) {x a : SpSt} (hx : ∀ y, (x, y) ∉ E) :
    Functional ((x, a) :: E) := by
  intro u y y' h1 h2
  rcases List.mem_cons.mp h1 with e1 | m1 <;> rcases List.mem_cons.mp h2 with e2 | m2
  · exact (Prod.mk.inj e1).2.trans (Prod.mk.inj e2).2.symm
  · exact absurd ((Prod.mk.inj e1).1 ▸ m2) (hx y')
  · exact absurd ((Prod.mk.inj e2).1 ▸ m1) (hx y)
  · exact hF u y y' m1 m2

/-- **A good step keeps the edges' sources distinct.** -/
theorem functional_replayStep {σ : SimSt} (hF : Functional σ.edges) {e : SpQuery × SpSt}
    (he : ¬ CapStep σ e) : Functional (Common.replayStep σ e).edges := by
  obtain ⟨q, a⟩ := e
  cases q with
  | inverse y =>
    rcases hy : Common.inverseLookup σ.edges y with _ | x'
    · have hfr : ¬ (a.2 ∈ capsOf σ ∨ a.2 = y.2) := by simpa [CapStep, hy] using he
      rw [replayStep_inverse_none a hy]
      exact functional_cons hF fun y' h ↦ hfr (Or.inl (mem_capsOf_of_edge h).1)
    · rw [replayStep_inverse_some a hy]
      exact hF
  | forward x =>
    rcases hx : Common.forwardLookup σ.edges x with _ | z
    · have hn : ∀ y, (x, y) ∉ σ.edges := fun y h ↦
        Common.fwdLookup_eq_none_iff.mp hx (List.mem_map.mpr ⟨(x, y), h, rfl⟩)
      rcases hch : Common.chainOf σ.chains x with _ | ⟨s, β⟩
      · rw [replayStep_forward_unrooted' a hx hch]
        exact functional_cons hF hn
      · rw [replayStep_forward_rooted a hx hch]
        exact functional_cons hF hn
    · rw [replayStep_forward_some a hx]
      exact hF

/-- **A capacity-fresh log replays to edges with distinct sources.** -/
theorem functional_of_capFree {L : SimLog} (h : CapFree L) : Functional (Common.replay pcsKit.iv L).edges := by
  induction L using List.reverseRecOn with
  | nil =>
    intro x y y' h1
    simp [Common.replay, Common.SimState.init] at h1
  | append_singleton L e ih =>
    obtain ⟨hL, he⟩ := capFree_append h
    rw [replay_append]
    exact functional_replayStep (ih hL) he

/-- **A capacity-fresh transcript's forward answers agree with a function.** -/
theorem exists_fwdAgree {T : PermutationTranscript} (h : ¬ CapBad T) : ∃ f, FwdAgree f T := by
  have hc : CapFree (T.map pcsKit.entryTo) := not_not.mp h
  refine ⟨fun x ↦ pcsKit.state.symm ((Common.forwardLookup
    (Common.replay pcsKit.iv (T.map pcsKit.entryTo)).edges (pcsKit.state x)).getD (pcsKit.state x)), ?_⟩
  intro x y hxy
  have hm : (Common.PermutationQuery.forward (pcsKit.state x), pcsKit.state y) ∈ T.map pcsKit.entryTo :=
    List.mem_map.mpr ⟨_, hxy, rfl⟩
  have he := edge_of_capFree hc hm
  show pcsKit.state.symm ((Common.forwardLookup
    (Common.replay pcsKit.iv (T.map pcsKit.entryTo)).edges (pcsKit.state x)).getD (pcsKit.state x)) = y
  rcases hl : Common.forwardLookup (Common.replay pcsKit.iv (T.map pcsKit.entryTo)).edges (pcsKit.state x)
    with _ | z
  · exact absurd (List.mem_map.mpr ⟨_, he, rfl⟩) (Common.fwdLookup_eq_none_iff.mp hl)
  · have hz := functional_of_capFree hc _ _ _ (Common.mem_of_fwdLookup_eq_some hl) he
    rw [Option.getD_some, hz, Equiv.symm_apply_apply]

/-! ## A computation at a function -/

/-- The answers of `f`: a forward call `π x` is `f x`; a coin or an inverse call, none. -/
def fwdAnswer (f : KeccakState → KeccakState) : (q : Rpm.Query) → Option q.Answer
  | .permutation (.forward x) => some (f x)
  | _ => none

/-- **A computation of the model at `f`**: its forward calls answered by `f`; none if it flips a coin or calls
`π⁻¹`. -/
def evalF (f : KeccakState → KeccakState) {α : Type} (c : Rpm.Comp α) : Option α :=
  c.interp (fwdAnswer f)

theorem evalF_bind (f : KeccakState → KeccakState) {α β : Type} (x : Rpm.Comp α) (g : α → Rpm.Comp β) :
    evalF f (x >>= g) = evalF f x >>= fun a ↦ evalF f (g a) := by
  unfold evalF
  rw [Rpm.Free.bind_def, Rpm.Free.interp_bind]

/-- Every path of a computation ends in a value with each `P i`: with all. -/
theorem always_forall {α ι : Type} {P : ι → α → Prop} :
    ∀ {c : Rpm.Comp α}, (∀ i, Always c (P i)) → Always c fun a ↦ ∀ i, P i a
  | .pure _, h => fun i ↦ h i
  | .query _ k, h => fun r ↦ always_forall (c := k r) fun i ↦ h i r

/-- **A recorded computation returns its value at `f`** on a transcript whose forward answers agree with `f`. -/
theorem always_recorded_evalF (f : KeccakState → KeccakState) {α : Type} :
    ∀ c : Rpm.Comp α, Always (recorded c) fun p ↦
      FwdAgree f (commitQueries p.2) → ∀ a, evalF f c = some a → p.1 = a
  | .pure a => by
    show Always (recorded (pure a : Rpm.Comp α)) _
    rw [recorded_pure]
    intro _ a' h
    exact Option.some.inj h
  | .query q k => by
    show Always (recorded (Rpm.Free.ask q >>= k)) _
    rw [recorded_ask_bind]
    refine always_bind (P := fun _ ↦ True) (fun _ ↦ trivial) fun r _ ↦ ?_
    refine always_map ((always_recorded_evalF f (k r)).mono fun p hp hagree a ha ↦ ?_)
    have ht : FwdAgree f (commitQueries p.2) :=
      hagree.mono fun _ he ↦ mem_commitQueries_append_right he
    have hq : evalF f (Rpm.Free.query q k) = fwdAnswer f q >>= fun r ↦ evalF f (k r) := rfl
    rw [hq] at ha
    rcases q with n | (x | y)
    · cases ha
    · have hfx : f x = r := hagree x r (mem_commitQueries_append_left (by simp [commitQueries]))
      subst hfx
      exact hp ht a ha
    · cases ha

/-- **A recorded computation whose value at every `f` is `v f`** returns `v f` on a transcript agreeing with `f`. -/
theorem always_recorded_agree {α : Type} (c : Rpm.Comp α) (v : (KeccakState → KeccakState) → α)
    (hv : ∀ f, evalF f c = some (v f)) :
    Always (recorded c) fun p ↦ ∀ f, FwdAgree f (commitQueries p.2) → p.1 = v f :=
  always_forall fun f ↦ (always_recorded_evalF f c).mono fun _ hp ha ↦ hp ha _ (hv f)

/-! ## leanPCS's computations at a function -/

/-- `Id` into `Option`, as a monad morphism. -/
theorem idSome_bind {α β : Type} (x : Id α) (g : α → Id β) :
    (some (x >>= g).run : Option β) = some x.run >>= fun a ↦ some (g a).run := rfl

theorem evalF_shake (f : KeccakState → KeccakState) (data : Bytes) :
    evalF f (shake256_320With Rpm.queryPermutation data) = some (shake256_320With (M := Id) f data).run := by
  rw [LeanPcs.Natural.shake256_320With_natural (fun x ↦ evalF f x) (fun _ ↦ rfl) (fun x g ↦ evalF_bind f x g)]
  exact (LeanPcs.Natural.shake256_320With_natural (m := Id) (n := Option) (fun x ↦ some x.run) (fun _ ↦ rfl)
    (fun x g ↦ idSome_bind x g) f data).symm

theorem evalF_shake_fun (f : KeccakState → KeccakState) :
    (fun x ↦ evalF f (shake256_320With Rpm.queryPermutation x)) =
      fun x ↦ some (shake256_320With (M := Id) f x).run :=
  funext (evalF_shake f)

theorem evalF_commitH (f : KeccakState → KeccakState) (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    evalF f (LeanPcs.Prover.commitH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation shape words) =
      some (LeanPcs.Prover.commitH (M := Id) (shake256_320With (M := Id) f) f shape words).run := by
  rw [LeanPcs.Prover.commitH_natural (fun x ↦ evalF f x) (fun _ ↦ rfl) (fun x g ↦ evalF_bind f x g),
    evalF_shake_fun]
  exact (LeanPcs.Prover.commitH_natural (m := Id) (n := Option) (fun x ↦ some x.run) (fun _ ↦ rfl)
    (fun x g ↦ idSome_bind x g) (shake256_320With (M := Id) f) f shape words).symm

theorem evalF_proveH (f : KeccakState → KeccakState) {shape : LeanPcs.Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    evalF f (LeanPcs.Prover.proveH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation committed point
        fuel) =
      some (LeanPcs.Prover.proveH (M := Id) (shake256_320With (M := Id) f) f committed point fuel).run := by
  rw [LeanPcs.Prover.proveH_natural (fun x ↦ evalF f x) (fun _ ↦ rfl) (fun x g ↦ evalF_bind f x g),
    evalF_shake_fun]
  exact (LeanPcs.Prover.proveH_natural (m := Id) (n := Option) (fun x ↦ some x.run) (fun _ ↦ rfl)
    (fun x g ↦ idSome_bind x g) (shake256_320With (M := Id) f) f committed point fuel).symm

theorem evalF_verifyFoldsH (f : KeccakState → KeccakState) (shape : LeanPcs.Shape) (commitment : Commitment)
    (claim : PcsClaim shape.n) (proof : Proof) :
    evalF f (LeanPcs.verifyFoldsH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation shape commitment
        claim proof) =
      some (LeanPcs.verifyFoldsH (M := Id) (shake256_320With (M := Id) f) f shape commitment claim proof).run := by
  rw [LeanPcs.verifyFoldsH_natural (fun x ↦ evalF f x) (fun _ ↦ rfl) (fun x g ↦ evalF_bind f x g),
    evalF_shake_fun]
  exact (LeanPcs.verifyFoldsH_natural (m := Id) (n := Option) (fun x ↦ some x.run) (fun _ ↦ rfl)
    (fun x g ↦ idSome_bind x g) (shake256_320With (M := Id) f) f shape commitment claim proof).symm

/-- **The commitment computed in a game** is its run in `Id` over any function agreeing with the transcript. -/
theorem always_recorded_commitH_agree (shape : LeanPcs.Shape) (words : Vector K (2 ^ shape.n)) :
    Always (recorded (LeanPcs.Prover.commitH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation shape
        words)) fun p ↦ ∀ f, FwdAgree f (commitQueries p.2) →
          p.1 = (LeanPcs.Prover.commitH (M := Id) (shake256_320With (M := Id) f) f shape words).run :=
  always_recorded_agree _ _ fun f ↦ evalF_commitH f shape words

/-- **The opening computed in a game** is its run in `Id` over any function agreeing with the transcript. -/
theorem always_recorded_proveH_agree {shape : LeanPcs.Shape} (committed : Prover.Committed shape)
    (point : Vector E shape.n) (fuel : Nat) :
    Always (recorded (LeanPcs.Prover.proveH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation committed
        point fuel)) fun p ↦ ∀ f, FwdAgree f (commitQueries p.2) →
          p.1 = (LeanPcs.Prover.proveH (M := Id) (shake256_320With (M := Id) f) f committed point fuel).run :=
  always_recorded_agree _ _ fun f ↦ evalF_proveH f committed point fuel

/-- **The verifier's run computed in a game** is its run in `Id` over any function agreeing with the transcript. -/
theorem always_recorded_verifyFoldsH_agree (shape : LeanPcs.Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (proof : Proof) :
    Always (recorded (LeanPcs.verifyFoldsH (shake256_320With Rpm.queryPermutation) Rpm.queryPermutation shape
        commitment claim proof)) fun p ↦ ∀ f, FwdAgree f (commitQueries p.2) →
          p.1 = (LeanPcs.verifyFoldsH (M := Id) (shake256_320With (M := Id) f) f shape commitment claim proof).run :=
  always_recorded_agree _ _ fun f ↦ evalF_verifyFoldsH f shape commitment claim proof

/-! ## In `Id`: the commitment is made and its honest opening accepted -/

/-- **On a valid shape the commitment is made**, over any function. -/
theorem commitH_id_isSome {shape : LeanPcs.Shape} (hs : shape.Valid) (f : KeccakState → KeccakState)
    (words : Vector K (2 ^ shape.n)) :
    (LeanPcs.Prover.commitH (M := Id) (shake256_320With (M := Id) f) f shape words).run.isSome := by
  obtain ⟨first, rest, hl, -⟩ := LeanPcs.Complete.exists_ladder hs
  rw [← LeanPcs.Prover.commit_eq_commitH, LeanPcs.Complete.commit_eq f hl words]
  rfl

/-- **On a valid shape the verifier accepts the honest opening**, over any function. -/
theorem verifyFoldsH_id_proveH {shape : LeanPcs.Shape} (hs : shape.Valid) (f : KeccakState → KeccakState)
    (words : Vector K (2 ^ shape.n)) {c : Prover.Committed shape}
    (hc : (LeanPcs.Prover.commitH (M := Id) (shake256_320With (M := Id) f) f shape words).run = some c)
    (point : Vector E shape.n) {proof : Proof}
    (hp : (LeanPcs.Prover.proveH (M := Id) (shake256_320With (M := Id) f) f c point grindTries).run = some proof) :
    ∃ folds, (LeanPcs.verifyFoldsH (M := Id) (shake256_320With (M := Id) f) f shape c.commitment (c.claimAt point)
      proof).run = some folds := by
  obtain ⟨folds, h⟩ := LeanPcs.Complete.verifyFoldsWith_prove f hs words
    (by rw [LeanPcs.Prover.commit_eq_commitH]; exact hc) point
    (by rw [LeanPcs.Prover.prove_eq_proveH]; exact hp)
  refine ⟨folds, ?_⟩
  rw [← LeanPcs.verifyFoldsWith_eq_verifyFoldsH]
  exact h

end PcsUse

/-- info: 'PcsUse.exists_fwdAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.exists_fwdAgree

/-- info: 'PcsUse.always_recorded_commitH_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.always_recorded_commitH_agree

/-- info: 'PcsUse.always_recorded_proveH_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.always_recorded_proveH_agree

/-- info: 'PcsUse.always_recorded_verifyFoldsH_agree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.always_recorded_verifyFoldsH_agree

/-- info: 'PcsUse.commitH_id_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.commitH_id_isSome

/-- info: 'PcsUse.verifyFoldsH_id_proveH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PcsUse.verifyFoldsH_id_proveH

end
