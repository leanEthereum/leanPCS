-- New here: one step of the hybrid over the requests, from the one-proof chain after a first phase.
module

public import Membership.Zk.Compose.Multi.Chain

/-!
# Several proofs: one step from the one-proof chain

The hybrid over the requests (`Chain.lean`) is generic in the honest prover. Here it is the prover of `hybW1`
(`maskedE`): the index committed, `W` and `T` committed in their layouts (`maskedCommitH`, `zkAttempts` attempts) and
opened by `zkProveStopH`, the tree hash a call of `H`; `none` where `hybW1` decides `false` without the distinguisher
(`W` or `T` refused at every attempt, `maskedA` returning `none`).

* `realGameE_envW_oeq`: `hybW1` after a first phase is the phase, `maskedA`, then the decision (`false` on a refusal).
* `hybW1_close`: from `EndClose`, `hybW1` and the ideal world are within `chainError N` after any first phase in
  scope (the chain of `Steps.lean`: `layout_close` for `W` and `T`, `boundaryEq`, `EndClose`).
* `abort_le`: a refusal has probability at most `chainError N` (the chain at the constant decision `true`).
* **`stepClose_of_end`**: `StepClose maskedE (2 · chainError)` from `EndClose`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
-- The layout is an instance of leanPCS's development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace Membership.Zk.Compose.Multi

open OracleComp OracleSpec OracleComp.ProgramLogic.Relational LeanVM LeanVM.Parameters LeanVM.Semantics
open LeanPcs LeanPcs.Zk.Masked Spec.Membership
open LeanVM.Prover (grindTries)
open Membership.Zk.W (wZkLayout)
open Membership.Zk.T (tZkLayout)
open scoped ENNReal

attribute [local instance] wZkLayout

/-! ## The prover of `hybW1` -/

/-- **`hybW1`'s prover** of a statement from a witness, as an environment's computation: `none` if `W` or `T` is
refused at every attempt, else its proof (`none` if it makes none). -/
noncomputable def maskedA (statement : Statement) (witness : Witness) : OracleComp ESpec (Option (Option Proof)) := do
  let (index, cols) ← prefixE witness
  let wMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (wDataVars + 2))))
  match ← @maskedCommitH wZkLayout _ _ envOps.hash envOps.perm wDataVars Spec.Frame.logInvRate (wDataOf cols)
      wMasks with
  | none => return none
  | some wCommitted =>
    let (alpha, ch) ← alphaE statement (indexComOf index) wCommitted.commitment
    let data := tDataAt statement cols alpha
    let tMasks ← liftE (Rpm.liftCoins (draws zkAttempts (uniformTable (tDataVars + 2))))
    match ← @maskedCommitH tZkLayout _ _ envOps.hash envOps.perm tDataVars Spec.Frame.logInvRate
        (tWordsOf data) tMasks with
    | none => return none
    | some tCommitted =>
      let (revealed, r) ← claimsE statement (indexComOf index) wCommitted.commitment tCommitted.commitment ch cols
      let wO ← @zkProveStopH wZkLayout _ _ envOps.hash envOps.perm _ _ wCommitted
        (match r with
          | some (_, claims) => wPointOf claims.witness.point
          | none => default) grindTries
      let iO ← indexOpenE index r
      let tO ← @zkProveStopH tZkLayout _ _ envOps.hash envOps.perm _ _ tCommitted
        (match r with
          | some (_, claims) => tPointOf claims.copy.point
          | none => default) grindTries
      return some (proofOfAll index data wCommitted.commitment tCommitted.commitment revealed r wO iO tO)

/-- **`hybW1`'s prover**, a refusal read as no proof. -/
noncomputable def maskedE (statement : Statement) (witness : Witness) : OracleComp ESpec (Option Proof) :=
  (fun o ↦ o.getD none) <$> maskedA statement witness

/-- The decision on `maskedA`'s result: `false` on a refusal. -/
noncomputable def orFalse (decide : Option Proof → OracleComp ESpec Bool) : Option (Option Proof) →
    OracleComp LSpec Bool
  | none => pure false
  | some p => embedE (decide p)

/-- `W`'s honest commitment as an environment's, in the game. -/
theorem embedE_maskedCommitHW {n : Nat} (logInvRate : Nat) (data : Vector K (@ZkLayout.dataLen wZkLayout n))
    (masks : List (Vector K (2 ^ (n + 2)))) :
    embedE (@maskedCommitH wZkLayout _ _ envOps.hash envOps.perm n logInvRate data masks) =
      @maskedCommitH wZkLayout _ _ lazyOps.hash lazyOps.perm n logInvRate data masks := by
  rw [@maskedCommitH_natural wZkLayout _ _ _ _ _ _ (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash, embedE_envOps_perm]

/-- `W`'s honest opening as an environment's, in the game. -/
theorem embedE_zkProveStopHW {n logInvRate : Nat} (committed : Prover.Committed ⟨n + 2, logInvRate⟩)
    (p : Vector E n) (fuel : Nat) :
    embedE (@zkProveStopH wZkLayout _ _ envOps.hash envOps.perm n logInvRate committed p fuel) =
      @zkProveStopH wZkLayout _ _ lazyOps.hash lazyOps.perm n logInvRate committed p fuel := by
  rw [@zkProveStopH_natural wZkLayout _ _ _ _ _ _ (fun {_} x ↦ embedE x) (fun a ↦ embedE_pure' a)
    (fun x f ↦ embedE_bind' x f), embedE_envOps_hash, embedE_envOps_perm]

section W

/-- **`hybW1` after a first phase** is the phase, `hybW1`'s prover, then the decision (`false` on a refusal), as the
game's output from every state. -/
theorem realGameE_envW_oeq (start : OracleComp ESpec Start) :
    OEq (realGameE (envWWith start))
      (embedE start >>= fun s ↦ embedE (maskedA s.1 s.2.1) >>= orFalse s.2.2) := by
  have hv : ZkLayout.Valid wDataVars Spec.Frame.logInvRate := ⟨rfl, rfl⟩
  simp only [realGameE, lazyOps_env, envWWith, maskedA, embedE_bind', embedE_pure', bind_assoc, pure_bind,
    embedE_liftE', hv, ↓reduceIte, embedE_maskedCommitHW, embedE_maskedCommitH]
  refine OEq.bind (REq.refl _) fun st ↦ ?_
  refine OEq.bind (REq.refl _) fun x ↦ ?_
  refine OEq.bind (REq.refl _) fun masks ↦ ?_
  refine OEq.bind (REq.refl _) fun m ↦ ?_
  rcases m with _ | wc
  · exact OEq.refl _
  · simp only [embedE_bind', bind_assoc, embedE_liftE', embedE_maskedCommitH]
    refine OEq.bind (REq.refl _) fun a ↦ ?_
    refine OEq.bind (REq.refl _) fun tm ↦ ?_
    refine OEq.bind (REq.refl _) fun m ↦ ?_
    rcases m with _ | tc
    · simp only [orFalse, embedE_pure', pure_bind]
      exact OEq.then_false _
    · simp only [orFalse, embedE_bind', embedE_pure', bind_assoc, pure_bind, embedE_zkProveStopHW,
        embedE_zkProveStopH]
      refine OEq.bind (REq.refl _) fun y ↦ ?_
      exact OEq.refl _

end W

/-! ## Up to a refusal -/

/-- **Two continuations that agree off a bad event of the prefix** give events within that event's probability, in
the game. -/
theorem runRom_bind_le {α : Type} (X : OracleComp LSpec α) (f g : α → OracleComp LSpec Bool) (B : α → Prop)
    (h : ∀ a, ¬ B a → f a = g a) :
    Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (X >>= f))}[b = true] ≤
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase) (X >>= g))}[b = true] +
        Pr{let a ← runRom (simulateQ (lazyImpl plainBase) X)}[B a] := by
  classical
  rw [runRom_eq_runR, runRom_eq_runR, runRom_eq_runR, prEvent_map, prEvent_map, prEvent_map, runR_bind, runR_bind,
    prEvent_bind_eq_tsum, prEvent_bind_eq_tsum, prEvent_eq_tsum_ite (runR X _ _), ← tsum_add]
  refine tsum_le_tsum fun z ↦ ?_
  by_cases hB : B z.1.1
  · simp only [hB, ↓reduceIte]
    calc _ ≤ Pr{let y ← runR X (Common.SimState.init Common.KState320.zero) ∅}[y = z] * 1 := by
          gcongr; apply prEvent_le_one
      _ ≤ _ := by rw [mul_one]; exact le_add_self
  · simp only [hB, ↓reduceIte, add_zero, h _ hB, le_refl]

/-! ## The chain after a first phase -/

/-- **The one-proof chain's error** after a first phase of `N` calls: `W`'s and `T`'s steps and the last step. -/
def chainError (N : Nat) : Rat := 2 * layoutError (N + envCalls) + endError N

theorem chainError_nonneg (N : Nat) : 0 ≤ chainError N := by
  unfold chainError
  have := layoutError_nonneg (N + envCalls)
  have := endError_nonneg N
  positivity

/-- A first phase in scope's budget, read on its value. -/
theorem startBudget_val {start : OracleComp ESpec GoodStart} {N : Nat}
    (h : StartBudget start (fun s ↦ s.1.2.2) N) : StartBudget (Subtype.val <$> start) (fun s ↦ s.2.2) N :=
  fun proof ↦ by simpa [map_eq_bind_pure_comp, bind_assoc] using h proof

/-- **`hybW1` and the ideal world after a first phase in scope** are within `chainError N`, given the last step. -/
theorem hybW1_close (hend : EndClose) (start : OracleComp ESpec GoodStart) (N : Nat)
    (hN : StartBudget start (fun s ↦ s.1.2.2) N)
    (hb : ∀ s ∈ support start, s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Pr{let b ← hybW1With (Subtype.val <$> start)}[b = true] ≤
        Pr{let b ← idealWith start}[b = true] + ENNReal.ofReal (chainError N) ∧
      Pr{let b ← idealWith start}[b = true] ≤
        Pr{let b ← hybW1With (Subtype.val <$> start)}[b = true] + ENNReal.ofReal (chainError N) := by
  have hbv : ∀ s ∈ support (Subtype.val <$> start), s.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
    intro s hs
    simp only [support_map, Set.mem_image] at hs
    obtain ⟨g, hg, rfl⟩ := hs
    exact hb g hg
  obtain ⟨hWc, hTc⟩ := envCost_holds _ N (startBudget_val hN) hbv
  have hW := @layout_close wZkLayout Membership.Zk.W.w_facts Membership.Zk.W.w_m2 Membership.Zk.W.w_rare
    Membership.Zk.W.w_layoutReq.2.2.2.2 _ _ hWc
  have hT := @layout_close tZkLayout Membership.Zk.T.t_facts Membership.Zk.T.t_m2 Membership.Zk.T.t_rare
    Membership.Zk.T.t_layoutReq.2.2.2.2 _ _ hTc
  have hB := boundaryEq (Subtype.val <$> start)
  have hE := hend start N hN
  have hl := layoutError_nonneg (N + envCalls)
  have he := endError_nonneg N
  have hsum : ENNReal.ofReal (layoutError (N + envCalls) : ℝ) + ENNReal.ofReal (layoutError (N + envCalls) : ℝ) +
      ENNReal.ofReal (endError N : ℝ) = ENNReal.ofReal (chainError N : ℝ) := by
    rw [ofReal_add_rat hl hl, ofReal_add_rat (add_nonneg hl hl) he, chainError, two_mul]
  constructor
  · calc _ ≤ Pr{let b ← hybW2With (Subtype.val <$> start)}[b = true] +
          ENNReal.ofReal (layoutError (N + envCalls) : ℝ) := hW.1
      _ ≤ Pr{let b ← hybT2With (Subtype.val <$> start)}[b = true] +
          ENNReal.ofReal (layoutError (N + envCalls) : ℝ) + ENNReal.ofReal (layoutError (N + envCalls) : ℝ) := by
          rw [hB]; gcongr; exact hT.1
      _ ≤ Pr{let b ← idealWith start}[b = true] + ENNReal.ofReal (endError N : ℝ) +
          ENNReal.ofReal (layoutError (N + envCalls) : ℝ) + ENNReal.ofReal (layoutError (N + envCalls) : ℝ) := by
          gcongr; exact hE.1
      _ = _ := by rw [← hsum]; ring
  · calc _ ≤ Pr{let b ← hybT2With (Subtype.val <$> start)}[b = true] + ENNReal.ofReal (endError N : ℝ) := hE.2
      _ ≤ Pr{let b ← hybT1With (Subtype.val <$> start)}[b = true] +
          ENNReal.ofReal (layoutError (N + envCalls) : ℝ) + ENNReal.ofReal (endError N : ℝ) := by
          gcongr; exact hT.2
      _ ≤ Pr{let b ← hybW1With (Subtype.val <$> start)}[b = true] +
          ENNReal.ofReal (layoutError (N + envCalls) : ℝ) + ENNReal.ofReal (layoutError (N + envCalls) : ℝ) +
          ENNReal.ofReal (endError N : ℝ) := by
          rw [← hB]; gcongr; exact hW.2
      _ = _ := by rw [← hsum]; ring

/-! ## A refusal is rare -/

/-- The prefix of a sequence costs no more than the sequence. -/
theorem queryCostAtMost_of_bind {ι α β : Type} {spec : OracleSpec.{0, 0} ι} {w : ι → Nat}
    {x : OracleComp spec α} {f : α → OracleComp spec β} {N : Nat}
    (h : Common.QueryCostAtMost (x >>= f) w N) : Common.QueryCostAtMost x w N := by
  induction x using OracleComp.inductionOn generalizing N with
  | pure a => trivial
  | query_bind t k ih =>
    rw [bind_assoc, Common.isWeightBound_query_bind_iff] at h
    rw [Common.isWeightBound_query_bind_iff]
    exact ⟨h.1, fun u ↦ ih u (h.2 u)⟩

/-- A first phase's statement and witness with the constant decision `true`. -/
def trueStart (s : GoodStart) : GoodStart := ⟨(s.1.1, s.1.2.1, fun _ ↦ pure true), Or.inr ⟨true, fun _ ↦ rfl⟩⟩

/-- The prefix both worlds share: the first phase, then `hybW1`'s prover. -/
noncomputable def proverRun (start : OracleComp ESpec GoodStart) :
    OracleComp LSpec (GoodStart × Option (Option Proof)) :=
  embedE start >>= fun s ↦ embedE (maskedA s.1.1 s.1.2.1) >>= fun o ↦ pure (s, o)

/-- **A refusal is rare**: after a first phase in scope, `hybW1`'s prover refuses with probability at most
`chainError N` (the chain at the constant decision `true`, whose ideal world gives `true`). -/
theorem abort_le (hend : EndClose) (start : OracleComp ESpec GoodStart) (N : Nat)
    (hN : StartBudget start (fun s ↦ s.1.2.2) N)
    (hb : ∀ s ∈ support start, s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80) :
    Pr{let a ← runRom (simulateQ (lazyImpl plainBase) (proverRun start))}[¬ a.2.isSome = true] ≤
      ENNReal.ofReal (chainError N) := by
  have _ : ZkLayout := wZkLayout
  set st := trueStart <$> start
  have hN' : StartBudget st (fun s ↦ s.1.2.2) N := fun proof ↦ by
    have h0 := queryCostAtMost_of_bind (hN proof)
    have := h0.bind (fun _ ↦ Common.isWeightBound_pure true envCost 0)
    simpa [st, trueStart, map_eq_bind_pure_comp, bind_assoc] using this
  have hb' : ∀ s ∈ support st, s.1.1.resolvedClaim.bytes.length ≤ 2 ^ 80 := by
    intro s hs
    simp only [st, support_map, Set.mem_image] at hs
    obtain ⟨g, hg, rfl⟩ := hs
    exact hb g hg
  have hc := (hybW1_close hend st N hN' hb').2
  have hideal : Pr{let b ← idealWith st}[b = true] = 1 := by
    have h : OEq (embedE st >>= fun s ↦ fakeProof s.1.1 >>= fun proof ↦ embedE (s.1.2.2 proof)) (pure true) := by
      have e : (embedE st >>= fun s ↦ fakeProof s.1.1 >>= fun proof ↦ embedE (s.1.2.2 proof)) =
          (embedE start >>= fun s ↦ fakeProof s.1.1) >>= fun _ ↦ pure true := by
        simp only [st, embedE_map, bind_map_left, trueStart, bind_assoc, embedE_pure']
      rw [e]
      exact OEq.then_const _ true
    rw [idealWith, pr_eq_of_oeq h, runRom_eq_runR, runR_pure]
    simp
  have hW : Pr{let b ← hybW1With (Subtype.val <$> st)}[b = true] =
      Pr{let a ← runRom (simulateQ (lazyImpl plainBase) (proverRun start))}[a.2.isSome = true] := by
    unfold hybW1With romWorldE
    rw [pr_eq_of_oeq (realGameE_envW_oeq _)]
    have e : (embedE (Subtype.val <$> st) >>= fun s ↦ embedE (maskedA s.1 s.2.1) >>= orFalse s.2.2) =
        proverRun start >>= fun a ↦ pure a.2.isSome := by
      simp only [st, proverRun, embedE_map, bind_map_left, trueStart, bind_assoc, pure_bind]
      refine bind_congr fun s ↦ bind_congr fun o ↦ ?_
      rcases o with _ | p <;> simp [orFalse, embedE_pure']
    rw [e, runRom_eq_runR, runRom_eq_runR, runR_bind, map_bind, prEvent_map]
    simp only [runR_pure, map_pure, bind_pure_comp, prEvent_map]
  rw [prEvent_not_eq_one_sub, ← hW]
  rw [hideal] at hc
  exact tsub_le_iff_left.mpr hc

/-! ## The step -/

/-- **One step of the hybrid over the requests, with `hybW1`'s prover**, from the last step: within
`2 · chainError N`. -/
theorem stepClose_of_end (hend : EndClose) : StepClose maskedE (fun N ↦ 2 * chainError N) := by
  intro start N hN hb
  have _ : ZkLayout := wZkLayout
  obtain ⟨c1, c2⟩ := hybW1_close hend start N hN hb
  have hab := abort_le hend start N hN hb
  have hc := chainError_nonneg N
  have htwo : ENNReal.ofReal ((2 * chainError N : Rat) : ℝ) =
      ENNReal.ofReal (chainError N : ℝ) + ENNReal.ofReal (chainError N : ℝ) := by
    rw [ofReal_add_rat hc hc, two_mul]
  have eH : honestWithG maskedE start = runRom (simulateQ (lazyImpl plainBase)
      (proverRun start >>= fun a ↦ embedE (a.1.1.2.2 (a.2.getD none)))) := by
    simp only [honestWithG, proverRun, maskedE, embedE_map, bind_map_left, bind_assoc, pure_bind]
  have eW : Pr{let b ← hybW1With (Subtype.val <$> start)}[b = true] =
      Pr{let b ← runRom (simulateQ (lazyImpl plainBase)
        (proverRun start >>= fun a ↦ orFalse a.1.1.2.2 a.2))}[b = true] := by
    unfold hybW1With romWorldE
    rw [pr_eq_of_oeq (realGameE_envW_oeq _)]
    simp only [proverRun, embedE_map, bind_map_left, bind_assoc, pure_bind]
  have hagree : ∀ a : GoodStart × Option (Option Proof), ¬ ¬ a.2.isSome = true →
      embedE (a.1.1.2.2 (a.2.getD none)) = orFalse a.1.1.2.2 a.2 := by
    intro a ha
    rcases a with ⟨s, _ | p⟩
    · simp at ha
    · rfl
  have u1 := runRom_bind_le (proverRun start) _ _ _ hagree
  have u2 := runRom_bind_le (proverRun start) _ _ _ fun a ha ↦ (hagree a ha).symm
  rw [← eH, ← eW] at u1
  rw [← eH, ← eW] at u2
  rw [htwo]
  constructor
  · calc _ ≤ _ := u1
      _ ≤ Pr{let b ← idealWith start}[b = true] + ENNReal.ofReal (chainError N : ℝ) +
          ENNReal.ofReal (chainError N : ℝ) := by gcongr
      _ = _ := by ring
  · calc _ ≤ _ := c2
      _ ≤ Pr{let b ← honestWithG maskedE start}[b = true] + ENNReal.ofReal (chainError N : ℝ) +
          ENNReal.ofReal (chainError N : ℝ) := by gcongr; exact u2.trans (by gcongr)
      _ = _ := by ring

/-- info: 'Membership.Zk.Compose.Multi.stepClose_of_end' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms stepClose_of_end

end Membership.Zk.Compose.Multi

end
