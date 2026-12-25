module

public import PcsUse.Zk.Step.RefuseAttempt
public import PcsUse.Zk.Step.FreshRoot
public import LeanVM.Pcs.Zk.Step.RefuseBound

/-!
# The commitment stage is refused rarely

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RefuseBound.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`attempt_refused_le_exact`: from states of the oracles of size at most `N` (`Sized`), the first
attempt of the commitment is refused with probability at most `attemptBound`: its planted tree's
root is a fresh answer of `H` (`plantRun_root_le`), so the inputs of the out-of-domain point are
new, and a point of new inputs has a coordinate in `K` rarely (`prEvent_ood_twice_le`).
`attemptBound_le_sharp` reads the bound as `attemptErrorSharp`, from a state that a computation of cost at
most `N` reaches (`Reachable`).

`headRefused_le`: the commitment stage of the Merkle-lazy world on any table is refused, every
attempt included, with probability at most the product of the two attempts' bounds
(`attempt_refused_le_sharp`, the second from the state the first leaves, of size at most
`Q + 2^32`: `lazyCommit_callCost`), at most `(Q + 2^41) / 2^200` for an environment of at most `Q`
calls. `refuse_close` follows.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Costs -/

/-- Coins cost nothing. -/
theorem lift_liftCoins_cost {α : Type} (c : Rpm.Coins α) :
    Common.QueryCostAtMost (lazyOps.lift (Rpm.liftCoins c)) callCost 0 := by
  induction c with
  | pure a => trivial
  | query n k ih =>
    have e : lazyOps.lift (Rpm.liftCoins (Rpm.Free.query n k)) =
        liftM (LSpec.query (.inl (.inl n))) >>= fun i ↦ lazyOps.lift (Rpm.liftCoins (k i)) := by
      simp only [lazyOps, Rpm.liftCoins, Rpm.Free.interp_query, Rpm.Free.bind_def,
        Rpm.Free.interp_bind, Rpm.Free.interp_ask, askL]
      rfl
    rw [e, Common.isWeightBound_query_bind_iff]
    exact ⟨Nat.zero_le _, fun i ↦ ih i⟩

/-- An environment's query costs, in the game, its `envCost`. -/
theorem askE_callCost (t : ESpec.Domain) :
    Common.QueryCostAtMost (askE t) callCost (envCost t) := by
  rcases t with t | ⟨data, digest⟩
  · exact (Common.isWeightBound_query (spec := LSpec) callCost (.inl t)).mono
      (by rcases t with _ | _ | _ <;> simp [callCost, envCost])
  · exact ((Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inl data)))).bind
      fun _ ↦ Common.isWeightBound_query (spec := LSpec) callCost (.inr (.inl (data, digest)))).mono
        (by simp [callCost, envCost])

/-- **The choice and the masks cost at most the environment's calls**: the masks call neither
`H` nor its programming. -/
theorem lazyPre_cost {env : Environment} {Q : Nat}
    (hD : env.CallsAtMost Q) :
    Common.QueryCostAtMost (lazyPre lazyOps env) callCost Q := by
  unfold lazyPre
  refine embedE_bind_cost callCost askE_callCost env
    (fun (i : Commitment × Option Proof) c ↦ c.choosePoint i.1 >>= fun pd ↦ pd.2 i.2) _ Q 0
    (⟨default, 0⟩, none) (fun i ↦ hD i.1 i.2) fun choice r _ ↦ ?_
  split
  · refine ((lift_liftCoins_cost _).bind (b := 0) fun a ↦
      ((lift_liftCoins_cost _).bind (b := 0) fun b ↦ Common.isWeightBound_pure _ _ _).mono
        (by omega)).mono (by omega)
  · exact Common.isWeightBound_pure _ _ _

/-- The costs of the game's oracles in entries of the states: a call of the tree hash and a call
of `π` cost one. -/
theorem hashCost_callCost : HashCost callCost lazyOps.hash lazyOps.perm where
  hash data := (Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inl data)))).mono
    (by simp [callCost, blocks])
  perm x := Common.isWeightBound_query (spec := LSpec) callCost (.inl (.inr (.inr (.forward x))))

/-- A planted tree of `2^height` leaves costs at most `2^height` entries. -/
theorem plantLevels_callCost (height : Nat) :
    Common.QueryCostAtMost (plantLevels lazyOps height) callCost (2 ^ height) := by
  unfold plantLevels
  refine cost_bind (a := 2 ^ height * 0) (b := 2 ^ height) ?_
    (fun leaves ↦ cost_bind (Calls.levelsH_cost hashCost_callCost _ _)
      (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := callCost) (fun _ ↦ lazyOps.lift
    (Rpm.liftCoins uniformDigest)) 0 (Array.range (2 ^ height)) fun _ _ ↦ lift_liftCoins_cost _
  rw [Array.size_range] at h
  exact h

/-- **The commitment of one masks costs at most `2^32` entries** on an admitted layout: the hashes
of a planted tree of at most `2^30` leaves and the calls of the out-of-domain point, twice. -/
theorem lazyCommit_callCost {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Common.QueryCostAtMost (lazyCommit lazyOps pick logInvRate [m]) callCost (2 ^ 32) := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv.zk
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  have hh := levelHeight_first hv.zk hl
  obtain ⟨⟨-, h2, -, h4⟩, h5⟩ := hv.zk
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  have hn : n + 2 ≤ 32 := h2
  have hp : 2 ^ levelHeight (n + 2) first.whir ≤ 2 ^ 30 := by
    rw [hh]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [lazyCommit, hmin, hl, ite_false]
  refine cost_bind (a := 0) (b := 2 ^ 32)
    (Common.isWeightBound_query (spec := LSpec) callCost (.inr (.inr _))) (fun _ ↦ ?_) le_rfl
  refine cost_bind (a := 2 ^ 30) (b := 64) ((plantLevels_callCost _).mono hp) (fun levels ↦ ?_)
    (by norm_num)
  refine cost_bind (a := 32) (b := 32)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
  refine cost_bind (a := 32) (b := 0)
    ((Calls.oodPointWith_cost hashCost_callCost _ _).mono hn) (fun _ ↦ ?_) le_rfl
  split
  · exact cost_pure _ _
  · exact cost_pure _ _

/-! ## The states a computation reaches -/

/-! ## One attempt -/

/-- **The first attempt, after its levels**: on an admitted layout with
`n - 4 + logInvRate = k + 1`, the run of the first attempt plants levels of height `k + 1`, then
reads the out-of-domain point twice from their root and commits the masks if the second reading
has no coordinate in `K`. -/
theorem runS_lazyCommit_one {n logInvRate k : Nat} (hv : ZkLayout.Valid n logInvRate)
    (hk : n - 4 + logInvRate = k + 1) (pick : Pick n) (m : Vector K (2 ^ (n + 2))) (s : RomSim)
    (c : RomCache) :
    runS (lazyCommit lazyOps pick logInvRate [m]) s c =
      (((List.range (2 ^ (k + 1))).mapM fun _ ↦ uniformDigest.toProbComp) >>= fun leaves ↦
          levelsRun (k + 1) leaves.toArray c) >>= fun t ↦
        runS (do
          let oodPoint ← (List.range (n + 2)).mapM fun b ↦
            oodCoord <$> lazyOps.perm (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)
          let oodPoint' ← (List.range (n + 2)).mapM fun b ↦
            oodCoord <$> lazyOps.perm (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)
          if (oodPoint'.all fun x ↦ !inK x) = true then
            pure (some ⟨m, t.1.toArray, ⟨rootAt (k + 1) t.1, evalWords (pick.committed m) oodPoint⟩⟩)
          else pure none) s t.2 := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv.zk
  have hmin : ¬ n + 2 < LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  have hh := levelHeight_first hv.zk hl
  rw [hk] at hh
  simp only [lazyCommit, hmin, hl, ite_false, hh, oodPointWith_eq]
  rw [runS_bind, runS_note, pure_bind, runS_bind, runS_plantLevels, bind_map_left]
  rfl

/-- **One attempt is refused rarely, from states of bounded size.** From states of the oracles of
size at most `N`, on an admitted layout, the first attempt of the commitment (`lazyCommit` on
one masks) is refused with probability at most `attemptBound`. -/
theorem attempt_refused_le_exact {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      attemptBound n (n - 4 + logInvRate) N := by
  obtain ⟨hs, L, hLN, hL⟩ := h
  obtain ⟨⟨-, h2, -, -⟩, h5⟩ := hv.zk
  dsimp only at h2
  unfold LeanPcs.maxVariables at h2
  unfold Zk.minVariables at h5
  obtain ⟨k, hk⟩ : ∃ k, n - 4 + logInvRate = k + 1 := ⟨n - 5 + logInvRate, by omega⟩
  rw [runS_lazyCommit_one hv hk, hk]
  refine (prEvent_bind_le_prEvent_add _ _
    (fun t : List (Array Digest320) × RomCache ↦ ¬ Ready s t.2
      ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1) b)) _
    (ε := ((n + 2 : ℕ) : ℝ≥0∞) * coordError) fun t ht ↦ ?_).trans ?_
  · have hready := not_not.mp ht
    refine (prEvent_ood_twice_le (oodInput ⟨n + 2, logInvRate⟩ (rootAt (k + 1) t.1))
      Common.KState320.zero.2 (List.range (n + 2)) s t.2 ?_ ?_ hready
      (fun p1 p2 ↦ if (p2.all fun x ↦ !inK x) = true then
        pure (some (⟨m, t.1.toArray, ⟨rootAt (k + 1) t.1, evalWords (pick.committed m) p1⟩⟩ :
          LazyCommitted n)) else pure none)
      (fun r ↦ r = none) fun p1 p2 s' c' hp ↦ ?_).trans (by rw [List.length_range])
    · exact List.nodup_range.map_on fun b hb b' hb' e ↦ (oodState_inj
        ((List.mem_range.mp hb).trans_le (by omega))
        ((List.mem_range.mp hb').trans_le (by omega)) e).2
    · intro x hx
      obtain ⟨b, -, rfl⟩ := List.mem_map.mp hx
      exact oodState_cap _ _ _
    · have hall : (p2.all fun x ↦ !inK x) = true := by
        rw [List.all_eq_true]
        intro x hx
        rw [hp x hx]
        rfl
      simp only [hall, ↓reduceIte]
      rw [runS_pure]
      refine prEvent_eq_zero_of_forall_mem_support _ _ fun a ha ↦ ?_
      simp only [support_pure, Set.mem_singleton_iff] at ha
      subst ha
      simp
  · have hroot := plantRun_root_le (N + 2 ^ (k + 1))
      (fun root c' ↦ ¬ Ready s c' ((List.range (n + 2)).map fun b ↦
        oodState ⟨n + 2, logInvRate⟩ root b))
      (((n + 2 : ℕ) : ℝ≥0∞) * (((N + (N + 2 ^ (k + 1)) + 1 : ℕ) : ℝ≥0∞) / 2 ^ 320))
      (fun c2 key L2 hL2 hM2 _ ↦ prEvent_not_ready_le ⟨n + 2, logInvRate⟩ (by
        show n + 2 ≤ 256
        omega) s hs c2 key L2 hL2 hM2) k c L hL (by omega)
    refine (add_le_add hroot le_rfl).trans (le_of_eq ?_)
    rw [attemptBound, show N + (N + 2 ^ (k + 1)) + 1 = 2 * N + 2 ^ (k + 1) + 1 by omega]
    exact add_comm _ _

/-! ## The bound in closed form -/

-- The bound's constants are powers of two past the default exponent threshold (256).

/-- **One attempt is refused rarely, in the first closed form.** From states of the oracles of
size at most `N`, on an admitted layout, the first attempt of the commitment is refused with
probability at most `(n + 2) / 2^128 + (94 N + 2^37) / 2^320`. -/
theorem attempt_refused_le_sharp {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : ZkLayout.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptErrorSharp n N) := by
  have hb := attempt_refused_le_exact h hv pick m
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hv.zk
  dsimp only at h2 h4
  unfold LeanPcs.maxVariables at h2
  exact hb.trans (attemptBound_le_sharp (by omega) (by omega))

/-! ## The commitment stage -/

private theorem lazyOps_bind {α β : Type} (c : Rpm.Comp α) (f : α → Rpm.Comp β) :
    lazyOps.lift (c >>= f) = lazyOps.lift c >>= fun a ↦ lazyOps.lift (f a) := by
  simp only [lazyOps, Rpm.Free.bind_def, Rpm.Free.interp_bind]

private theorem lazyOps_pure {α : Type} (a : α) :
    lazyOps.lift (pure a : Rpm.Comp α) = pure a := rfl

/-- The commitment stage from the first states of the two random oracles. -/
noncomputable def headRunS (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n)
    (env : Environment) : ProbComp ((HeadResult × RomSim) × RomCache) :=
  runS (lazyHead lazyOps pick env) (Common.SimState.init Common.KState320.zero) ∅

-- The bound's constants are powers of two past the default exponent threshold (256).

/-- **The commitment stage is refused rarely**: the first attempt is refused with probability at
most `c + L` and the second, from any state the first leaves, with probability at most `c + L'`,
so both are, with probability at most the product. -/
theorem headRefused_le {env : Environment} {Q : Nat}
    (hD : env.CallsAtMost Q) (pick : (n : Nat) → Vector K (ZkLayout.dataLen n) → Pick n) :
    Pr{let w ← headRunS pick env}[Refused w.1.1] ≤
      ENNReal.ofReal (((Q : ℝ) + 2 ^ 41) / 2 ^ 200) := by
  by_cases hQ : (2 : ℝ) ^ 200 ≤ (Q : ℝ) + 2 ^ 41
  · refine (prEvent_le_one _).trans ?_
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((one_le_div (by positivity)).mpr hQ)
  have hQ' := not_le.mp hQ
  unfold headRunS
  rw [lazyHead_eq lazyOps lazyOps_bind lazyOps_pure, runS_bind]
  refine prEvent_bind_le_of_forall_le_of_support _ _ _ fun w hw ↦ ?_
  obtain ⟨⟨r, s⟩, c⟩ := w
  have hreach : Reachable Q s c := ⟨_, lazyPre lazyOps env, r, lazyPre_cost hD, hw⟩
  rcases r with _ | ⟨choice, a, b⟩
  · simp [lazyPost, runS, Refused]
  · by_cases hv : ZkLayout.Valid choice.n choice.logInvRate
    · simp only [lazyPost, hv, ite_true]
      rw [lazyCommit_cons lazyOps _ hv, bind_assoc, runS_bind]
      have hn : choice.n ≤ 30 := by
        have h2 := hv.zk.1.2.1
        dsimp only at h2
        unfold LeanPcs.maxVariables at h2
        omega
      refine (prEvent_bind_le_mul_of_support _ _ (fun w ↦ w.1.1 = none) _
        (c := ENNReal.ofReal (attemptErrorSharp choice.n (Q + 2 ^ 32))) ?_ ?_).trans ?_
      · intro w hw hnp
        obtain ⟨⟨x, s'⟩, c'⟩ := w
        rcases x with _ | x
        · exact absurd rfl hnp
        · simp [runS, Refused]
      · intro w hw hp
        obtain ⟨⟨x, s'⟩, c'⟩ := w
        have hsz := sized_of_mem_support_runS _ (lazyCommit_callCost hv _ a) hreach.sized _ hw
        have hx : x = none := hp
        subst hx
        have hs := attempt_refused_le_sharp hsz hv (pick choice.n choice.data) b
        refine le_trans (le_of_eq ?_) hs
        simp only [bind_pure_comp, runS_map]
        simp only [prEvent_map]
        refine prEvent_congr _ _ _ fun w ↦ ?_
        obtain ⟨⟨x, -⟩, -⟩ := w
        cases x <;> simp [Refused]
      · have hx0 : 0 ≤ attemptErrorSharp choice.n Q := by unfold attemptErrorSharp; positivity
        calc _ ≤ ENNReal.ofReal (attemptErrorSharp choice.n Q) *
              ENNReal.ofReal (attemptErrorSharp choice.n (Q + 2 ^ 32)) :=
            mul_le_mul' (attempt_refused_le_sharp hreach.sized hv _ a) le_rfl
          _ = ENNReal.ofReal (attemptErrorSharp choice.n Q *
              attemptErrorSharp choice.n (Q + 2 ^ 32)) := (ENNReal.ofReal_mul hx0).symm
          _ ≤ _ := ENNReal.ofReal_le_ofReal (refuse_arith choice.n Q hn hQ')
    · simp [lazyPost, hv, runS, Refused]

end LeanPcs.Zk.Masked

end
