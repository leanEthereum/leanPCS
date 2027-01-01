module

public import LeanPcs.Zk.Masked.Step.LazyRun
public import LeanPcs.Zk.Calls
public import LeanPcs.Zk.Shapes

/-!
# The costs of the Merkle-lazy game's calls

The step in any masked layout (`ZkLayout`) and environment. The costs, in entries of the states of
the random oracles (`callCost`), of the calls of the Merkle-lazy game:

* `lift_liftCoins_cost`: coins cost nothing; `askE_callCost`: an environment's query costs its
  `envCost`;
* `hashCost_callCost`: a call of the tree hash and of `π` cost one;
* `plantLevels_callCost`, `lazyCommit_callCost`: a planted tree of `2^height` leaves costs at most
  `2^height`, the commitment at most `2^30` on an admitted layout.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol.Verifier
  LeanVM.Protocol
  LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanPcs.Protocol.Rpm
open LeanPcs.Zk.Calls (HashCost blocks cost_bind cost_pure)
open OracleComp OracleSpec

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

/-- **The commitment costs at most `2^30` entries** on an admitted layout: the hashes of a planted
tree of at most `2^30` leaves. -/
theorem lazyCommit_callCost {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Common.QueryCostAtMost (lazyCommit lazyOps pick logInvRate m) callCost (2 ^ 30) := by
  obtain ⟨first, rs, hl, -⟩ := ladder_zkValid hv.zk
  have hmin : ¬ n + 2 < Spec.LeanPcs.Zk.minVariables := not_lt.2 hv.zk.2
  have hh := levelHeight_first hv.zk hl
  obtain ⟨⟨-, h2, -, h4⟩, h5⟩ := hv.zk
  dsimp only at h2 h4
  unfold Spec.LeanPcs.maxVariables at h2
  have hp : 2 ^ levelHeight (n + 2) first.whir ≤ 2 ^ 30 := by
    rw [hh]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  simp only [lazyCommit, hmin, hl, ite_false]
  refine cost_bind (a := 0) (b := 2 ^ 30)
    (Common.isWeightBound_query (spec := LSpec) callCost (.inr (.inr _))) (fun _ ↦ ?_) le_rfl
  exact cost_bind (a := 2 ^ 30) (b := 0) ((plantLevels_callCost _).mono hp)
    (fun _ ↦ cost_pure _ _) le_rfl

end LeanPcs.Zk.Masked

end
