module

public import LeanPcs.Zk.Masked.Step.RunIdealHit
public import LeanPcs.Zk.Masked.Step.LazyOracle
import LeanPcs.Zk.Masked.Step.RunIdealPlant

/-!
# The run against the ideal opening: the announcement

The step S2 of `run_le_ideal` (`announce_step_proved`): `announce` runs the environment's choice of
its point and starts the opening from a seed that the simulator holds, the invariant of the
simulator kept but for a coincidence of a fresh answer.

* `seedLike_seedInput`, `seedAt_claimSeed`: the seed of a claim is the answer to a seed-like edge.
-/

@[expose] public section

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs LeanVM.Protocol.KeccakHash LeanPcs.Protocol.Rpm LeanVM.Parameters LeanVM.Semantics
  LeanVM.Arithmetization LeanPcs.Protocol LeanVM.Protocol
open LeanVM.Protocol (Digest256)
open LeanPcs.Field LeanVM.Parameters LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

namespace Announce

/-! ## The seed -/

/-- The seed input of an opening is seed-like. -/
theorem seedLike_seedInput (iv : Digest256) (a : UInt64) :
    SeedLike (state320Equiv (seedInput iv #v[a, 0, 0, 0])) := by
  intro i h5 h25
  rw [state320Equiv.symm_apply_apply, LeanVM.RpmVcv.lane_eq_getElem _ _ h25, seedInput, Vector.getElem_ofFn]
  by_cases h8 : i < 8
  · obtain rfl | rfl | rfl : i = 5 ∨ i = 6 ∨ i = 7 := by omega
    all_goals rfl
  · simp only [show ¬i < 4 by omega, h8, ↓reduceDIte]

/-- **The seed of a claim is held by the simulator** once it is computed. -/
theorem seedAt_claimSeed (shape : Shape) (commitment : Commitment) (claim : PcsClaim shape.n)
    (s : RomSim) (c : RomCache) :
    ∀ w ∈ support (runS (Spec.LeanPcs.claimSeedWith lazyOps.perm shape commitment claim) s c),
      SeedAt w.1.2 w.1.1 := by
  intro w hw
  rw [Spec.LeanPcs.claimSeedWith, runS_bind, mem_support_bind_iff] at hw
  obtain ⟨v, -, hw⟩ := hw
  have hw' : w ∈ support (runS (lazyOps.perm (seedInput
      #v[v.1.1[0], v.1.1[1], v.1.1[2], v.1.1[3]] #v[v.1.1[4], 0, 0, 0])) v.1.2 v.2) := hw
  obtain ⟨-, -, y, hy, hwy⟩ := mem_support_runS_perm hw'
  exact ⟨_, seedLike_seedInput _ _, by rw [hwy, state320Equiv.apply_symm_apply]; exact hy⟩

end Announce

open Announce

/-! ## The announcement -/

/-- **The announcement.** From states of size `N` with the invariant of the simulator, for an
environment that chooses its point in at most `Q₂` calls, `announce` leaves what `AnnouncePost`
says but with probability `announceErr N Q₂`. -/
theorem announce_step_proved {choice : EnvChoice L}
    (hvalid : L.Valid choice.n choice.logInvRate) {N Q₂ : Nat} (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂) :
    Pr{let w ← (gameEnv plainBase choice .announce).run st}[
        ¬AnnouncePost choice N Q₂ st w] ≤ ENNReal.ofReal (announceErr N Q₂) := by
  have hcost := announceMove_cost hvalid hcalls st.1
  have hsz := sized3_of_mem_support_runS _ hcost hs
  have hsim := simInv_kept_proved _ hcost hs hinv
  rw [gameEnv_run, prEvent_map]
  rw [gameMove_announce_run, runS_bind] at hsz hsim ⊢
  refine (prEvent_mono_of_support _ _ (fun r ↦ ¬SimInv r.1.2 r.2) fun r hr hpost ↦ ?_).trans
    (hsim.trans (le_of_eq (by rw [announceErr])))
  intro hinv'
  rw [mem_support_bind_iff] at hr
  obtain ⟨v, hv, hr⟩ := hr
  have hsize : Sized3 (N + Q₂ + openCost) r.1.2 r.2 := by
    rw [Nat.add_assoc]
    exact hsz r ((mem_support_bind_iff _ _ _).mpr ⟨v, hv, hr⟩)
  cases hh : L.hides v.1.1.1
  · simp only [hh, Bool.false_eq_true, ↓reduceIte, runS_pure, support_pure,
      Set.mem_singleton_iff] at hr
    subst hr
    exact hpost ⟨hsize, hinv', rfl⟩
  · simp only [hh, ↓reduceIte] at hr
    rw [runS_bind, mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    rw [runS_pure, support_pure, Set.mem_singleton_iff] at hr
    subst hr
    exact hpost ⟨hsize, hinv', rfl, hh, u.1.1, rfl, seedAt_claimSeed _ _ _ _ _ u hu⟩

end LeanPcs.Zk.Masked

end
