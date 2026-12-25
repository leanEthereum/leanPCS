-- New here: a chain challenge drawn right after an honest commitment, in the random-oracle model.
module

public import Membership.Zk.Compose.EndClose.FreshSRun
public import Membership.Zk.Compose.EndClose.SimOk
public import LeanPcs.Zk.Masked.Step.RomCloseLazy

/-!
# A chain challenge right after an honest commitment

`chalEnv r₀ pre Bad`: an environment whose first phase `pre` gives the data and a 40-byte chain state; at the
commitment it absorbs the root's halves and the out-of-domain answer, draws the challenge, and decides `Bad` of it
whatever the opening. **`romChal_le`**: with the honest tree (`romWorldE`) it says `true` with probability at most
`commitBoundF` at the first phase's calls, a capacity collision of the challenge's call (`2^-512` a call), a uniform
challenge's `δ`, and the Merkle-lazy step's error: by
`rom_close_lazy` to the Merkle-lazy world on the honest table, where the challenge is drawn after a Merkle-lazy
commitment of two attempts (`commit_chal_le`, the challenge a SHAKE256-320 answer, `shakeCoord`) and the decision
ignores the opening.
-/

@[expose] public section

open Security

namespace Membership.Zk.Compose

open OracleComp OracleSpec LeanPcs Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Field
open LeanPcs.Zk.Masked Spec.Membership
open LeanPcs.Zk (LSpec LazyCommitted Pick RomCache RomSim Sized callCost length_of_mem_support_draws
  runS runS_bind runS_pure sized_init sized_of_mem_support_runS)
open scoped ENNReal

variable {L : ZkLayout}

/-- **The environment that tells whether the chain challenge drawn right after the commitment lies in `Bad`**:
its first phase `pre` gives the data and a 40-byte chain state; at the commitment it absorbs the root's halves and
the out-of-domain answer, draws the challenge, and decides `Bad` of it whatever the opening. -/
def chalEnv {n₀ : Nat} (r₀ : Nat) (pre : OracleComp ESpec (Vector K (L.dataLen n₀) × Spec.Bytes)) (Bad : E → Bool) :
    Environment L := do
  let (data, st) ← pre
  return ⟨n₀, r₀, data, fun com ↦ do
    let (x, _) ← ((⟨st, []⟩ : Chain).absorbAll
      [(rootHalves (digestBytes com.root)).1, (rootHalves (digestBytes com.root)).2, com.oodValue]).sampleWith
        envOps.perm
    return (default, fun _ ↦ pure (Bad x))⟩

/-- **In the Merkle-lazy world on the honest table, such a challenge lies in `Bad` rarely**: `commitBoundF` at the
first phase's calls, a capacity collision, and a uniform challenge's `δ`. -/
theorem lazyChal_le {n₀ r₀ : Nat} (hv : L.Valid n₀ r₀)
    {pre : OracleComp ESpec (Vector K (L.dataLen n₀) × Spec.Bytes)} {Q : Nat}
    (hpre : Common.QueryCostAtMost pre envCost Q) (hst : ∀ o ∈ support pre, o.2.length = 40)
    (Bad : E → Bool) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y)) = true] ≤ δ) :
    Pr{let b ← lazyWorld false (realPick L) (chalEnv r₀ pre Bad)}[b = true] ≤
      commitBoundF n₀ (n₀ - 4 + r₀) Q + (((Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ) := by
  unfold lazyWorld lazyGame
  rw [pr_runRom]
  simp only [lazyWorldWith, lazyOps_env, chalEnv, embedE_bind, embedE_pure, bind_assoc, pure_bind]
  refine pr_step _ _ _ _ _ fun zp hzp ↦ ?_
  have hsz : Sized Q zp.1.2 zp.2 := by
    have := sized_of_mem_support_runS _ (embedE_cost callCost askE_callCost _ _ hpre) sized_init zp hzp
    simpa using this
  have hokp : SimOk zp.1.2 zp.2 := simOk_of_mem_support_runS _ simOk_init zp hzp
  have hst40 : zp.1.1.2.length = 40 := hst _ (support_simulateQ_subset askE pre (mem_support_runS_fst hzp))
  rw [ite_eq_left hv]
  simp only [Bool.false_eq_true, ite_false]
  refine pr_step _ _ _ _ _ fun zt hzt ↦ ?_
  have hsz' : Sized Q zt.1.2 zt.2 := by
    have := sized_of_mem_support_runS _ (lift_liftCoins_cost _) hsz zt hzt
    rwa [Nat.add_zero] at this
  have hokt : SimOk zt.1.2 zt.2 := simOk_of_mem_support_runS _ hokp zt hzt
  have hlen : zt.1.1.length = 2 := length_of_mem_support_draws _ _ _ (mem_support_runS_liftCoins_val hzt)
  obtain ⟨m₁, m₂, hm⟩ : ∃ m₁ m₂, zt.1.1 = [m₁, m₂] := by
    match zt.1.1, hlen with
    | [a, b], _ => exact ⟨a, b, rfl⟩
  rw [hm]
  refine le_trans ?_ (commit_chal_le hsz' hokt hv (realPick L n₀ zp.1.1.1) m₁ m₂ hst40 (fun x ↦ Bad x = true) hB)
  rw [runS_bind, runS_bind]
  refine pr_bind_mono_le _ _ _ _ _ fun w _ ↦ ?_
  rcases hw : w.1.1 with _ | C
  · simp [runS_pure]
  · simp only [Option.getD_some]
    rw [runS_bind, embedE_sampleWith_lazy]
    refine pr_bind_le_of_support _ _ _ _ fun v z hz hev ↦ ?_
    have hz' := mem_support_runS_fst hz
    simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hz'
    obtain ⟨_, -, he'⟩ := hz'
    rw [he'] at hev
    exact hev

/-- **Such a challenge lies in `Bad` rarely, with the honest tree** (`romWorldE`): `commitBoundF` at the first phase's
calls `Q`, a capacity collision, a uniform challenge's `δ`, and the Merkle-lazy step's error at the environment's calls
`Q'`. -/
theorem romChal_le [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] {n₀ r₀ : Nat} (hv : L.Valid n₀ r₀)
    {pre : OracleComp ESpec (Vector K (L.dataLen n₀) × Spec.Bytes)} {Q Q' : Nat}
    (hpre : Common.QueryCostAtMost pre envCost Q) (hst : ∀ o ∈ support pre, o.2.length = 40)
    (Bad : E → Bool) {δ : ℝ≥0∞}
    (hB : Pr{let y ← $ᵗ Common.KState320}[Bad (shakeCoord (state320Equiv.symm y)) = true] ≤ δ)
    (hD : (chalEnv r₀ pre Bad).CallsAtMost Q') :
    Pr{let b ← romWorldE (chalEnv r₀ pre Bad)}[b = true] ≤
      commitBoundF n₀ (n₀ - 4 + r₀) Q + (((Q + 2 ^ 33 + 1 : ℕ) : ℝ≥0∞) / 2 ^ 512 + δ) +
        ENNReal.ofReal (lazyError L Q') :=
  (rom_close_lazy (chalEnv r₀ pre Bad) Q' hD).1.trans
    (add_le_add_left (lazyChal_le hv hpre hst Bad hB) _)

end Membership.Zk.Compose

end
