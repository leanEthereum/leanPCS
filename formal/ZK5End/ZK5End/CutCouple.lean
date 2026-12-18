-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (WP-P, `CutCore`'s C0 ≈ C1): `PlainZkTable.CoupleBad`'s identical-until-bad swap with fixed edges behind
-- the permutation's own that read the data oracle's revealed leaves (WP-H's hybrid, the simulator's order
-- `EdgeOrder.openImpl`), and the frozen real game's flag (leanerVM `common`'s `prEvent_run_le_add_bad`,
-- `prEvent_run_bad_eq`).
import ZK5End.CutView

/-!
# The frozen and the flagged games with fixed edges `W (revealed)` behind the permutation

For a table game `Γ`, a bad set and edges `W ds` read off `Γ`'s state, the frozen game's oracles with
`W (frozenAt s)` (`implFreezeV`) and the flagged game's with `W s.1` (`implFlagV`) agree until the flag
(`agreeV`, `mono_freezeV`, `mono_flagV`), and the flagged game projects to `Γ`'s with `W` (`implFlagV_proj`). So:

* `freezeV_le_flagV`, `flagV_le_freezeV`: the outputs within the flag's probability;
* `flagV_bad_eq`: the flag's probability equals the frozen game's freeze's;
* `flagV_out_eq`: the flagged game's output is `Γ`'s.

**`badProbFrom_eq_frozen`**: the real game's bad probability from `E₀` is the frozen real game's freeze probability.
-/

open OracleComp OracleSpec Common
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open V5zCore V5zCore.PlainZkTable
open MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

set_option autoImplicit false

namespace V5z.CutCouple

noncomputable section

variable {L : Layout} (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop) (D : Fin L.dataDim → K)
  (p : Fin L.dv → E) (ω : Fin L.maskDim → K) (W : Γ.DS → PermutationEdges KeccakState)

/-- The frozen game's oracles with the edges `W` of the state where it froze behind the permutation's. -/
def implFreezeV : QueryImpl (GSpec KeccakState Γ.DQ Γ.DA) (StateT Γ.FState ProbComp) :=
  worldImpl ((Γ.freeze bad).toGame.data D p) ω fun s ↦ W (TGame.frozenAt s)

/-- The flagged game's oracles with the edges `W` of `Γ`'s state behind the permutation's. -/
def implFlagV : QueryImpl (GSpec KeccakState Γ.DQ Γ.DA) (StateT Γ.FState ProbComp) :=
  worldImpl ((Γ.flag bad).toGame.data D p) ω fun s ↦ W s.1

theorem worldImpl_inl_sndV {Ω DS DQ DA : Type} {N : ℕ} (Dt : DataOracle Ω DS DQ DA N) (ω' : Ω)
    (V : DS → PermutationEdges KeccakState) (t : ℕ ⊕ PermutationQuery KeccakState)
    (s : PermutationEdges KeccakState × DS) :
    ∀ z ∈ support ((worldImpl Dt ω' V (.inl t)).run s), z.2.2 = s.2 := by
  intro z hz
  rcases t with n | q
  · simp only [worldImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl
  · simp only [worldImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl

theorem agreeV (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : ¬ Γ.Flagged s)
    (q : (GSpec KeccakState Γ.DQ Γ.DA).Range t × Γ.FState → Prop) :
    Pr{let z ← (implFreezeV Γ bad D p ω W t).run s}[q z ∧ ¬ Γ.Flagged z.2] =
      Pr{let z ← (implFlagV Γ bad D p ω W t).run s}[q z ∧ ¬ Γ.Flagged z.2] := by
  rcases t with t | d
  · rcases s with ⟨E', ds, f⟩
    cases f with
    | some df => exact absurd rfl hs
    | none =>
      have e : (implFreezeV Γ bad D p ω W (.inl t)).run (E', (ds, none)) =
          (implFlagV Γ bad D p ω W (.inl t)).run (E', (ds, none)) := by
        rcases t with n | q'
        · simp only [implFreezeV, implFlagV, worldImpl]
        · simp only [implFreezeV, implFlagV, worldImpl, TGame.frozenAt, StateT.run_mk]
      rw [e]
  · exact Γ.agree bad D p ω (.inr d) s hs q

theorem mono_freezeV (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : Γ.Flagged s) :
    ∀ z ∈ support ((implFreezeV Γ bad D p ω W t).run s), Γ.Flagged z.2 := by
  intro z hz
  rcases t with t | d
  · have := worldImpl_inl_sndV _ _ _ t s z hz
    unfold TGame.Flagged
    rw [this]
    exact hs
  · exact Γ.mono_freeze bad D p ω (.inr d) s hs z hz

theorem mono_flagV (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : Γ.Flagged s) :
    ∀ z ∈ support ((implFlagV Γ bad D p ω W t).run s), Γ.Flagged z.2 := by
  intro z hz
  rcases t with t | d
  · have := worldImpl_inl_sndV _ _ _ t s z hz
    unfold TGame.Flagged
    rw [this]
    exact hs
  · exact Γ.mono_flag bad D p ω (.inr d) s hs z hz

variable {α : Type} (oa : OracleComp (GSpec KeccakState Γ.DQ Γ.DA) α) (s₀ : Γ.FState)

theorem freezeV_le_flagV (P : α → Prop) :
    Pr{let z ← (simulateQ (implFreezeV Γ bad D p ω W) oa).run s₀}[P z.1] ≤
      Pr{let z ← (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀}[P z.1] +
        Pr{let z ← (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀}[Γ.Flagged z.2] :=
  prEvent_run_le_add_bad _ _ Γ.Flagged (fun t s hs q ↦ agreeV Γ bad D p ω W t s hs q)
    (mono_freezeV Γ bad D p ω W) (mono_flagV Γ bad D p ω W) oa s₀ P

theorem flagV_bad_eq :
    Pr{let z ← (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀}[Γ.Flagged z.2] =
      Pr{let z ← (simulateQ (implFreezeV Γ bad D p ω W) oa).run s₀}[Γ.Flagged z.2] :=
  prEvent_run_bad_eq _ _ Γ.Flagged (fun t s hs q ↦ (agreeV Γ bad D p ω W t s hs q).symm)
    (mono_flagV Γ bad D p ω W) (mono_freezeV Γ bad D p ω W) oa s₀

theorem flagV_le_freezeV (P : α → Prop) :
    Pr{let z ← (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀}[P z.1] ≤
      Pr{let z ← (simulateQ (implFreezeV Γ bad D p ω W) oa).run s₀}[P z.1] +
        Pr{let z ← (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀}[Γ.Flagged z.2] := by
  rw [flagV_bad_eq Γ bad D p ω W oa s₀]
  exact prEvent_run_le_add_bad _ _ Γ.Flagged (fun t s hs q ↦ (agreeV Γ bad D p ω W t s hs q).symm)
    (mono_flagV Γ bad D p ω W) (mono_freezeV Γ bad D p ω W) oa s₀ P

/-- **The flagged game projects to `Γ`'s**, the same edges behind. -/
theorem implFlagV_proj (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) :
    (fun z ↦ (z.1, (z.2.1, z.2.2.1))) <$> (implFlagV Γ bad D p ω W t).run s =
      (worldImpl (Γ.toGame.data D p) ω (fun ds ↦ W ds) t).run (s.1, s.2.1) := by
  rcases s with ⟨E', ds, f⟩
  rcases t with (n | (x | y)) | d
  · simp [implFlagV, worldImpl]
    rfl
  · simp only [implFlagV, worldImpl, StateT.run_mk]
    simp only [Functor.map_map]
    rfl
  · simp only [implFlagV, worldImpl, StateT.run_mk]
    simp only [Functor.map_map]
    rfl
  · cases f <;> simp [implFlagV, worldImpl, TGame.flag, TGame.toGame]

theorem flagV_out_eq :
    (fun z ↦ (z.1, (z.2.1, z.2.2.1))) <$> (simulateQ (implFlagV Γ bad D p ω W) oa).run s₀ =
      (simulateQ (worldImpl (Γ.toGame.data D p) ω (fun ds ↦ W ds)) oa).run (s₀.1, s₀.2.1) :=
  map_run_simulateQ_eq _ _ (fun s : Γ.FState ↦ (s.1, s.2.1)) (implFlagV_proj Γ bad D p ω W) oa s₀

/-! ## The real game's bad probability is the frozen real game's freeze -/

theorem flagRunFrom_flagged_eq (A : Layout.OpeningDistinguisher) (E₀ : PermutationEdges KeccakState) :
    Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[Γ.Flagged z.2] =
      Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run (E₀, (Γ.d₀, none))}[
        Γ.Flagged z.2] :=
  prEvent_run_bad_eq (Γ.implFlag bad D p ω) (Γ.implFreeze bad D p ω) Γ.Flagged
    (fun t s hs q ↦ (Γ.agree bad D p ω t s hs q).symm) (Γ.mono_flag bad D p ω) (Γ.mono_freeze bad D p ω)
    (Γ.realComp D p A ω) (E₀, (Γ.d₀, none))

end

end V5z.CutCouple
