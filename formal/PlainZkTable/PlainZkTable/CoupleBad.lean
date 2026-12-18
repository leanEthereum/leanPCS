-- Part of this repository. MIT OR Apache-2.0; see AGENTS.md.
-- New here (`docs/LEAN_V5Z_PLAN.md`, WP-I; `docs/ZK_PLAIN_WHIR.md` §3, "The bad set"). Identical until bad and the
-- state projection are leanerVM's (`mumbai`, 6175f1a0, MIT OR Apache-2.0: `common/Common/Prob.lean`).
import PlainZkTable.PrefixDefs
import Common.Prob

/-!
# The bad-coin swap in the real game

The real game (`MerkleHide.realExp`: the leaves hashed by `π`, then the game, the data oracle at the mask) with a
table game's data oracle `Γ`, and with its **frozen** oracle (`TGame.freeze`: `Γ`'s until the first bad step, then
answers on the zero table), are within the probability that the run takes a bad step (`TGame.badProb`, read off the
**flagged** oracle, `TGame.flag`, which is `Γ`'s with the first bad step recorded).

* `realExp_flag`: the real game with the flagged oracle is the real game with `Γ` (the flag projected away,
  `MerkleHide.map_run_simulateQ_eq`).
* `real_le_freeze_add`, `freeze_le_real_add`: the verdicts' probabilities with `Γ` and with the frozen oracle differ
  by at most `badProb` (identical until bad: the frozen and flagged oracles agree until the flag, `Common.Prob`'s
  `prEvent_run_le_add_bad`, `prEvent_run_bad_eq`).
-/

namespace V5zCore.PlainZkTable

open LeanVM.Parameters LeanVM.Protocol LeanVM.Semantics LeanVM.Protocol.KeccakHash
open OracleComp OracleSpec Common MerkleHide MerkleHide.KeccakLeaf
open scoped ENNReal

noncomputable section

variable {L : Layout}

namespace TGame

variable (Γ : TGame L) (bad : (Fin L.dv → E) → Γ.DS → Γ.DQ → Prop)

/-- The state of the frozen and flagged real games: the permutation's edges, `Γ`'s state and the flag. -/
abbrev FState : Type := PermutationEdges KeccakState × (Γ.DS × Option Γ.DS)

/-- The real game's oracles with the frozen data oracle. -/
def implFreeze (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K) :
    QueryImpl (GSpec KeccakState Γ.DQ Γ.DA) (StateT Γ.FState ProbComp) :=
  worldImpl ((Γ.freeze bad).toGame.data D p) ω fun _ ↦ []

/-- The real game's oracles with the flagged data oracle. -/
def implFlag (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K) :
    QueryImpl (GSpec KeccakState Γ.DQ Γ.DA) (StateT Γ.FState ProbComp) :=
  worldImpl ((Γ.flag bad).toGame.data D p) ω fun _ ↦ []

/-- The real game's computation at data `D`: the leaves hashed, then the game. -/
def realComp (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) :
    OracleComp (GSpec KeccakState Γ.DQ Γ.DA) Bool :=
  leaves keccakChain (rowOf L D ω) >>= Γ.G p A

/-- **The flagged real run from the permutation's edges `E₀`** at the mask `ω`, with its final state. -/
def flagRunFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) : ProbComp (Bool × Γ.FState) :=
  (simulateQ (Γ.implFlag bad D p ω) (Γ.realComp D p A ω)).run (E₀, (Γ.d₀, none))

/-- **The flagged real run** at the mask `ω`, with its final state (from no edges). -/
def flagRun (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) (ω : Fin L.maskDim → K) :
    ProbComp (Bool × Γ.FState) :=
  (simulateQ (Γ.implFlag bad D p ω) (Γ.realComp D p A ω)).run ([], (Γ.d₀, none))

theorem flagRunFrom_nil (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (ω : Fin L.maskDim → K) : Γ.flagRunFrom bad D p A [] ω = Γ.flagRun bad D p A ω := rfl

/-- A state is flagged. -/
def Flagged (s : Γ.FState) : Prop := s.2.2.isSome = true

/-! ## The flag projected away -/

theorem implFlag_proj (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) :
    (fun z ↦ (z.1, (z.2.1, z.2.2.1))) <$> (Γ.implFlag bad D p ω t).run s =
      (worldImpl (Γ.toGame.data D p) ω (fun _ ↦ []) t).run (s.1, s.2.1) := by
  rcases s with ⟨E', ds, f⟩
  rcases t with (n | (x | y)) | d
  · simp [implFlag, worldImpl]
    rfl
  · simp only [implFlag, worldImpl, permWith, StateT.run_mk, List.append_nil]
    simp only [Functor.map_map]
    rfl
  · simp only [implFlag, worldImpl, permWith, StateT.run_mk, List.append_nil]
    simp only [Functor.map_map]
    rfl
  · cases f <;> simp [implFlag, worldImpl, flag, toGame]

/-- **The real game with the flagged oracle is the real game**, mask by mask, from the edges `E₀`. -/
theorem realRun_flagFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) :
    realRun ((Γ.flag bad).toGame.setup D p) ((Γ.flag bad).toGame.G p A) E₀ (Γ.flag bad).toGame.d₀ ω =
      realRun (Γ.toGame.setup D p) (Γ.toGame.G p A) E₀ Γ.toGame.d₀ ω := by
  have h := map_run_simulateQ_eq (Γ.implFlag bad D p ω) (worldImpl (Γ.toGame.data D p) ω (fun _ ↦ []))
    (fun s : Γ.FState ↦ (s.1, s.2.1)) (Γ.implFlag_proj bad D p ω) (Γ.realComp D p A ω) (E₀, (Γ.d₀, none))
  unfold realRun
  rw [StateT.run'_eq, StateT.run'_eq]
  have h' := congrArg (fun X ↦ Prod.fst <$> X) h
  simp only [Functor.map_map] at h'
  exact h'

/-- **The real game with the flagged oracle is the real game**, mask by mask. -/
theorem realRun_flag (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (ω : Fin L.maskDim → K) :
    realRun ((Γ.flag bad).toGame.setup D p) ((Γ.flag bad).toGame.G p A) [] (Γ.flag bad).toGame.d₀ ω =
      realRun (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ω :=
  Γ.realRun_flagFrom bad D p A [] ω

/-- **The real experiment with the flagged oracle is the real experiment**, from the edges `E₀`. -/
theorem realExp_flagFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (samp : ProbComp (Fin L.maskDim → K)) :
    realExp ((Γ.flag bad).toGame.setup D p) ((Γ.flag bad).toGame.G p A) E₀ (Γ.flag bad).toGame.d₀ samp =
      realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) E₀ Γ.toGame.d₀ samp := by
  unfold realExp
  simp_rw [realRun_flagFrom]

/-- **The real experiment with the flagged oracle is the real experiment.** -/
theorem realExp_flag (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (samp : ProbComp (Fin L.maskDim → K)) :
    realExp ((Γ.flag bad).toGame.setup D p) ((Γ.flag bad).toGame.G p A) [] (Γ.flag bad).toGame.d₀ samp =
      realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ samp :=
  Γ.realExp_flagFrom bad D p A [] samp

/-! ## Identical until the flag -/

theorem implFreeze_inl (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : ℕ ⊕ PermutationQuery KeccakState) (s : Γ.FState) :
    (Γ.implFreeze bad D p ω (.inl t)).run s = (Γ.implFlag bad D p ω (.inl t)).run s := by
  rcases t with n | q <;> rfl

theorem worldImpl_inl_snd {Ω DS DQ DA : Type} {N : ℕ} (D : DataOracle Ω DS DQ DA N) (ω : Ω)
    (t : ℕ ⊕ PermutationQuery KeccakState) (s : PermutationEdges KeccakState × DS) :
    ∀ z ∈ support ((worldImpl D ω (fun _ ↦ []) (.inl t)).run s), z.2.2 = s.2 := by
  intro z hz
  rcases t with n | q
  · simp only [worldImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl
  · simp only [worldImpl, StateT.run_mk, support_map, Set.mem_image] at hz
    obtain ⟨u, -, rfl⟩ := hz
    rfl

theorem implFreeze_data_flagged (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (d : Γ.DQ) (E' : PermutationEdges KeccakState) (ds : Γ.DS) (hb : bad p ds d) :
    (Γ.implFreeze bad D p ω (.inr d)).run (E', (ds, none)) =
      pure ((Γ.step p 0 ds d).1, (E', ((Γ.step p 0 ds d).2, some ds))) := by
  simp [implFreeze, worldImpl, freeze, toGame, hb]

theorem implFlag_data_flagged (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (d : Γ.DQ) (E' : PermutationEdges KeccakState) (ds : Γ.DS) (hb : bad p ds d) :
    (Γ.implFlag bad D p ω (.inr d)).run (E', (ds, none)) =
      pure ((Γ.step p (L.table D ω) ds d).1, (E', ((Γ.step p (L.table D ω) ds d).2, some ds))) := by
  simp [implFlag, worldImpl, flag, toGame, hb]

theorem implFreeze_data_good (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (d : Γ.DQ) (E' : PermutationEdges KeccakState) (ds : Γ.DS) (hb : ¬ bad p ds d) :
    (Γ.implFreeze bad D p ω (.inr d)).run (E', (ds, none)) =
      (Γ.implFlag bad D p ω (.inr d)).run (E', (ds, none)) := by
  simp [implFreeze, implFlag, worldImpl, freeze, flag, toGame, hb]

theorem implFreeze_data_some (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (d : Γ.DQ) (E' : PermutationEdges KeccakState) (ds df : Γ.DS) :
    (Γ.implFreeze bad D p ω (.inr d)).run (E', (ds, some df)) =
      pure ((Γ.step p 0 ds d).1, (E', ((Γ.step p 0 ds d).2, some df))) := by
  simp [implFreeze, worldImpl, freeze, toGame]

theorem implFlag_data_some (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (d : Γ.DQ) (E' : PermutationEdges KeccakState) (ds df : Γ.DS) :
    (Γ.implFlag bad D p ω (.inr d)).run (E', (ds, some df)) =
      pure ((Γ.step p (L.table D ω) ds d).1, (E', ((Γ.step p (L.table D ω) ds d).2, some df))) := by
  simp [implFlag, worldImpl, flag, toGame]

/-- The frozen and flagged oracles agree on unflagged states, up to the event of flagging. -/
theorem agree (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : ¬ Γ.Flagged s)
    (q : (GSpec KeccakState Γ.DQ Γ.DA).Range t × Γ.FState → Prop) :
    Pr{let z ← (Γ.implFreeze bad D p ω t).run s}[q z ∧ ¬ Γ.Flagged z.2] =
      Pr{let z ← (Γ.implFlag bad D p ω t).run s}[q z ∧ ¬ Γ.Flagged z.2] := by
  rcases t with t | d
  · rw [implFreeze_inl]
  · rcases s with ⟨E', ds, f⟩
    cases f with
    | some df => exact absurd rfl hs
    | none =>
      by_cases hb : bad p ds d
      · rw [implFreeze_data_flagged Γ bad D p ω d E' ds hb, implFlag_data_flagged Γ bad D p ω d E' ds hb]
        simp [Flagged]
      · rw [implFreeze_data_good Γ bad D p ω d E' ds hb]

theorem mono_freeze (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : Γ.Flagged s) :
    ∀ z ∈ support ((Γ.implFreeze bad D p ω t).run s), Γ.Flagged z.2 := by
  intro z hz
  rcases t with t | d
  · have := worldImpl_inl_snd _ _ t s z hz
    unfold Flagged
    rw [this]
    exact hs
  · rcases s with ⟨E', ds, f⟩
    cases f with
    | none => exact absurd hs (by simp [Flagged])
    | some df =>
      rw [implFreeze_data_some] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl

theorem mono_flag (D : Fin L.dataDim → K) (p : Fin L.dv → E) (ω : Fin L.maskDim → K)
    (t : (GSpec KeccakState Γ.DQ Γ.DA).Domain) (s : Γ.FState) (hs : Γ.Flagged s) :
    ∀ z ∈ support ((Γ.implFlag bad D p ω t).run s), Γ.Flagged z.2 := by
  intro z hz
  rcases t with t | d
  · have := worldImpl_inl_snd _ _ t s z hz
    unfold Flagged
    rw [this]
    exact hs
  · rcases s with ⟨E', ds, f⟩
    cases f with
    | none => exact absurd hs (by simp [Flagged])
    | some df =>
      rw [implFlag_data_some] at hz
      simp only [support_pure, Set.mem_singleton_iff] at hz
      subst hz
      rfl

theorem prEvent_realRun_eq (X : ProbComp (Bool × Γ.FState)) :
    Pr{let b ← Prod.fst <$> X}[b = true] = Pr{let z ← X}[z.1 = true] := by
  rw [prEvent_map]

/-- Mask by mask, from the edges `E₀`: the frozen run is within the flagged run's flag of the flagged run, and
back. -/
theorem freeze_le_flag_runFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) :
    Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run (E₀, (Γ.d₀, none))}[z.1 = true] ≤
      Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[z.1 = true] +
        Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[Γ.Flagged z.2] :=
  prEvent_run_le_add_bad (Γ.implFreeze bad D p ω) (Γ.implFlag bad D p ω) Γ.Flagged
    (fun t s hs q ↦ Γ.agree bad D p ω t s hs q) (Γ.mono_freeze bad D p ω) (Γ.mono_flag bad D p ω)
    (Γ.realComp D p A ω) (E₀, (Γ.d₀, none)) (· = true)

theorem flag_le_freeze_runFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) (ω : Fin L.maskDim → K) :
    Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[z.1 = true] ≤
      Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run (E₀, (Γ.d₀, none))}[z.1 = true] +
        Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[Γ.Flagged z.2] := by
  have h := prEvent_run_le_add_bad (Γ.implFlag bad D p ω) (Γ.implFreeze bad D p ω) Γ.Flagged
    (fun t s hs q ↦ (Γ.agree bad D p ω t s hs q).symm) (Γ.mono_flag bad D p ω) (Γ.mono_freeze bad D p ω)
    (Γ.realComp D p A ω) (E₀, (Γ.d₀, none)) (· = true)
  have hb := prEvent_run_bad_eq (Γ.implFlag bad D p ω) (Γ.implFreeze bad D p ω) Γ.Flagged
    (fun t s hs q ↦ (Γ.agree bad D p ω t s hs q).symm) (Γ.mono_flag bad D p ω) (Γ.mono_freeze bad D p ω)
    (Γ.realComp D p A ω) (E₀, (Γ.d₀, none))
  rw [← hb] at h
  exact h

/-- Mask by mask: the frozen run is within the flagged run's flag of the flagged run, and back. -/
theorem freeze_le_flag_run (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (ω : Fin L.maskDim → K) :
    Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run ([], (Γ.d₀, none))}[z.1 = true] ≤
      Pr{let z ← Γ.flagRun bad D p A ω}[z.1 = true] + Pr{let z ← Γ.flagRun bad D p A ω}[Γ.Flagged z.2] :=
  Γ.freeze_le_flag_runFrom bad D p A [] ω

theorem flag_le_freeze_run (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (ω : Fin L.maskDim → K) :
    Pr{let z ← Γ.flagRun bad D p A ω}[z.1 = true] ≤
      Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run ([], (Γ.d₀, none))}[z.1 = true] +
        Pr{let z ← Γ.flagRun bad D p A ω}[Γ.Flagged z.2] :=
  Γ.flag_le_freeze_runFrom bad D p A [] ω

variable [SampleableType (Fin L.maskDim → K)]

/-- **The bad probability**: the real run (uniform mask) takes a bad step. -/
def badProb (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) : ℝ≥0∞ :=
  Pr{let z ← ($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= Γ.flagRun bad D p A}[Γ.Flagged z.2]

/-- **The bad probability from the edges `E₀`**: the real run from `E₀` (uniform mask) takes a bad step. -/
def badProbFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) : ℝ≥0∞ :=
  Pr{let z ← ($ᵗ (Fin L.maskDim → K) : ProbComp _) >>= Γ.flagRunFrom bad D p A E₀}[Γ.Flagged z.2]

theorem badProbFrom_nil (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Γ.badProbFrom bad D p A [] = Γ.badProb bad D p A := rfl

theorem prEvent_realExp_freeze (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) []
        (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] =
      ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run ([], (Γ.d₀, none))}[z.1 = true] := by
  unfold realExp
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun ω ↦ ?_
  congr 1
  unfold realRun
  rw [StateT.run'_eq]
  exact Γ.prEvent_realRun_eq _

theorem prEvent_realExp_flag (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] =
      ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        Pr{let z ← Γ.flagRun bad D p A ω}[z.1 = true] := by
  rw [← realExp_flag Γ bad]
  unfold realExp
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun ω ↦ ?_
  congr 1
  unfold realRun
  rw [StateT.run'_eq]
  exact Γ.prEvent_realRun_eq _

theorem badProb_eq (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Γ.badProb bad D p A = ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
      Pr{let z ← Γ.flagRun bad D p A ω}[Γ.Flagged z.2] := by
  unfold badProb
  rw [prEvent_bind_eq_tsum]

/-- **The bad-coin swap, one way**: the real game with `Γ` is within `badProb` of the real game with the frozen
oracle. -/
theorem real_le_freeze_add (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] ≤
      Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) []
          (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] + Γ.badProb bad D p A := by
  rw [prEvent_realExp_flag Γ bad, prEvent_realExp_freeze Γ bad, badProb_eq Γ bad, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ω ↦ ?_
  rw [← mul_add]
  gcongr
  exact Γ.flag_le_freeze_run bad D p A ω

/-- **The bad-coin swap, the other way.** -/
theorem freeze_le_real_add (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher) :
    Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) []
        (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] ≤
      Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) [] Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] +
        Γ.badProb bad D p A := by
  rw [prEvent_realExp_flag Γ bad, prEvent_realExp_freeze Γ bad, badProb_eq Γ bad, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ω ↦ ?_
  rw [← mul_add]
  gcongr
  exact Γ.freeze_le_flag_run bad D p A ω

/-! ## The swap from the edges `E₀` -/

theorem prEvent_realExp_freezeFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) E₀
        (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] =
      ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        Pr{let z ← (simulateQ (Γ.implFreeze bad D p ω) (Γ.realComp D p A ω)).run (E₀, (Γ.d₀, none))}[z.1 = true] := by
  unfold realExp
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun ω ↦ ?_
  congr 1
  unfold realRun
  rw [StateT.run'_eq]
  exact Γ.prEvent_realRun_eq _

theorem prEvent_realExp_flagFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) E₀ Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] =
      ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
        Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[z.1 = true] := by
  rw [← realExp_flagFrom Γ bad]
  unfold realExp
  rw [prEvent_bind_eq_tsum]
  refine tsum_congr fun ω ↦ ?_
  congr 1
  unfold realRun
  rw [StateT.run'_eq]
  exact Γ.prEvent_realRun_eq _

theorem badProbFrom_eq (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    Γ.badProbFrom bad D p A E₀ = ∑' ω, Pr{let w ← ($ᵗ (Fin L.maskDim → K) : ProbComp _)}[w = ω] *
      Pr{let z ← Γ.flagRunFrom bad D p A E₀ ω}[Γ.Flagged z.2] := by
  unfold badProbFrom
  rw [prEvent_bind_eq_tsum]

/-- **The bad-coin swap from the edges `E₀`, one way**: the real game from `E₀` with `Γ` is within `badProbFrom`
of the real game from `E₀` with the frozen oracle. -/
theorem real_le_freeze_addFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) E₀ Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] ≤
      Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) E₀
          (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] + Γ.badProbFrom bad D p A E₀ := by
  rw [prEvent_realExp_flagFrom Γ bad, prEvent_realExp_freezeFrom Γ bad, badProbFrom_eq Γ bad, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ω ↦ ?_
  rw [← mul_add]
  gcongr
  exact Γ.flag_le_freeze_runFrom bad D p A E₀ ω

/-- **The bad-coin swap from the edges `E₀`, the other way.** -/
theorem freeze_le_real_addFrom (D : Fin L.dataDim → K) (p : Fin L.dv → E) (A : Layout.OpeningDistinguisher)
    (E₀ : PermutationEdges KeccakState) :
    Pr{let b ← realExp ((Γ.freeze bad).toGame.setup D p) ((Γ.freeze bad).toGame.G p A) E₀
        (Γ.freeze bad).toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] ≤
      Pr{let b ← realExp (Γ.toGame.setup D p) (Γ.toGame.G p A) E₀ Γ.toGame.d₀ ($ᵗ (Fin L.maskDim → K))}[b = true] +
        Γ.badProbFrom bad D p A E₀ := by
  rw [prEvent_realExp_flagFrom Γ bad, prEvent_realExp_freezeFrom Γ bad, badProbFrom_eq Γ bad, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun ω ↦ ?_
  rw [← mul_add]
  gcongr
  exact Γ.freeze_le_flag_runFrom bad D p A E₀ ω

end TGame

end

/-- info: 'V5zCore.PlainZkTable.TGame.realExp_flag' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.realExp_flag

/-- info: 'V5zCore.PlainZkTable.TGame.real_le_freeze_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.real_le_freeze_add

/-- info: 'V5zCore.PlainZkTable.TGame.freeze_le_real_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.freeze_le_real_add

/-- info: 'V5zCore.PlainZkTable.TGame.real_le_freeze_addFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.real_le_freeze_addFrom

/-- info: 'V5zCore.PlainZkTable.TGame.freeze_le_real_addFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TGame.freeze_le_real_addFrom

end V5zCore.PlainZkTable
