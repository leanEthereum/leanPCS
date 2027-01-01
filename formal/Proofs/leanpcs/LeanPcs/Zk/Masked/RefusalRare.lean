module

public import LeanPcs.Zk.Masked.RefusalHeard
public import LeanPcs.Zk.Masked.Step.RunIdeal
public import LeanPcs.Zk.Step.IdealOpening

/-!
# The causes of a refusal, one at a time

`causeRun E`: whether an event `E` of the masks and of the last state of the strategy's run
holds, after the environment's choice. `prEvent_refusal_le` reads a refusal as the union of its
causes (`RefusalCause`); this file splits that union into the causes the proof bounds one by one,
and `lazyFalse_le` adds them up: for an environment of at most `Q` calls whose choices count the
refusals, the Merkle-lazy world on the honest table says `false` with probability at most
`refusalErrorZk Q`.
-/

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs LeanVM.Parameters LeanVM.Semantics LeanVM.Arithmetization LeanPcs.Protocol
  LeanVM.Protocol
  LeanPcs.Field LeanPcs.Protocol.Compile LeanVM.Protocol.Compile LeanVM.Protocol.Verifier
open OracleComp OracleSpec
open scoped ENNReal

variable (L) in
/-- The type of an event of the strategy's run, after a choice. -/
abbrev CauseEvent : Type :=
  (c : EnvChoice L × (RomSim × RomCache)) → Vector K (2 ^ (c.1.n + 2)) →
    (Unit × GameState c.1.n × (RomSim × RomCache)) → Prop

/-- **Whether an event of the strategy's run holds**, after the environment's choice and the state
it leaves: on an admitted layout the masks are drawn and the strategy runs in the environment.
Never on another layout. -/
noncomputable def causeRun (E : CauseEvent L) (c : EnvChoice L × (RomSim × RomCache)) :
    ProbComp Prop :=
  if L.Valid c.1.n c.1.logInvRate then
    masksLaw (c.1.n + 2) >>= fun masks ↦ E c masks <$> strategyEndRun c masks
  else pure False

theorem prEvent_map_prop {α : Type} (mx : ProbComp α) (P : α → Prop) :
    Pr{let x ← P <$> mx}[x] = Pr{let a ← mx}[P a] := by
  simp

/-- A bound on the continuations of events of `Prop` by the sum of two others survives a draw. -/
theorem pr_bind_le_add {α : Type} (mx : ProbComp α) (f g k : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b] + Pr{let b ← k a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] + Pr{let b ← mx >>= k}[b] := by
  have := prEvent_bind_le_add_of_forall_le_of_support (m := ProbComp) mx f g k (fun b ↦ b)
    (fun b ↦ b) (fun b ↦ b) (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A bound on the continuations of events of `Prop` survives a draw. -/
theorem pr_bind_le {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) {ε : ℝ≥0∞}
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ ε) : Pr{let b ← mx >>= f}[b] ≤ ε := by
  have := prEvent_bind_le_of_forall_le_of_support (m := ProbComp) mx f (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A continuation that never has the event, outside an event of the draw. -/
theorem pr_bind_le_prEvent {α : Type} (mx : ProbComp α) (f : α → ProbComp Prop) (p : α → Prop)
    (h : ∀ a ∈ support mx, ¬p a → Pr{let b ← f a}[b] = 0) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let a ← mx}[p a] := by
  have := prEvent_bind_le_prEvent_of_support (m := ProbComp) mx f p (fun b ↦ b)
    (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- A stronger event is less likely. -/
theorem causeRun_mono {E F : CauseEvent L} (h : ∀ c m z, E c m z → F c m z)
    (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun E c}[x] ≤ Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine prEvent_bind_mono _ _ _ fun m ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop]
    exact prEvent_mono _ _ _ fun z hz ↦ h _ _ _ hz
  · exact le_rfl

/-- **A union of two events** is at most the sum of their probabilities. -/
theorem causeRun_or_le (E F : CauseEvent L) (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun (fun c m z ↦ E c m z ∨ F c m z) c}[x] ≤
      Pr{let x ← causeRun E c}[x] + Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine pr_bind_le_add _ _ _ _ fun m _ ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop, prEvent_map_prop]
    exact prEvent_or_le _ _ _
  · simp

/-- The same, after the environment's choice. -/
theorem choice_or_le (mx : ProbComp (EnvChoice L × (RomSim × RomCache)))
    (E F : CauseEvent L) :
    Pr{let x ← mx >>= causeRun (fun c m z ↦ E c m z ∨ F c m z)}[x] ≤
      Pr{let x ← mx >>= causeRun E}[x] + Pr{let x ← mx >>= causeRun F}[x] :=
  pr_bind_le_add _ _ _ _ fun c _ ↦ causeRun_or_le E F c

/-- The same, from a stronger event. -/
theorem choice_mono (mx : ProbComp (EnvChoice L × (RomSim × RomCache)))
    {E F : CauseEvent L} (h : ∀ c m z, E c m z → F c m z) :
    Pr{let x ← mx >>= causeRun E}[x] ≤ Pr{let x ← mx >>= causeRun F}[x] :=
  prEvent_bind_mono _ _ _ fun c ↦ causeRun_mono h c

/-! ## Two equal leaves -/

/-- **Two leaves of the committed tables have the same bytes** with probability at most
`m2Error`. -/
theorem collide_le [ZkLayoutM2 L] (mx : ProbComp (EnvChoice L × (RomSim × RomCache))) :
    Pr{let x ← mx >>= causeRun fun c m _ ↦ PlantedCollide L c.1.n c.1.logInvRate c.1.data m}[x] ≤
      ENNReal.ofReal m2Error := by
  refine pr_bind_le _ _ fun c _ ↦ ?_
  unfold causeRun
  split_ifs with hv
  · refine (pr_bind_le_prEvent _ _
      (fun m ↦ PlantedCollide L c.1.n c.1.logInvRate c.1.data m) fun m _ hm ↦ ?_).trans
      (ZkLayoutM2.plantedCollide hv c.1.data)
    rw [prEvent_map_prop]
    exact prEvent_eq_zero_of_forall_not _ _ fun _ h ↦ hm h
  · simp

/-! ## A failed grind or a fold challenge in `K` -/

/-- **A fold challenge of level `0` of a history of the script's moves is in `K`**: one of the
first six challenges. -/
def FoldInK (history : History) : Prop :=
  ∃ (j : Nat) (c : E), j < LeanVM.Parameters.Whir.initialFold ∧ (challengesOf history)[j]? = some c ∧
    inK c = true

/-- **An opening with a fold challenge of level `0` in `K`** has its own challenges with a fold
challenge in `K`. -/
theorem opened_of_foldInK {n : Nat} {τ : GHistory n} {p : Vector E n} {v : E}
    (hmem : (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (h : FoldInK (iopPart τ)) :
    OpenedIn (fun _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) τ := by
  obtain ⟨j, c, hj, hc, hK⟩ := h
  have hα : (coinsOf (iopPart τ)).alphas[j]? = some c := by
    show ((challengesOf (iopPart τ)).take LeanVM.Parameters.Whir.initialFold)[j]? = some c
    rw [List.getElem?_take_of_lt hj]
    exact hc
  exact ⟨p, v, hmem, c, List.mem_of_getElem? hα, hK⟩

/-- A history of the script's moves with a fold challenge of level `0` in `K` is not empty. -/
theorem FoldInK.ne_nil {history : History} (h : FoldInK history) : history ≠ [] := by
  rintro rfl
  obtain ⟨j, c, -, hc, -⟩ := h
  exact absurd hc (by simp [challengesOf])

/-- **A history of the strategy with a move of the script has an opening**: the script's moves
come after an answer to `announce` that gives a point. -/
theorem announce_mem_of_follows {n : Nat} (pick : Pick n) (logInvRate : Nat)
    (masks : Vector K (2 ^ (n + 2))) (τ : GHistory n) (a : Unit)
    (hf : (gameStrategy L pick logInvRate masks).Follows τ a) (hne : iopPart τ ≠ []) :
    ∃ (p : Vector E n) (v : E), (⟨.announce, some (p, v)⟩ : (q : GMove n) × q.Answer) ∈ τ := by
  rw [gameStrategy] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ' =>
    obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
    rw [iopPart_cons_plant] at hne
    rw [attemptMoves] at hz
    cases τ' with
    | nil => exact absurd hz Rpm.Free.not_follows_query_nil
    | cons y' τ'' =>
      obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hz
      rw [iopPart_cons_announce] at hne
      rcases r with _ | ⟨p, v⟩
      · rw [openingMoves] at hr
        obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
        exact absurd rfl hne
      · exact ⟨p, v, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- **A fold challenge of level `0` in `K`**: six uniform challenges, each in `K` with
probability `2^-128`. -/
noncomputable def foldError : ℝ := 6 / 2 ^ 128

/-- **A fold challenge of level `0` of the ideal opening is in `K`** with probability at most
`foldError`: six uniform challenges, each in `K` with probability `2^-128`. -/
theorem idealOpening_foldInK_le {n : Nat} (p : Vector E n) (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) p
        queries}[b] ≤ ENNReal.ofReal foldError := by
  rw [idealOpening_eq]
  refine (prEvent_bind_mono _ _ (fun a ↦ pure (∃ i, inK (a i) = true)) fun a ↦ ?_).trans ?_
  · refine prEvent_bind_le _ _ fun positions _ ↦ le_of_eq ?_
    exact congrArg (fun P : Prop ↦ prEvent (pure P : ProbComp Prop))
      (propext (by simp [List.mem_ofFn]))
  · rw [bind_pure_comp]
    refine (prEvent_uniform_exists_inK_le LeanVM.Parameters.Whir.initialFold).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp [foldError, LeanVM.Parameters.Whir.initialFold]

/-- **A view of challenges has a fold challenge in `K` exactly when they have one.** -/
theorem StopView.exists_inK_iff {coins c : Level0Coins} (hv : StopView coins c) :
    (∃ x ∈ c.alphas, inK x = true) ↔ ∃ x ∈ coins.alphas, inK x = true := by
  unfold StopView at hv
  split at hv
  · rw [hv]
  · next j hsome =>
    obtain ⟨hj, hjK, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq hv.1 (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    exact ⟨fun _ ↦ ⟨_, List.getElem_mem hj, hjK⟩, fun _ ↦ ⟨_, List.mem_of_getElem? hcj, hjK⟩⟩

/-- **A view of the challenges of the ideal opening has a fold challenge in `K`** with
probability at most `foldError`: it has one exactly when the challenges have one. -/
theorem idealOpening_view_foldInK_le {n : Nat} (p : Vector E n) (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening
        (fun _ coins ↦ ∃ c, StopView coins c ∧ ∃ x ∈ c.alphas, inK x = true) p queries}[b] ≤
      ENNReal.ofReal foldError := by
  refine (prEvent_mono (idealDraws queries) _ _ fun y h ↦ ?_).trans
    (idealOpening_foldInK_le p queries)
  obtain ⟨c, hv, hc⟩ := h
  exact (StopView.exists_inK_iff hv).mp hc

/-- **A fold challenge of level `0` in `K`, or a grind that finds no nonce**, in the run of the
strategy after the choice of an environment of at most `Q` calls: with probability at most
`foldError` plus the freshness term and the term of the proofs of work. -/
theorem foldInK_or_grindFails_le [ZkLayoutFacts L] {env : Environment L} {Q : Nat}
    (hD : env.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas (realPick L) fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true}[b] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono (realPick L) (fun choice masks τ g hf h ↦ ?_) _).trans
    (run_le_ideal hD (fun _ _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) _
      fun n logInvRate _ p _ queries _ ↦ idealOpening_view_foldInK_le p queries)
  rcases h with hfold | h
  · obtain ⟨p, v, hmem⟩ := announce_mem_of_follows _ _ masks τ () hf hfold.ne_nil
    exact .inr (.inl (opened_of_foldInK hmem hfold))
  · exact .inr (.inr h)

variable (L) in
/-- **A grind found no nonce, or one of the six fold challenges of level `0` is in `K`**, read
from the driver's last state. -/
def foldOrGrind : CauseEvent L := fun _ _ z ↦
  z.2.1.driver.failed = true ∨
    ∃ x ∈ (challengesOf z.2.1.driver.heard).take LeanVM.Parameters.Whir.initialFold, inK x = true

/-- The challenges of the driver's history that are in `K` are those of the game's history. -/
theorem foldInK_of_mem {history : History} {x : E}
    (hx : x ∈ (challengesOf history).take LeanVM.Parameters.Whir.initialFold) (hK : inK x = true) :
    FoldInK history := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_take] at hj
  split_ifs at hj with hjl
  exact ⟨j, x, hjl, hj, hK⟩

/-- A bound on the continuations of events of `Prop`, on the possible draws, survives a draw. -/
theorem pr_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] := by
  have := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) mx f g (fun b ↦ b)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- **The driver's reading of a failed grind or a fold challenge in `K`** is the history's. -/
theorem foldOrGrind_le_runHas (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun (foldOrGrind L) c}[x] ≤
      Pr{let x ← runHas (realPick L)
          (fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true) c}[x] := by
  unfold causeRun runHas
  split_ifs with hv
  · refine pr_bind_mono _ _ _ fun masks _ ↦ ?_
    rw [prEvent_map_prop, strategyEndRun, Rpm.Free.interp_run_eq_map_runTrace, prEvent_map,
      prEvent_map_prop]
    refine prEvent_mono_of_support _ _ _ fun y hy hfold ↦ ?_
    have hh := heard_gameStrategy (realPick L c.1.n c.1.data) c.1.logInvRate masks
      (GameState.start c.1.n, c.2) rfl y hy
    rcases hfold with hf | ⟨x, hx, hK⟩
    · exact .inr hf
    · refine .inl (foldInK_of_mem ?_ hK)
      rw [← hh]
      exact hx
  · exact le_rfl

/-- **A grind found no nonce, or a fold challenge of level `0` is in `K`**, with probability at
most `foldError`, the freshness term and the term of the proofs of work. -/
theorem foldOrGrind_le [ZkLayoutFacts L] {env : Environment L} {Q : Nat}
    (hD : env.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun (foldOrGrind L)}[x] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_bind_mono _ _ _ foldOrGrind_le_runHas).trans (foldInK_or_grindFails_le hD)

/-! ## The refusals of the Merkle-lazy world -/

/-- **The error of the refusals of the Merkle-lazy world**, the sum of the causes' errors:
`6 / 2^128` a fold challenge of level `0` in `K`, `(Q + 2^34) / 2^191 + (Q + 2^36) / 2^309` the
freshness of the opening's challenges, `1 / 2^200` a grind that finds no nonce, and `m2Error` two
equal leaves. -/
noncomputable def refusalErrorZk (Q : Nat) : ℚ :=
  6 / 2 ^ 128 + (((Q : ℚ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℚ) + 2 ^ 36) / 2 ^ 309) + 1 / 2 ^ 200 +
    m2Error

theorem refusalErrorZk_nonneg (Q : Nat) : 0 ≤ refusalErrorZk Q := by
  unfold refusalErrorZk m2Error
  positivity

variable (L) in
/-- The two causes of a refusal. -/
def twoCauses : CauseEvent L := fun c m z ↦
  foldOrGrind L c m z ∨ PlantedCollide L c.1.n c.1.logInvRate c.1.data m

/-- A refusal is a cause among the two. -/
theorem refusalCause_imp (c : EnvChoice L × (RomSim × RomCache)) (m z) :
    RefusalCause c m z → twoCauses L c m z := by
  unfold twoCauses RefusalCause OpenCause foldOrGrind
  rintro (h | h | h)
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr h

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 400 in
/-- **The Merkle-lazy world says `false` to an environment that counts the refusals** with
probability at most `refusalErrorZk Q`: an environment of at most `Q` calls whose choices count the
refusals (`CountsRefusals`). -/
theorem lazyFalse_le [ZkLayoutFacts L] [ZkLayoutM2 L] {env : Environment L} {Q : ℕ}
    (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅)), CountsRefusals c.1) :
    Pr{let b ← lazyWorld (realPick L) env}[b = false] ≤
      ENNReal.ofReal (refusalErrorZk Q : ℝ) := by
  refine (prEvent_refusal_le env hcount).trans ?_
  set mx := choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) with hmx
  have h1 : Pr{let x ← mx >>= refusalCauses}[x] ≤ Pr{let x ← mx >>= causeRun (twoCauses L)}[x] :=
    choice_mono _ fun c m z h ↦ refusalCause_imp c m z h
  refine h1.trans ((choice_or_le _ _ _).trans ?_)
  refine (add_le_add (foldOrGrind_le hD) (collide_le _)).trans (le_of_eq ?_)
  have p2 : 0 ≤ foldError := by unfold foldError; positivity
  have p3 : 0 ≤ freshError Q := by unfold freshError; positivity
  have p4 : 0 ≤ grindError := by unfold grindError; positivity
  have p6 : (0 : ℝ) ≤ (m2Error : ℝ) := by unfold m2Error; positivity
  rw [← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (add_nonneg p2 p3) p4,
    ← ENNReal.ofReal_add (add_nonneg (add_nonneg p2 p3) p4) p6]
  congr 1
  unfold refusalErrorZk foldError freshError grindError
  push_cast
  ring

end LeanPcs.Zk.Masked

end
