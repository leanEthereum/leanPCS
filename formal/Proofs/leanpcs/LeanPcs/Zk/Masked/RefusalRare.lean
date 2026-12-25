module

public import LeanPcs.Zk.Masked.RefusalDecide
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

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Verifier.Compile Spec.Verifier
open OracleComp OracleSpec
open scoped ENNReal

variable (L) in
/-- The type of an event of the strategy's run, after a choice. -/
abbrev CauseEvent : Type :=
  (c : EnvChoice L × (RomSim × RomCache)) → List (Vector K (2 ^ (c.1.n + 2))) →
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
theorem causeRun_mono [ZkLayoutFacts L] [ZkLayoutM2 L] {E F : CauseEvent L} (h : ∀ c m z, E c m z → F c m z)
    (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun E c}[x] ≤ Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine prEvent_bind_mono _ _ _ fun m ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop]
    exact prEvent_mono _ _ _ fun z hz ↦ h _ _ _ hz
  · exact le_rfl

/-- **A union of two events** is at most the sum of their probabilities. -/
theorem causeRun_or_le [ZkLayoutFacts L] [ZkLayoutM2 L] (E F : CauseEvent L) (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun (fun c m z ↦ E c m z ∨ F c m z) c}[x] ≤
      Pr{let x ← causeRun E c}[x] + Pr{let x ← causeRun F c}[x] := by
  unfold causeRun
  split_ifs
  · refine pr_bind_le_add _ _ _ _ fun m _ ↦ ?_
    rw [prEvent_map_prop, prEvent_map_prop, prEvent_map_prop]
    exact prEvent_or_le _ _ _
  · simp

/-- The same, after the environment's choice. -/
theorem choice_or_le [ZkLayoutFacts L] [ZkLayoutM2 L] (mx : ProbComp (EnvChoice L × (RomSim × RomCache)))
    (E F : CauseEvent L) :
    Pr{let x ← mx >>= causeRun (fun c m z ↦ E c m z ∨ F c m z)}[x] ≤
      Pr{let x ← mx >>= causeRun E}[x] + Pr{let x ← mx >>= causeRun F}[x] :=
  pr_bind_le_add _ _ _ _ fun c _ ↦ causeRun_or_le E F c

/-- The same, from a stronger event. -/
theorem choice_mono [ZkLayoutFacts L] [ZkLayoutM2 L] (mx : ProbComp (EnvChoice L × (RomSim × RomCache)))
    {E F : CauseEvent L} (h : ∀ c m z, E c m z → F c m z) :
    Pr{let x ← mx >>= causeRun E}[x] ≤ Pr{let x ← mx >>= causeRun F}[x] :=
  prEvent_bind_mono _ _ _ fun c ↦ causeRun_mono h c

/-! ## Two equal leaves -/

/-- **Two leaves of the committed tables have the same bytes** with probability at most
`m2Error`. -/
theorem collide_le [ZkLayoutFacts L] [ZkLayoutM2 L] (mx : ProbComp (EnvChoice L × (RomSim × RomCache))) :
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
six challenges after the first. -/
def FoldInK (history : History) : Prop :=
  ∃ (j : Nat) (c : E), j < Spec.Verifier.Whir.initialFold ∧ (challengesOf history)[j + 1]? = some c ∧
    inK c = true

/-- **An opening with a fold challenge of level `0` in `K`** has its own challenges with a fold
challenge in `K`. -/
theorem opened_of_foldInK {n : Nat} {τ : GHistory n} {o : E} {p : Vector E n} {v : E}
    {z' : List E} (hmem : (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ)
    (h : FoldInK (iopPart τ)) :
    OpenedIn (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) τ := by
  obtain ⟨j, c, hj, hc, hK⟩ := h
  have hα : (coinsOf (iopPart τ)).alphas[j]? = some c := by
    show (((challengesOf (iopPart τ)).drop 1).take Spec.Verifier.Whir.initialFold)[j]? = some c
    rw [List.getElem?_take_of_lt hj, List.getElem?_drop, Nat.add_comm]
    exact hc
  exact ⟨o, p, v, z', hmem, c, List.mem_of_getElem? hα, hK⟩

/-- A history of the script's moves with a fold challenge of level `0` in `K` is not empty. -/
theorem FoldInK.ne_nil {history : History} (h : FoldInK history) : history ≠ [] := by
  rintro rfl
  obtain ⟨j, c, -, hc, -⟩ := h
  exact absurd hc (by simp [challengesOf])

/-- **A history of the strategy with a move of the script has an opening**: the script's moves
come after an answer to `announce` that gives a point. -/
theorem announce_mem_of_follows [ZkLayoutFacts L] [ZkLayoutM2 L] {n : Nat} (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy L pick logInvRate masks).Follows τ a → iopPart τ ≠ [] →
        ∃ (o : E) (p : Vector E n) (v : E) (z' : List E),
          (⟨.announce o, some (p, v, z')⟩ : (q : GMove n) × q.Answer) ∈ τ
  | [], τ, a, hf, hne => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    exact absurd rfl hne
  | m :: rest, τ, a, hf, hne => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      rw [iopPart_cons_plant] at hne
      by_cases hacc : (z.2.all fun x ↦ !inK x) = true
      · have hz' : (attemptMoves L pick logInvRate m z.1).Follows τ' a := by
          simp only [hacc, ↓reduceIte] at hz
          exact hz
        rw [attemptMoves] at hz'
        cases τ' with
        | nil => exact absurd hz' Rpm.Free.not_follows_query_nil
        | cons y' τ'' =>
          obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hz'
          rw [iopPart_cons_announce] at hne
          rcases r with _ | ⟨p, v, z'⟩
          · rw [openingMoves] at hr
            obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
            exact absurd rfl hne
          · exact ⟨_, p, v, z', List.mem_cons_of_mem _ List.mem_cons_self⟩
      · have hz' : (gameStrategy L pick logInvRate rest).Follows τ' a := by
          simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
          exact hz
        obtain ⟨o, p, v, z', hmem⟩ := announce_mem_of_follows pick logInvRate rest τ' a hz' hne
        exact ⟨o, p, v, z', List.mem_cons_of_mem _ hmem⟩

/-- **A fold challenge of level `0` in `K`**: six uniform challenges, each in `K` with
probability `2^-128`. -/
noncomputable def foldError : ℝ := 6 / 2 ^ 128

/-- **A fold challenge of level `0` of the ideal opening is in `K`** with probability at most
`foldError`: six uniform challenges, each in `K` with probability `2^-128`. -/
theorem idealOpening_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening (fun _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  rw [idealOpening_eq]
  refine prEvent_bind_le _ _ fun w _ ↦ ?_
  refine (prEvent_bind_mono _ _ (fun a ↦ pure (∃ i, inK (a i) = true)) fun a ↦ ?_).trans ?_
  · refine prEvent_bind_le _ _ fun positions _ ↦ le_of_eq ?_
    exact congrArg (fun P : Prop ↦ prEvent (pure P : ProbComp Prop))
      (propext (by simp [List.mem_ofFn]))
  · rw [bind_pure_comp]
    refine (prEvent_uniform_exists_inK_le Spec.Verifier.Whir.initialFold).trans
      (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    simp [foldError, Spec.Verifier.Whir.initialFold]

/-- **A view of challenges has a fold challenge in `K` exactly when they have one.** -/
theorem StopView.exists_inK_iff {coins c : Level0Coins} (hv : StopView coins c) :
    (∃ x ∈ c.alphas, inK x = true) ↔ ∃ x ∈ coins.alphas, inK x = true := by
  unfold StopView at hv
  split at hv
  · rw [hv]
  · next j hsome =>
    obtain ⟨hj, hjK, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hsome
    have hcj : c.alphas[j]? = some coins.alphas[j] := by
      rw [getElem?_eq_of_take_eq hv.2.1 (Nat.lt_add_one j), List.getElem?_eq_getElem hj]
    exact ⟨fun _ ↦ ⟨_, List.getElem_mem hj, hjK⟩, fun _ ↦ ⟨_, List.mem_of_getElem? hcj, hjK⟩⟩

/-- **A view of the challenges of the ideal opening has a fold challenge in `K`** with
probability at most `foldError`: it has one exactly when the challenges have one. -/
theorem idealOpening_view_foldInK_le {n : Nat} (choose : List E → Vector E n × E)
    (queries : ProbComp (List Nat)) :
    Pr{let b ← idealOpening
        (fun _ _ coins ↦ ∃ c, StopView coins c ∧ ∃ x ∈ c.alphas, inK x = true) choose
        queries}[b] ≤ ENNReal.ofReal foldError := by
  refine (prEvent_mono (idealDraws choose queries) _ _ fun y h ↦ ?_).trans
    (idealOpening_foldInK_le choose queries)
  obtain ⟨c, hv, hc⟩ := h
  exact (StopView.exists_inK_iff hv).mp hc

/-- **A fold challenge of level `0` in `K`, or a grind that finds no nonce**, in the run of the
strategy after the choice of an environment of at most `Q` calls, at a layout that admits every
out-of-domain point: with probability at most `foldError` plus the freshness term and the term of
the proofs of work. -/
theorem foldInK_or_grindFails_le [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] (hok : ∀ z, L.oodOk z)
    {env : Environment L} {Q : Nat} (hD : env.CallsAtMost Q) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas (realPick L) fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true}[b] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  refine (prEvent_runHas_mono (realPick L) (fun choice masks τ g hf h ↦ ?_) _).trans
    (run_le_ideal hD (fun _ _ _ _ coins ↦ ∃ x ∈ coins.alphas, inK x = true) _
      (fun n logInvRate _ choose _ queries _ ↦ idealOpening_view_foldInK_le choose queries)
      fun _ _ _ z _ h ↦ absurd (hok z) h)
  rcases h with hfold | h
  · obtain ⟨o, p, v, z', hmem⟩ := announce_mem_of_follows _ _ masks τ () hf hfold.ne_nil
    exact .inr (.inl (opened_of_foldInK hmem hfold))
  · exact .inr (.inr h)

variable (L) in
/-- **A grind found no nonce, or one of the six fold challenges of level `0` is in `K`**, read
from the driver's last state. -/
def foldOrGrind : CauseEvent L := fun _ _ z ↦
  z.2.1.driver.failed = true ∨
    ∃ x ∈ ((challengesOf z.2.1.driver.heard).drop 1).take Spec.Verifier.Whir.initialFold, inK x = true

/-- The challenges of the driver's history that are in `K` are those of the game's history. -/
theorem foldInK_of_mem {history : History} {x : E}
    (hx : x ∈ ((challengesOf history).drop 1).take Spec.Verifier.Whir.initialFold) (hK : inK x = true) :
    FoldInK history := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
  rw [List.getElem?_take] at hj
  split_ifs at hj with hjl
  · rw [List.getElem?_drop] at hj
    exact ⟨j, x, hjl, by rwa [Nat.add_comm] at hj, hK⟩

/-- A bound on the continuations of events of `Prop`, on the possible draws, survives a draw. -/
theorem pr_bind_mono {α : Type} (mx : ProbComp α) (f g : α → ProbComp Prop)
    (h : ∀ a ∈ support mx, Pr{let b ← f a}[b] ≤ Pr{let b ← g a}[b]) :
    Pr{let b ← mx >>= f}[b] ≤ Pr{let b ← mx >>= g}[b] := by
  have := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) mx f g (fun b ↦ b)
    (fun b ↦ b) (by simpa only [id_map'] using h)
  simpa only [id_map'] using this

/-- **The driver's reading of a failed grind or a fold challenge in `K`** is the history's. -/
theorem foldOrGrind_le_runHas [ZkLayoutFacts L] [ZkLayoutM2 L] (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun (foldOrGrind L) c}[x] ≤
      Pr{let x ← runHas (realPick L) (fun _ τ g ↦ FoldInK (iopPart τ) ∨ g.driver.failed = true) c}[x] := by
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
theorem foldOrGrind_le [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] (hok : ∀ z, L.oodOk z) {env : Environment L} {Q : Nat}
    (hD : env.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun (foldOrGrind L)}[x] ≤
      ENNReal.ofReal foldError + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
  (prEvent_bind_mono _ _ _ foldOrGrind_le_runHas).trans (foldInK_or_grindFails_le hok hD)

/-! ## The sources of the simulator's edges -/

variable (L) in
/-- **Two edges of the simulator have one source**, read from the simulator's last state. -/
def srcDup : CauseEvent L := fun _ _ z ↦ ¬SrcNodup z.2.2.1

/-- The end of the game only adds edges to the simulator's. -/
theorem not_srcNodup_gamePost [ZkLayoutFacts L] {choice : EnvChoice L}
    (z : Unit × GameState choice.n × (RomSim × RomCache)) (h : ¬SrcNodup z.2.2.1) :
    ∀ b ∈ support (gamePost plainBase choice z), ¬SrcNodup b.2.1 := by
  intro b hb hn
  have hb' : ((b.1, b.2.1), b.2.2) ∈ support (runS (gameEnd choice z.2.1) z.2.2.1 z.2.2.2) :=
    mem_support_inRom_run hb
  exact h (hn.of_suffix (runS_edges_suffix _ _ _ _ hb'))

/-- **The edges of the simulator keep distinct sources through the tail of the game.** -/
theorem srcDup_le_tail [ZkLayoutFacts L] [ZkLayoutM2 L] (c : EnvChoice L × (RomSim × RomCache)) :
    Pr{let x ← causeRun (srcDup L) c}[x] ≤
      Pr{let b ← strategyTail plainBase (realPick L) c}[¬SrcNodup b.2.1] := by
  unfold causeRun strategyTail
  split_ifs with hv
  · have := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp) (masksLaw (c.1.n + 2))
      (fun masks ↦ srcDup L c masks <$> strategyEndRun c masks)
      (fun masks ↦ strategyEndRun c masks >>= gamePost plainBase c.1) (fun b ↦ b)
      (fun b ↦ ¬SrcNodup b.2.1) (fun masks _ ↦ ?_)
    · simpa only [id_map'] using this
    · have h := prEvent_le_prEvent_bind_of_support (strategyEndRun c masks)
        (gamePost plainBase c.1) (fun z ↦ ¬SrcNodup z.2.2.1) (fun b ↦ ¬SrcNodup b.2.1)
        fun z _ hz ↦ prEvent_eq_one_of_forall_mem_support _ _ (not_srcNodup_gamePost z hz)
      simp only [id_map']
      exact h
  · simp

/-- **Two edges of the simulator have one source** with probability at most
`n² / 2^1600`, for an environment of at most `n - 2^82` calls. -/
theorem srcDup_le [ZkLayoutFacts L] [ZkLayoutM2 L] {env : Environment L} {Q : Nat} (hD : env.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun (srcDup L)}[x] ≤
      (((Q + 2 ^ 82) * (Q + 2 ^ 82) : ℕ) : ℝ≥0∞) / 2 ^ 1600 := by
  set s0 : RomSim × RomCache := (Common.SimState.init Common.KState320.zero, ∅) with hs0
  have h1 := prEvent_bind_mono_of_forall_le_of_support (m := ProbComp)
    (choiceRun plainBase env s0)
    (causeRun (srcDup L)) (strategyTail plainBase (realPick L)) (fun b ↦ b) (fun b ↦ ¬SrcNodup b.2.1)
    (fun c _ ↦ by simpa only [id_map'] using srcDup_le_tail c)
  simp only [id_map'] at h1
  refine h1.trans ?_
  change Pr{let b ← strategyRun plainBase (realPick L) env s0}[¬SrcNodup b.2.1] ≤ _
  have h2 : Pr{let b ← strategyRun plainBase (realPick L) env s0}[¬SrcNodup b.2.1] =
      Pr{let w ← runS (lazyGame false (realPick L) env) s0.1 s0.2}[¬SrcNodup w.1.2] := by
    have e := inRom_lazyGame plainBase (fun _ ↦ rfl) inRom_plainBase_coin (realPick L) env s0
    rw [e.symm, inRom_run, prEvent_map]
  refine (le_of_eq h2).trans ?_
  have := srcNodup_run_le (lazyGame false (realPick L) env) (Q + 2 ^ 82) 0
    (Common.SimState.init Common.KState320.zero) ∅ (lazyGame_cost (realPick L) env Q hD)
    (by simp [Common.SimState.init]) (by simp [SrcNodup, Common.SimState.init])
  simpa using this

/-! ## No commitment is made -/

/-- **The first attempt's refusal**, in closed form with the largest layout: a coordinate of the
out-of-domain point in `K` (`32 / 2^128`) and the freshness of the planted root and of the inputs
of the point. -/
noncomputable def refuseHeadError (Q : Nat) : ℝ := 32 / 2 ^ 128 + ((Q : ℝ) + 2 ^ 40) / 2 ^ 200

variable (L) in
/-- No way to decide at the end. -/
def decideNone : CauseEvent L := fun _ _ z ↦ z.2.1.decide = none

/-- **The states after the environment's choice have size at most `Q`.** -/
theorem choiceRun_sized [ZkLayoutFacts L] {env : Environment L} {Q : Nat} (hD : env.CallsAtMost Q)
    {c : EnvChoice L × (RomSim × RomCache)}
    (hc : c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅))) : Sized Q c.2.1 c.2.2 := by
  have hX : Common.QueryCostAtMost (lazyOps.env env >>= fun a ↦ pure a) callCost (Q + 0) :=
    embedE_bind_cost callCost askE_callCost env
      (fun (i : Commitment × Option Proof) c ↦ c.choosePoint i.1 >>= fun pd ↦ pd.2 i.2) pure Q 0
      (⟨default, 0⟩, none) (fun i ↦ hD i.1 i.2) fun _ _ _ ↦ Common.isWeightBound_pure _ _ _
  rw [bind_pure] at hX
  have hmem := mem_support_inRom_run (X := lazyOps.env env) hc
  simpa using sized_of_mem_support_runS _ hX sized_init _ hmem

/-- **One attempt is refused rarely**: from states of the oracles of size at most `N`, on an
admitted layout, the first attempt of the commitment is refused with probability at most
`attemptErrorTight n N`. -/
theorem attempt_refused_le_tight {N : Nat} {s : RomSim} {c : RomCache} (h : Sized N s c)
    {n logInvRate : Nat} (hv : L.Valid n logInvRate) (pick : Pick n)
    (m : Vector K (2 ^ (n + 2))) :
    Pr{let w ← runS (lazyCommit lazyOps pick logInvRate [m]) s c}[w.1.1 = none] ≤
      ENNReal.ofReal (attemptErrorTight n N) := by
  have hb := attempt_refused_le_exact h hv pick m
  obtain ⟨⟨-, h2, -, h4⟩, -⟩ := hv.zk
  dsimp only at h2 h4
  unfold Spec.LeanPcs.maxVariables at h2
  exact hb.trans (attemptBound_le (by omega) (by omega))

/-- **No commitment is made** with probability at most `refuseHeadError Q`: the first attempt is
refused. -/
theorem decideNone_le [ZkLayoutFacts L] [ZkLayoutM2 L] {env : Environment L} {Q : Nat} (hD : env.CallsAtMost Q) :
    Pr{let x ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        causeRun (decideNone L)}[x] ≤ ENNReal.ofReal (refuseHeadError Q) := by
  refine pr_bind_le _ _ fun c hc ↦ ?_
  have hsz := choiceRun_sized hD hc
  unfold causeRun
  split_ifs with hv
  · refine pr_bind_le _ _ fun masks hm ↦ ?_
    have hlen := length_of_mem_support_masksLaw hm
    obtain ⟨m, rest, rfl⟩ : ∃ m rest, masks = m :: rest := by
      rcases masks with _ | ⟨m, rest⟩
      · simp [zkAttempts] at hlen
      · exact ⟨m, rest, rfl⟩
    have h1 := decide_none_le (choice := c.1) (realPick L c.1.n c.1.data) c.1.logInvRate m rest c.2
    set R := runS (lazyCommit lazyOps (realPick L c.1.n c.1.data) c.1.logInvRate [m]) c.2.1 c.2.2
      with hR
    have h2 : Pr{let y ← (gameEnv plainBase c.1 .plant).run (GameState.start c.1.n, c.2)}[
        ¬ ((y.1.2.all fun x ↦ !inK x) = true)] ≤ Pr{let w ← R}[w.1.1 = none] := by
      rw [gameEnv_plant_lazyCommit, prEvent_map]
      exact plant_refused_le hv _ m c.2.1 c.2.2
    have h3 := attempt_refused_le_tight hsz hv (realPick L c.1.n c.1.data) m
    have hn : c.1.n ≤ 30 := by
      have h2 := hv.zk.1.2.1
      dsimp only at h2
      unfold Spec.LeanPcs.maxVariables at h2
      omega
    have h4 : attemptErrorTight c.1.n Q ≤ refuseHeadError Q := by
      unfold attemptErrorTight refuseHeadError
      have : (c.1.n : ℝ) + 2 ≤ 32 := by exact_mod_cast (by omega : c.1.n + 2 ≤ 32)
      have := div_le_div_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      linarith
    rw [prEvent_map_prop]
    exact (h1.trans (h2.trans h3)).trans (ENNReal.ofReal_le_ofReal h4)
  · simp

/-! ## The refusals of the Merkle-lazy world -/

/-- **Two edges of the simulator have one source**, the error: at most `(Q + 2^82)` calls of `H`,
`π` and `π⁻¹`, each an inverse call that draws a source among at most as many. -/
noncomputable def srcNodupError (Q : Nat) : ℚ := ((Q : ℚ) + 2 ^ 82) ^ 2 / 2 ^ 1600

/-- **The error of the refusals of the Merkle-lazy world**, the sum of the causes' errors:
`32 / 2^128 + (Q + 2^40) / 2^200` the first commitment refused (a coordinate of the out-of-domain
point in `K`, and the freshness of its inputs), `6 / 2^128` a fold challenge of level `0` in `K`,
`(Q + 2^34) / 2^191 + (Q + 2^36) / 2^309` the freshness of the opening's challenges, `1 / 2^200` a grind
that finds no nonce, `m2Error` two equal leaves, and `srcNodupError Q` two edges of the simulator
with one source. -/
noncomputable def refusalErrorZk (Q : Nat) : ℚ :=
  (32 / 2 ^ 128 + ((Q : ℚ) + 2 ^ 40) / 2 ^ 200) + 6 / 2 ^ 128 +
    (((Q : ℚ) + 2 ^ 34) / 2 ^ 191 + ((Q : ℚ) + 2 ^ 36) / 2 ^ 309) + 1 / 2 ^ 200 + m2Error +
      srcNodupError Q

theorem refusalErrorZk_nonneg (Q : Nat) : 0 ≤ refusalErrorZk Q := by
  unfold refusalErrorZk srcNodupError m2Error
  positivity

variable (L) in
/-- The four causes of a refusal. -/
def fourCauses : CauseEvent L := fun c m z ↦ decideNone L c m z ∨ (foldOrGrind L c m z ∨
  (srcDup L c m z ∨ PlantedCollide L c.1.n c.1.logInvRate c.1.data m))

/-- A refusal is a cause among the four. -/
theorem refusalCause_imp (c : EnvChoice L × (RomSim × RomCache)) (m z) :
    RefusalCause c m z → fourCauses L c m z := by
  unfold fourCauses RefusalCause OpenCause decideNone foldOrGrind srcDup
  rintro (h | h | h | h | h)
  · exact .inl h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr h))
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr h))

-- The bound's constants are powers of two past `2^256`.
set_option exponentiation.threshold 1700 in
/-- **The Merkle-lazy world says `false` to an environment that counts the refusals** with
probability at most `refusalErrorZk Q`: an environment of at most `Q` calls whose choices count the
refusals (`CountsRefusals`), at a layout that admits every out-of-domain point. -/
theorem lazyFalse_le [ZkLayoutFacts L] [ZkLayoutM2 L] [ZkLayoutRare L] (hok : ∀ z, L.oodOk z) {env : Environment L} {Q : ℕ}
    (hD : env.CallsAtMost Q)
    (hcount : ∀ c ∈ support (choiceRun plainBase env
      (Common.SimState.init Common.KState320.zero, ∅)), CountsRefusals c.1) :
    Pr{let b ← lazyWorld false (realPick L) env}[b = false] ≤
      ENNReal.ofReal (refusalErrorZk Q : ℝ) := by
  refine (prEvent_refusal_le env hcount).trans ?_
  set mx := choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) with hmx
  have h1 : Pr{let x ← mx >>= refusalCauses}[x] ≤ Pr{let x ← mx >>= causeRun (fourCauses L)}[x] :=
    choice_mono _ fun c m z h ↦ refusalCause_imp c m z h
  refine h1.trans ((choice_or_le _ _ _).trans ?_)
  refine (add_le_add (decideNone_le hD) ((choice_or_le _ _ _).trans
    (add_le_add (foldOrGrind_le hok hD) ((choice_or_le _ _ _).trans
      (add_le_add (srcDup_le hD) (collide_le _)))))).trans (le_of_eq ?_)
  have p1 : 0 ≤ refuseHeadError Q := by unfold refuseHeadError; positivity
  have p2 : 0 ≤ foldError := by unfold foldError; positivity
  have p3 : 0 ≤ freshError Q := by unfold freshError; positivity
  have p4 : 0 ≤ grindError := by unfold grindError; positivity
  have p5 : (0 : ℝ) ≤ (((Q + 2 ^ 82) * (Q + 2 ^ 82) : ℕ) : ℝ) / 2 ^ 1600 := by positivity
  have p6 : (0 : ℝ) ≤ (m2Error : ℝ) := by unfold m2Error; positivity
  rw [natCast_div_two_pow, ← ENNReal.ofReal_add p2 p3, ← ENNReal.ofReal_add (add_nonneg p2 p3) p4,
    ← ENNReal.ofReal_add p5 p6, ← ENNReal.ofReal_add (add_nonneg (add_nonneg p2 p3) p4)
      (add_nonneg p5 p6), ← ENNReal.ofReal_add p1
      (add_nonneg (add_nonneg (add_nonneg p2 p3) p4) (add_nonneg p5 p6))]
  congr 1
  unfold refusalErrorZk srcNodupError refuseHeadError foldError freshError grindError
  push_cast
  ring

end LeanPcs.Zk.Masked

end
