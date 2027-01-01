module

public import Pi2.Sound.ChainDefs
public import Pi2.Sound.CommitFacts
public import PcsUse.Rate.Run

/-!
# π2's chain in the experiment

The verifier's calls, recorded: the label and every chain message are sponge runs whose ends give the seed and the
rates (`VerRuns`, `ChainRuns`, `always_recorded_reduceF`). An event decided before a continuation is no likelier than
an event of the part before it (`Pr_runFrom_prefix_le`), which cuts the experiment after the chain (`OutcomeV`).
-/

@[expose] public section

open Security

namespace Pi2.Sound

open Spec LeanVM.Parameters Spec.Pi2 LeanPcs.Protocol LeanPcs.Field
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open Security.Recursion (Setup Adversary)
open Spec LeanVM.Parameters Spec.Pi2 LeanPcs.Protocol LeanPcs.Field LeanVM.Protocol
open Pi1.Sound.Chain PcsUse.Rate
open Security.Recursion (Setup Adversary deployments instanceAt circuitAt)
open Security.Frame (recorded)
open PcsUse (Always RunIn FwdIn)

/-- The state chain message `k` starts with: the start `st` for `k = 0`, else rate `k − 1`'s first `40` bytes. -/
def stateAt (st : Bytes) (rs : List Bytes) (k : ℕ) : Bytes :=
  (st :: rs.map (·.take Spec.Chain.stateBytes)).getD k []

/-- **A chain's runs**: its rates as many as its segments, each the run end of the state before (`stateAt`) and its
segment. -/
def ChainRuns (T : LeanVM.PermutationTranscript) (st : Bytes) (segs sts : List Bytes) : Prop :=
  sts.length = segs.length ∧ ∀ k (hk : k < segs.length), ∃ t,
    RunIn (FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (stateAt st sts k ++ segs[k] ++ [LeanPcs.chainTag]))
      t ∧ sts.getD k [] = rateOf t.1

theorem ChainRuns.mono {T T' : LeanVM.PermutationTranscript} (h : ∀ e ∈ T, e ∈ T') {st : Bytes}
    {segs sts : List Bytes} (hc : ChainRuns T st segs sts) : ChainRuns T' st segs sts :=
  ⟨hc.1, fun k hk ↦ by
    obtain ⟨t, ht, he⟩ := hc.2 k hk
    exact ⟨t, ht.mono fun _ hp ↦ FwdIn.mono h hp, he⟩⟩

/-- **A chain computed in a game is its record's runs.** -/
theorem always_recorded_chainWith :
    ∀ (segs : List Bytes) (st : Bytes),
      Always (recorded (chainWith Rpm.queryPermutation st segs)) fun p ↦
        ChainRuns (LeanPcs.commitQueries p.2) st segs p.1
  | [], st => by
    show Always (recorded (pure [] : Rpm.Comp (List Bytes))) _
    rw [PcsUse.recorded_pure]
    exact ⟨rfl, fun k hk ↦ absurd hk (Nat.not_lt_zero _)⟩
  | seg :: segs, st => by
    simp only [chainWith]
    refine PcsUse.always_recorded_bind (always_recorded_chainRateWith _) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_chainWith segs (p.1.take Spec.Chain.stateBytes)) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    obtain ⟨t, ht, he⟩ := hp
    refine ⟨by simp [hq.1], fun k hk ↦ ?_⟩
    rcases k with _ | k
    · refine ⟨t, ht.mono fun _ hp' ↦ FwdIn.mono (fun e he' ↦ ?_) hp', he⟩
      simp only [List.append_nil, PcsUse.commitQueries_append]
      exact List.mem_append_left _ he'
    · obtain ⟨t', ht', he'⟩ := hq.2 k (by simpa using hk)
      refine ⟨t', ht'.mono fun _ hp' ↦ FwdIn.mono (fun e he'' ↦ ?_) hp', he'⟩
      simp only [List.append_nil, PcsUse.commitQueries_append]
      exact List.mem_append_right _ he''

/-- **The verifier's runs**: where it read a chain, its label's run gives the seed, and its chain's runs. -/
def VerRuns (T : LeanVM.PermutationTranscript) (x : Option (Option ChainView × Option Reduced)) : Prop :=
  ∀ c r, x = some (some c, r) →
    (∃ t, RunIn (FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (c.seedMsg ++ [LeanPcs.chainTag])) t ∧
      c.seed = stateOfA t.1) ∧ ChainRuns T c.seed c.segs c.rates

/-- π2's verifier in the model, recorded: its runs. -/
theorem always_recorded_reduceF (fold : Fold) (inst : Instance) (input : Bytes) :
    Always (recorded (reduceF fold inst input)) fun p ↦ VerRuns (LeanPcs.commitQueries p.2) (some p.1) := by
  unfold reduceF
  split
  · rw [PcsUse.recorded_pure]
    intro c r h
    cases h
  · refine PcsUse.always_recorded_bind (always_recorded_chainStateWith _) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_chainWith _ p.1) fun q hq ↦ ?_
    rw [PcsUse.recorded_pure]
    intro c r h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    obtain ⟨t, ht, he⟩ := hp
    refine ⟨⟨t, ht.mono fun _ hp' ↦ FwdIn.mono (fun e he' ↦ ?_) hp', he⟩, hq.mono fun e he' ↦ ?_⟩
    · simp only [List.append_nil, PcsUse.commitQueries_append]
      exact List.mem_append_left _ he'
    · simp only [List.append_nil, PcsUse.commitQueries_append]
      exact List.mem_append_right _ he'

/-! ## The experiment cut after the chain -/

/-- What the cut experiment outputs: the setups and the frame, their log, the chain. -/
abbrev OutcomeV : Type :=
  ((Option Setup × Security.Frame.Attempt) × Rpm.Log) × Option (Option ChainView × Option Reduced)

open OracleComp OracleSpec in
/-- An event no value of a computation has is of probability zero from any edges. -/
theorem Pr_runFrom_eq_zero_of_always {α : Type} {c : Rpm.Comp α} {P : α → Prop} (h : Always c P)
    (E : PcsUse.Edges) (q : α → Prop) (hq : ∀ a, P a → ¬ q a) : Pr{let y ← PcsUse.runFrom c E}[q y] = 0 :=
  prEvent_eq_zero_of_forall_mem_support _ _ fun y hy hqy ↦
    hq y (PcsUse.mem_support_of_always h y (support_simulateQ_run'_subset _ _ _ hy)) hqy

/-- **An event decided before a continuation**: if every value of `c` whose image misses `q` leads only to outcomes
missing `p`, then `p` after the continuation is no likelier than `q` of the image. -/
theorem Pr_runFrom_prefix_le {α β γ : Type} (c : Rpm.Comp α) (k : α → Rpm.Comp β) (g : α → γ) (p : β → Prop)
    (q : γ → Prop) (h : ∀ a, ¬ q (g a) → Always (k a) fun b ↦ ¬ p b) (E : PcsUse.Edges) :
    Pr{let y ← PcsUse.runFrom (c >>= k) E}[p y] ≤ Pr{let y ← PcsUse.runFrom (g <$> c) E}[q y] := by
  classical
  rw [map_eq_bind_pure_comp (f := g) (x := c)]
  refine PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun a E' ↦ ?_) E
  by_cases hq : q (g a)
  · refine (prEvent_le_one _).trans (le_of_eq ?_)
    simp only [Function.comp_apply, PcsUse.runFrom_pure, prEvent_pure, hq, ite_true]
  · exact le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (h a hq) E' _ fun _ hb hp ↦ hb hp) zero_le

/-- A pure outcome missing an event has it with probability zero. -/
theorem Pr_runFrom_pure_le {α β : Type} (a : α) (p : α → Prop) (hp : ¬ p a) (c : Rpm.Comp β) (q : β → Prop)
    (E : PcsUse.Edges) :
    Pr{let y ← PcsUse.runFrom (pure a : Rpm.Comp α) E}[p y] ≤ Pr{let y ← PcsUse.runFrom c E}[q y] :=
  le_of_eq_of_le (Pr_runFrom_eq_zero_of_always (PcsUse.always_pure (P := fun b ↦ b = a) rfl) E _
    fun _ hb hp' ↦ hp (hb ▸ hp')) zero_le

end Pi2.Sound

end
