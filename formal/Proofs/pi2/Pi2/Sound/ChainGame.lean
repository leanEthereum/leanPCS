module

public import Pi2.Sound.ChainDefs
public import Pi2.Sound.CommitFacts

/-!
# π2's chain in the experiment

The chain's event (`ChainHit`) is decided before the openings: it is no likelier than **`ChainHitV`** in the
experiment cut after π2's verifier's chain (`experimentV`: the setups and the adversary, recorded, then `reduceF`),
whose calls are bounded (`Pr_chainHit_le`). The cut experiment's record (`always_experimentV`) is the setups' and
the adversary's log, then the verifier's calls, where the label and every chain message are sponge runs whose ends
give the states (`VerRuns`, `ChainRuns`); its log starts with π1's honest commitment's record.
-/

@[expose] public section

namespace Pi2.Sound

open Spec LeanVM.Parameters LeanVM.Semantics Spec.Pi2 LeanVM.Protocol LeanVM.Protocol.KeccakHash
open Pi1.Sound.Chain Pi1.Sound.Rate
open Security.Recursion (Setup Adversary deployments instanceAt circuitAt)
open Security.Frame (recorded)
open PcsUse (Always RunIn FwdIn)

/-! ## Keccak-256's states are sponge runs -/

section Keccak

variable {m : Type → Type} [Monad m] [LawfulMonad m]

/-- **Keccak-256's digest is its rate's first 32 bytes**, over any permutation. -/
theorem keccak256With_rate (π : KeccakState → m KeccakState) (x : Bytes) :
    Spec.keccak256With π x = (fun r ↦ r.take 32) <$> Spec.Pi1.keccak256RateWith π x := by
  unfold Spec.keccak256With Spec.Pi1.keccak256RateWith Spec.keccakStateWith KeccakHash.keccak256With
  simp only [bind_pure_comp, Functor.map_map]
  congr 1

end Keccak

/-- **Keccak-256 computed in a game is a sponge run of its record**, its digest the run end's state. -/
theorem always_recorded_keccak256 (x : Bytes) :
    Always (recorded (Spec.keccak256With Rpm.queryPermutation x)) fun p ↦
      ∃ t, RunIn (FwdIn (LeanPcs.commitQueries p.2)) LeanPcs.pcsKit.iv
        (LeanPcs.pcsKit.pad.pad (x ++ [LeanPcs.keccakTag])) t ∧ p.1 = stateOfA t.1 := by
  rw [keccak256With_rate, PcsUse.recorded_map]
  exact PcsUse.always_map ((always_recorded_keccak256RateWith x).mono fun p ⟨t, ht, he⟩ ↦
    ⟨t, ht, by rw [he]; rfl⟩)

/-- **A chain's runs**: its states as many as its segments, each the run end of the state before (the start `st`
for the first) and its segment. -/
def ChainRuns (T : LeanVM.PermutationTranscript) (st : Bytes) (segs sts : List Bytes) : Prop :=
  sts.length = segs.length ∧ ∀ k (hk : k < segs.length), ∃ t,
    RunIn (FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad ((st :: sts).getD k [] ++ segs[k] ++ [LeanPcs.keccakTag]))
      t ∧ sts.getD k [] = stateOfA t.1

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
    refine PcsUse.always_recorded_bind (always_recorded_keccak256 _) fun p hp ↦ ?_
    refine PcsUse.always_recorded_bind (always_recorded_chainWith segs p.1) fun q hq ↦ ?_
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
    (∃ t, RunIn (FwdIn T) LeanPcs.pcsKit.iv (LeanPcs.pcsKit.pad.pad (c.seedMsg ++ [LeanPcs.keccakTag])) t ∧
      c.seed = stateOfA t.1) ∧ ChainRuns T c.seed c.segs c.states

/-- π2's verifier in the model, recorded: its runs. -/
theorem always_recorded_reduceF (fold : Fold) (inst : Instance) (input : Bytes) :
    Always (recorded (reduceF fold inst input)) fun p ↦ VerRuns (LeanPcs.commitQueries p.2) (some p.1) := by
  unfold reduceF
  split
  · rw [PcsUse.recorded_pure]
    intro c r h
    cases h
  · refine PcsUse.always_recorded_bind (always_recorded_keccak256 _) fun p hp ↦ ?_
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

/-- **π2's verifier's chain in the experiment**: where the frame has a PIOP input and a statement, the chain and the
reduction π2's verifier reads. -/
def chainF (fold : Fold) (d : Spec.Recursion.Deployment) (st : Setup) (attempt : Security.Frame.Attempt) :
    Rpm.Comp (Option (Option ChainView × Option Reduced)) :=
  match Spec.Frame.piopInput attempt.data, Spec.Frame.statement attempt.data with
  | some input, some _ => some <$> reduceF fold (instanceAt d st) input
  | _, _ => pure none

/-- What the cut experiment outputs: the setups and the frame, their log, the chain. -/
abbrev OutcomeV : Type :=
  ((Option Setup × Security.Frame.Attempt) × Rpm.Log) × Option (Option ChainView × Option Reduced)

/-- **The experiment cut after π2's verifier's chain**: the setups and the adversary, recorded, then the chain. -/
def experimentV (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) : Rpm.Comp OutcomeV :=
  recorded (setupAdv d program adversary) >>= fun z ↦ match z.1.1 with
    | none => pure (z, none)
    | some st => (fun x ↦ (z, x)) <$> chainF fold d st z.1.2

/-- **A challenge in its bad set, before the openings**: π2's verifier read a chain and a reduction off the frame's
PIOP input, `W` and `Q` are extracted from the log of the setups and the adversary, and a challenge of the chain is
in its bad set. -/
def ChainHitV (fold : Fold) (d : Spec.Recursion.Deployment) (v : OutcomeV) : Prop :=
  ∃ st input P c R, v.1.1.1 = some st ∧ Spec.Frame.piopInput v.1.1.2.data = some input ∧
    publicInputOf (input.take claimBytesLen) = some P ∧ v.2 = some (some c, some R) ∧
    c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen ∧
    c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
    verifyCore fold (instanceAt d st).spec (statementWords P) (input.drop claimBytesLen) c.states = some R ∧
    ∃ W Q, LeanPcs.pcsExtractor (instanceAt d st).circuit.witnessShape (wCommit R) v.1.2 = some W ∧
      LeanPcs.pcsExtractor (quotientShape (instanceAt d st).circuit) (qCommit R) v.1.2 = some Q ∧
      badHit fold badSets (instanceAt d st) (statementWords P) (input.drop claimBytesLen) c.states W Q

/-- **A chain hit after the chain is a hit before the openings**: where the reads keep the verifier's chain and
reduction. -/
theorem chainHitV_of {fold : Fold} {d : Spec.Recursion.Deployment} {st : Setup} {attempt : Security.Frame.Attempt}
    {log : Rpm.Log} {p : Option ChainView × Option Reduced} {reads : Option ReadsF}
    (hr : ∀ rd, reads = some rd → rd.chain = p.1 ∧ rd.reduced = p.2)
    (h : ChainHit LeanPcs.pcsExtractor fold badSets d ⟨some st, attempt, log, reads⟩) :
    ChainHitV fold d (((some st, attempt), log), some p) := by
  obtain ⟨-, v, W, Q, hv, hW, hQ, hbad⟩ := h
  obtain ⟨hs, hin', -, hP, hreads, hseed, hsegs, hcore, -⟩ := hv
  obtain ⟨h1, h2⟩ := hr _ hreads
  have e : st = v.st := Option.some.inj hs
  subst e
  exact ⟨_, v.input, v.publicInput, v.chain, v.reduced, rfl, hin', hP, congrArg some (Prod.ext h1.symm h2.symm), hseed,
    hsegs, hcore, W, Q, hW, hQ, hbad⟩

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
  · exact le_of_eq_of_le (Pi1.Sound.Pr_runFrom_eq_zero_of_always (h a hq) E' _ fun _ hb hp ↦ hb hp) zero_le

/-- A pure outcome missing an event has it with probability zero. -/
theorem Pr_runFrom_pure_le {α β : Type} (a : α) (p : α → Prop) (hp : ¬ p a) (c : Rpm.Comp β) (q : β → Prop)
    (E : PcsUse.Edges) :
    Pr{let y ← PcsUse.runFrom (pure a : Rpm.Comp α) E}[p y] ≤ Pr{let y ← PcsUse.runFrom c E}[q y] :=
  le_of_eq_of_le (Pi1.Sound.Pr_runFrom_eq_zero_of_always (PcsUse.always_pure (P := fun b ↦ b = a) rfl) E _
    fun _ hb hp' ↦ hp (hb ▸ hp')) zero_le

/-- **The chain's event is decided before the openings**: no likelier than `ChainHitV` in the cut experiment. -/
theorem Pr_chainHit_le (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) :
    Rpm.Pr (Rpm.run (experimentF fold d program adversary)) (ChainHit LeanPcs.pcsExtractor fold badSets d) ≤
      Rpm.Pr (Rpm.run (experimentV fold d program adversary)) (ChainHitV fold d) := by
  rw [experimentF_eq_setupAdv]
  unfold experimentV
  refine PcsUse.Pr_run_le_of_runFrom _ _ _ _ (PcsUse.Pr_runFrom_bind_mono _ _ _ _ _ (fun z E ↦ ?_) [])
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · exact Pr_runFrom_pure_le _ _ (fun h ↦ by simp [ChainHit, OutcomeF.coarse, TraceOutcome.accepted] at h) _ _ E
  · dsimp only
    unfold acceptsF chainF
    rcases hin : Spec.Frame.piopInput attempt.data with _ | input
    · rw [map_pure]
      exact Pr_runFrom_pure_le _ _ (fun h ↦ by simp [ChainHit, OutcomeF.coarse, TraceOutcome.accepted, verdict] at h) _ _ E
    rcases hst : Spec.Frame.statement attempt.data with _ | statement
    · rw [map_pure]
      exact Pr_runFrom_pure_le _ _ (fun h ↦ by simp [ChainHit, OutcomeF.coarse, TraceOutcome.accepted, verdict] at h) _ _ E
    generalize reduceF fold (instanceAt d st) input = R
    rw [map_bind, Functor.map_map]
    apply Pr_runFrom_prefix_le
    intro p hV
    refine PcsUse.always_map ?_
    obtain ⟨chain, r⟩ := p
    rcases r with _ | reduced
    · exact fun h ↦ hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)
    · dsimp only
      split
      · exact PcsUse.always_bind (always_true _) fun _ _ h ↦
          hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)
      · exact fun h ↦ hV (chainHitV_of (fun rd h' ↦ by cases h'; exact ⟨rfl, rfl⟩) h)

/-! ## The cut experiment's record -/

/-- **A computation's property is its record's.** -/
theorem always_recorded_fst {α : Type} {P : α → Prop} :
    ∀ {c : Rpm.Comp α}, Always c P → Always (recorded c) fun p ↦ P p.1
  | .pure _, h => h
  | .query q k, h => by
    have e : Rpm.Free.query q k = Rpm.Free.ask q >>= k := rfl
    rw [e, PcsUse.recorded_ask_bind]
    exact fun r ↦ PcsUse.always_map (always_recorded_fst (h r))

/-- **The setups' log starts with π1's honest commitment's record**, for any property `P` of that commitment's
outcomes. -/
theorem always_recorded_setup_pi1 (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    {P : Option LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment (Spec.Pi1.setupShape d.pi1Shape)
      (Spec.Pi1.setupWords program d.pi1Shape)) P) :
    Always (recorded (Security.Recursion.setup d program)) fun z ↦
      ∀ st, z.1 = some st → ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.pi1, L1) := by
  unfold Security.Recursion.setup
  refine PcsUse.always_recorded_bind (P := fun p ↦ p.1.2 = p.2 ∧ P p.1)
    (PcsUse.Honest.always_and (always_recorded_honestCommitment _ _) (always_recorded_fst hP)) fun p hp ↦ ?_
  obtain ⟨⟨pi1, l1⟩, l1'⟩ := p
  obtain ⟨hl, hp⟩ := hp
  change l1 = l1' at hl
  subst hl
  rcases pi1 with _ | pi1
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    generalize Security.Recursion.circuitAt d pi1 = C
    refine PcsUse.always_recorded_bind (always_recorded_honestCommitment C.setupShape (Spec.Pi2.setupWords C))
      fun q hq ↦ ?_
    obtain ⟨⟨pi2, l2⟩, l2'⟩ := q
    change l2 = l2' at hq
    subst hq
    rw [PcsUse.recorded_pure]
    intro st h
    rcases pi2 with _ | pi2
    · cases h
    · cases h
      exact ⟨l1, l2 ++ [], rfl, hp⟩

/-- **The log of the setups and the adversary starts with π1's honest commitment's record.** -/
theorem always_recorded_setupAdv (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) {P : Option LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment (Spec.Pi1.setupShape d.pi1Shape)
      (Spec.Pi1.setupWords program d.pi1Shape)) P) :
    Always (recorded (setupAdv d program adversary)) fun z ↦
      ∀ st, z.1.1 = some st → ∃ L1 L2, z.2 = L1 ++ L2 ∧ P (some st.pi1, L1) := by
  unfold setupAdv
  refine PcsUse.always_recorded_bind (always_recorded_setup_pi1 d program hP) fun p hp ↦ ?_
  obtain ⟨s, l⟩ := p
  rcases s with _ | st
  · rw [PcsUse.recorded_pure]
    intro st h
    cases h
  · dsimp only
    rw [PcsUse.recorded_map]
    refine PcsUse.always_map ((always_true _).mono fun r _ st' h ↦ ?_)
    cases h
    obtain ⟨L1, L2, hl, hP1⟩ := hp st rfl
    exact ⟨L1, L2 ++ r.2, by simp only at hl ⊢; rw [hl, List.append_assoc], hP1⟩

/-- **The cut experiment's record**: the setups' and the adversary's log (starting with π1's honest commitment's
record), then the verifier's calls, in which its label and chain are runs. -/
theorem always_experimentV (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) {P : Option LeanPcs.Commitment × Rpm.Log → Prop}
    (hP : Always (Security.Frame.honestCommitment (Spec.Pi1.setupShape d.pi1Shape)
      (Spec.Pi1.setupWords program d.pi1Shape)) P) :
    Always (recorded (experimentV fold d program adversary)) fun p ↦
      ∃ Lv, p.2 = p.1.1.2 ++ Lv ∧ (∀ st, p.1.1.1.1 = some st → ∃ L1 L2, p.1.1.2 = L1 ++ L2 ∧ P (some st.pi1, L1)) ∧
        VerRuns (LeanPcs.commitQueries Lv) p.1.2 := by
  unfold experimentV
  rw [PcsUse.recorded_bind, PcsUse.recorded_recorded, bind_map_left]
  refine PcsUse.always_bind (always_recorded_setupAdv d program adversary hP) fun z hz ↦ ?_
  obtain ⟨⟨s, attempt⟩, log⟩ := z
  rcases s with _ | st
  · rw [PcsUse.recorded_pure, map_pure]
    exact ⟨[], by simp, hz, fun c r h ↦ by cases h⟩
  · dsimp only
    rw [PcsUse.recorded_map]
    unfold chainF
    split
    · rename_i input _ _ _
      rw [PcsUse.recorded_map, Functor.map_map, Functor.map_map]
      exact PcsUse.always_map ((always_recorded_reduceF fold _ input).mono fun q hq ↦ ⟨q.2, rfl, hz, hq⟩)
    · rw [PcsUse.recorded_pure, map_pure]
      exact ⟨[], by simp, hz, fun c r h ↦ by cases h⟩

end Pi2.Sound

/-- info: 'Pi2.Sound.Pr_chainHit_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.Pr_chainHit_le

/-- info: 'Pi2.Sound.always_experimentV' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Pi2.Sound.always_experimentV

end
