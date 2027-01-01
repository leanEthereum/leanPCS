module

public import LeanPcs.Zk.Masked.Step.RunIdealStart
public import LeanPcs.Zk.Masked.Step.RunIdealOpeningStep
public import LeanPcs.Zk.Masked.Step.RunIdealPlant
public import LeanPcs.Zk.Step.RunIdeal

/-!
# The run against the ideal opening

The step in any masked layout (`ZkLayout`) and environment; its declarations that read neither are
`LeanPcs.Zk.Step.RunIdeal`'s, which this module imports.

`run_le_ideal`: in the Merkle-lazy run on the honest table, after the choice of an environment
of at most `Q` calls, the history has a mismatch, or the challenges of its opening are in a set
`B`, or a proof of work of the opening finds no nonce, with probability at most that of a view of
the challenges of the ideal opening (`StopView`) being in `B`, plus the freshness term and the
term of the proofs of work. It is assembled here from the steps of `RunIdealSteps.lean`:

* `evTail_of_follows`: on a history that the strategy follows, a mismatch or an opening whose
  challenges are in `B` is an event of the answers in order (`EvTail`).
* `attempt_le`: after `plant`, with no edge that holds the first round message's coefficient of
  `X²` (`Hit`), the opening is bad with probability at most that of the ideal challenges, from
  `announce_step_proved`, `freshStart_of_seedAt` and `opening_step_proved`.
* `strategy_le`: `plant` (`plant_step_proved`), then the attempt.
* `runHas_le`: the masks drawn; an edge holds the first round message rarely (`hit_le_proved`).
* `run_le_ideal`: the environment's choice (`choice_step_proved`), and the terms (`fresh_terms_le`).
-/

open LeanPCS

@[expose] public section

open Security

namespace LeanPcs.Zk.Masked

variable {L : ZkLayout}

open Spec.LeanPcs Security.LeanPcs Spec.Keccak Spec.Field Spec.LeanIsa LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
  LeanPcs.Field
open LeanPcs.Protocol.Compile Spec.Prover Spec.Verifier LeanPcs.Protocol.Rpm
open LeanPCS.Spec.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The histories of the strategy -/

section Shape

variable {n : Nat} {data : Vector K (L.dataLen n)} {B : Vector E n → Level0Coins → Prop}

/-- **A mismatch or an opening whose challenges are in `B`**, on a history that the
strategy follows, is a bad history of the strategy (`EvTail`). -/
theorem evTail_of_follows (pick : Pick n) (logInvRate : Nat) (masks : Vector K (2 ^ (n + 2)))
    (τ : GHistory n) (a : Unit) (hf : (gameStrategy L pick logInvRate masks).Follows τ a)
    (h : Mismatch L data τ ∨ OpenedIn B τ) : EvTail L data B τ := by
  rw [gameStrategy] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ' =>
    obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
    rw [attemptMoves] at hz
    cases τ' with
    | nil => exact absurd hz Rpm.Free.not_follows_query_nil
    | cons y' τ'' =>
      obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hz
      have hlift : ∃ hh : History, τ'' = liftHistory hh := by
        rcases r with _ | ⟨p, v⟩
        · rw [openingMoves] at hr
          obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
          exact ⟨[], rfl⟩
        · rw [openingMoves] at hr
          obtain ⟨hh, rfl, -⟩ := (follows_iopMoves_iff _ _ _).mp hr
          exact ⟨hh, rfl⟩
      obtain ⟨hh, rfl⟩ := hlift
      have hmem : ∀ {x : Vector E n × E},
          (⟨.announce, some x⟩ : (q : GMove n) × q.Answer) ∈
            (⟨.plant, z⟩ : (q : GMove n) × q.Answer) :: ⟨.announce, r⟩ :: liftHistory hh →
          r = some x := fun hx ↦ by
        rcases List.mem_cons.mp hx with he | he
        · exact nomatch (Sigma.mk.inj he).1
        · exact announce_mem_attempt he
      rcases h with ⟨p, v, hm, hv⟩ | ⟨p, v, hm, hB⟩
      · obtain rfl := hmem hm
        exact .inl hv
      · obtain rfl := hmem hm
        exact .inr hB

end Shape

/-! ## The opening after `plant` -/

section Attempt

variable {choice : EnvChoice L} (hvalid : L.Valid choice.n choice.logInvRate)
  (B : Vector E choice.n → Level0Coins → Prop) (δ : ℝ≥0∞) {N Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ p : Vector E choice.n, L.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate (fun p coins ↦ ∃ c, StopView coins c ∧ B p c) p}[b] ≤
      δ)

include hvalid hcalls hmax in
/-- **The opening after `plant` against the ideal challenges**: the history is bad or a proof of
work finds no nonce, and no edge holds the first round message's coefficient of `X²` that the
masks give at the announced point, with probability at most `δ` plus the opening's terms. Either
an edge holds that coefficient once the point is announced (then the event fails), or the opening
starts fresh (`freshStart_of_seedAt`, `opening_step_proved`). -/
theorem attempt_le (m : Vector K (2 ^ (choice.n + 2))) (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hfail : st.1.driver.failed = false) :
    Pr{let b ← (fun y ↦ (EvAtt L choice.data B y.1.transcript ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
          ¬Rpm.Free.Trace.Any (fun τ ↦ Hit L choice.data m (⟨.plant, ()⟩ :: τ)) st y.1) <$>
        (attemptMoves L (realPick L choice.n choice.data) choice.logInvRate m).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      δ + attErr N Q₂ := by
  rw [attemptMoves, map_runTrace_query]
  refine (prEvent_bind_le_bad _ _ (fun w ↦ ¬AnnouncePost choice N Q₂ st w)
    (ε := δ + (ENNReal.ofReal (openErr (N + Q₂ + openCost)) + ENNReal.ofReal grindError))
    fun w hw hpost ↦ ?_).trans ?_
  · obtain ⟨r, st'⟩ := w
    obtain ⟨hs', hinv', hw1⟩ := not_not.mp hpost
    rcases r with _ | ⟨p, v⟩
    · -- the point does not hide the data: no opening
      have hd : st'.1.driver = st.1.driver := hw1
      refine le_trans (le_of_eq ?_) zero_le
      show Pr{let b ← (fun y ↦ _) <$>
        (Rpm.Free.pure ()).runTrace (gameEnv plainBase choice) st'}[b] = 0
      rw [Rpm.Free.runTrace_pure, map_pure]
      refine prEvent_pure_of_not ?_
      rintro ⟨hev | hev, -⟩
      · exact hev
      · have hev' : st'.1.driver.failed = true := hev
        rw [hd, hfail] at hev'
        exact absurd hev' (by simp)
    · -- the opening
      obtain ⟨rfl, hhide, seed, hdrv, hseed⟩ := hw1
      show Pr{let b ← (fun y ↦ _) <$> (iopMoves (tableMoves (zkLevels choice.n choice.logInvRate)
        (choice.n + 2) choice.logInvRate (L.point p).toList
        (L.table choice.data m))).runTrace (gameEnv plainBase choice) st'}[b] ≤ _
      by_cases hhit : ∃ e ∈ st'.2.1.edges,
          secondOf e.1 = openingCoeff L choice.data m (p, L.value choice.data p)
      · -- an edge holds the coefficient: the event does not hold
        obtain ⟨e, he, hsec⟩ := hhit
        refine le_trans (le_of_eq ?_) zero_le
        refine prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hy.2 ?_
        rw [Rpm.Free.Trace.any_cons_iff]
        exact .inl ⟨(p, L.value choice.data p), rfl, e, he, rfl, hhide, by rw [hsec]; rfl⟩
      · -- a fresh start
        have hfresh := freshStart_of_seedAt hinv' hseed _ fun e he h ↦ hhit ⟨e, he, h⟩
        refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
          ((opening_step_proved hvalid st' st.1.levels p (L.value choice.data p) seed
            (L.table choice.data m) hdrv hs' hfresh B).trans
            ((add_le_add (add_le_add (hmax p hhide) le_rfl) le_rfl).trans
              (le_of_eq (add_assoc _ _ _))))
        obtain ⟨hev, -⟩ := hy
        have hev' : (L.value choice.data p ≠ L.value choice.data p ∨
            B p (coinsOf (iopPart y.1.transcript))) ∨
            (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
        rcases hev' with (h | h) | h
        · exact absurd rfl h
        · exact .inl h
        · exact .inr h
  · refine (add_le_add (announce_step_proved hvalid st hs hinv hcalls) le_rfl).trans
      (le_of_eq ?_)
    rw [attErr]
    ring

end Attempt

/-! ## The strategy -/

/-- **The bad runs of the strategy** from the state `st`: the history is bad (`EvTail`) or a
proof of work finds no nonce, and no edge holds the first round message's coefficient that the
masks give at the announced point. -/
def RunBad {choice : EnvChoice L} (B : Vector E choice.n → Level0Coins → Prop)
    (masks : Vector K (2 ^ (choice.n + 2))) (st : GState choice.n)
    (y : Rpm.Free.Trace (GMove choice.n) GMove.Answer (GState choice.n) × Unit) : Prop :=
  (EvTail L choice.data B y.1.transcript ∨
      (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
    ¬Rpm.Free.Trace.Any (Hit L choice.data masks) st y.1

/-- **The strategy against the ideal challenges**: `plant`, then the opening. -/
theorem strategy_le {choice : EnvChoice L} (hvalid : L.Valid choice.n choice.logInvRate)
    (B : Vector E choice.n → Level0Coins → Prop) (δ : ℝ≥0∞) {N Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
    (hmax : ∀ p : Vector E choice.n, L.hides p = true →
      Pr{let b ← idealCoins choice.logInvRate
          (fun p coins ↦ ∃ c, StopView coins c ∧ B p c) p}[b] ≤ δ)
    (m : Vector K (2 ^ (choice.n + 2))) (st : GState choice.n)
    (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hfail : st.1.driver.failed = false) :
    Pr{let b ← RunBad B m st <$>
        (gameStrategy L (realPick L choice.n choice.data) choice.logInvRate m).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      δ + attErr (N + plantCost) Q₂ + ENNReal.ofReal (plantErr N) := by
  rw [gameStrategy, map_runTrace_query]
  refine plant_step_proved hvalid st hs hinv _ _ ?_
  rintro ⟨u, st'⟩ hw ⟨hg, hs', hinv'⟩
  dsimp only at hg hs' hinv'
  have hfail' : st'.1.driver.failed = false := by
    have hd : st'.1.driver = st.1.driver := by rw [hg]
    rw [hd]
    exact hfail
  refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
    (attempt_le hvalid B δ hcalls hmax m st' hs' hinv' hfail')
  obtain ⟨hev, hnh⟩ := hy
  rw [Rpm.Free.Trace.any_cons_iff, not_or] at hnh
  exact ⟨hev, hnh.2⟩

/-! ## The masks drawn -/

/-- **The run after the environment's choice against the ideal challenges**: the event of the
opening is on the challenges of the history (`OpenedIn`), and `δ` bounds the views of the ideal
challenges that are in `B`. -/
theorem runHas_le [ZkLayoutFacts L] (B : (n : Nat) → Nat → Vector E n → Level0Coins → Prop)
    (c : EnvChoice L × (RomSim × RomCache)) (hvalid : L.Valid c.1.n c.1.logInvRate)
    (δ : ℝ≥0∞) {Q₁ Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost Q₂)
    (hmax : ∀ p : Vector E c.1.n, L.hides p = true →
      Pr{let b ← idealCoins c.1.logInvRate
          (fun p coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p c') p}[b] ≤ δ)
    (hs : Sized3 Q₁ c.2.1 c.2.2) (hinv : SimInv c.2.1 c.2.2) :
    Pr{let b ← runHas (realPick L) (fun choice τ g ↦
        Mismatch L choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) c}[b] ≤
      δ + attErr (Q₁ + plantCost) Q₂ + ENNReal.ofReal (plantErr Q₁) +
        ENNReal.ofReal (hitErr Q₁ Q₂) := by
  rw [runHas, ite_eq_left hvalid]
  have key : ∀ l : Vector K (2 ^ (c.1.n + 2)),
      Pr{let b ← (fun y ↦ Mismatch L c.1.data y.1.transcript ∨
          OpenedIn (B c.1.n c.1.logInvRate) y.1.transcript ∨
            (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1.driver.failed = true) <$>
        (gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
      Pr{let b ← (fun y ↦ Rpm.Free.Trace.Any (Hit L c.1.data l) (GameState.start c.1.n, c.2) y.1) <$>
        (gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] +
      Pr{let b ← RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
        (gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] := by
    intro l
    refine le_trans (prEvent_mono_of_support
      ((gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate l).runTrace
        (gameEnv plainBase c.1) (GameState.start c.1.n, c.2))
      (fun y ↦ Mismatch L c.1.data y.1.transcript ∨
        OpenedIn (B c.1.n c.1.logInvRate) y.1.transcript ∨
          (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1.driver.failed = true)
      (fun y ↦ Rpm.Free.Trace.Any (Hit L c.1.data l) (GameState.start c.1.n, c.2) y.1 ∨
        RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) y)
      fun y hy hev ↦ ?_) (prEvent_or_le _ _ _)
    by_cases hh : Rpm.Free.Trace.Any (Hit L c.1.data l) (GameState.start c.1.n, c.2) y.1
    · exact .inl hh
    · refine .inr ⟨?_, hh⟩
      have hf := follows_of_mem_support_runTrace _ _ _ y hy
      rcases hev with h | h | h
      · exact .inl (evTail_of_follows _ _ l _ _ hf (.inl h))
      · exact .inl (evTail_of_follows _ _ l _ _ hf (.inr h))
      · exact .inr h
  refine (prEvent_bind_le_add2 _ _ _ _ key).trans ?_
  have h1 := hit_le_proved hvalid c.2.1 c.2.2 hs hcalls
  have h2 :
      Pr{let b ← masksLaw (c.1.n + 2) >>= fun l ↦
            RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
              (gameStrategy L (realPick L c.1.n c.1.data) c.1.logInvRate l).runTrace
                (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
        δ + attErr (Q₁ + plantCost) Q₂ + ENNReal.ofReal (plantErr Q₁) :=
    prEvent_bind_le _ _ fun l _ ↦
      strategy_le hvalid (B c.1.n c.1.logInvRate) δ hcalls hmax l (GameState.start c.1.n, c.2)
        hs hinv rfl
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## The run and the ideal opening -/

-- The bound's constants are powers of two past the default exponent threshold (256).
set_option exponentiation.threshold 600 in
/-- The freshness term is at least one past its range. -/
theorem one_le_freshError {Q : Nat} (hbig : ¬Q + 2 ^ 34 ≤ 2 ^ 191) : (1 : ℝ) ≤ freshError Q := by
  have hbig : (2 : ℝ) ^ 191 ≤ (Q : ℝ) + 2 ^ 34 := by exact_mod_cast (not_le.mp hbig).le
  unfold freshError
  have := (one_le_div (by positivity : (0 : ℝ) < 2 ^ 191)).mpr hbig
  have h20 : (0 : ℝ) ≤ ((Q : ℝ) + 2 ^ 36) / 2 ^ 309 := by positivity
  linarith

/-- **The terms of the run, added up**: `δ`, the opening's error, the plant's and the hits' are
within `δ`, the term of the proofs of work, the freshness term less its tail and the choice's
term, when the steps' real terms are (`fresh_tail`). -/
theorem runTerms_le {Q₁ Q₂ : Nat} (δ : ℝ≥0∞) {Q : Nat} {tail : ℝ}
    (hβ0 : 0 ≤ freshError Q - tail)
    (hterms : hitErr Q₁ Q₂ + (announceErr (Q₁ + plantCost) Q₂ +
        openErr (Q₁ + plantCost + Q₂ + openCost)) + plantErr Q₁ ≤
      freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :
    δ + attErr (Q₁ + plantCost) Q₂ + ENNReal.ofReal (plantErr Q₁) +
        ENNReal.ofReal (hitErr Q₁ Q₂) ≤
      δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
        ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
  have ha := announceErr_nonneg (Q₁ + plantCost) Q₂
  have hc := openErr_nonneg (Q₁ + plantCost + Q₂ + openCost)
  have hd := plantErr_nonneg Q₁
  have hh := hitErr_nonneg Q₁ Q₂
  calc _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (hitErr Q₁ Q₂ +
          (announceErr (Q₁ + plantCost) Q₂ + openErr (Q₁ + plantCost + Q₂ + openCost)) +
          plantErr Q₁) := by
        rw [attErr, ENNReal.ofReal_add (add_nonneg hh (add_nonneg ha hc)) hd,
          ENNReal.ofReal_add hh (add_nonneg ha hc), ENNReal.ofReal_add ha hc]
        ring
    _ ≤ δ + ENNReal.ofReal grindError +
          ENNReal.ofReal (freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hterms)
    _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
          ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
        rw [ENNReal.ofReal_add hβ0 (by positivity)]
        ring

/-- **The run against the ideal opening.** Let `B` be a set of challenges that a view
(`StopView`) of the challenges of the ideal opening at a point that hides the data meets with
probability at most `δ`. Then in the Merkle-lazy run of the strategy on the honest table, after
the choice of an environment of at most `Q` calls, the history has a mismatch, or the challenges
of its opening are in `B`, or a proof of work of the opening finds no nonce, with probability at
most `δ` plus the freshness term and the term of the proofs of work. The choice of the
environment (`choice_step_proved`), then the run (`runHas_le`), the terms added up
(`runTerms_le`). -/
theorem run_le_ideal [ZkLayoutFacts L] {env : Environment L} {Q : Nat}
    (hD : env.CallsAtMost Q)
    (B : (n : Nat) → Nat → Vector E n → Level0Coins → Prop) (δ : ℝ≥0∞)
    (hB : ∀ (n logInvRate : Nat), L.Valid n logInvRate →
      ∀ p : Vector E n, L.hides p = true →
      ∀ queries : ProbComp (List Nat),
        (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
        Pr{let b ← idealOpening (fun p coins ↦ ∃ c, StopView coins c ∧ B n logInvRate p c)
            p queries}[b] ≤ δ) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas (realPick L) fun choice τ g ↦
          Mismatch L choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
            g.driver.failed = true}[b] ≤
      δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError := by
  by_cases hsmall : Q + 2 ^ 34 ≤ 2 ^ 191
  swap
  · calc _ ≤ (1 : ℝ≥0∞) := prEvent_le_one _
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (freshError Q) := ENNReal.ofReal_le_ofReal (one_le_freshError hsmall)
      _ ≤ δ + ENNReal.ofReal (freshError Q) + ENNReal.ofReal grindError :=
        le_add_right le_add_self
  obtain ⟨tail, htail0, hβ0, hterms, htail⟩ := fresh_tail hsmall
  refine (choice_step_proved hD _
    (δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail))
    fun c Q₁ Q₂ hQ hs hinv hcalls ↦ ?_).trans (le_of_eq ?_)
  · by_cases hvalid : L.Valid c.1.n c.1.logInvRate
    swap
    · rw [runHas, ite_eq_right hvalid]
      exact (prEvent_pure_of_not id).le.trans zero_le
    have hmax : ∀ p : Vector E c.1.n, L.hides p = true →
        Pr{let b ← idealCoins c.1.logInvRate
            (fun p coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p c') p}[b] ≤ δ :=
      fun p hp ↦ by
        have h := hB c.1.n c.1.logInvRate hvalid p hp (zkQueries c.1.n c.1.logInvRate)
          (zkQueries_length_proved hvalid)
        rwa [idealOpening_eq] at h
    exact (runHas_le B c hvalid δ hcalls hmax hs hinv).trans
      (runTerms_le δ hβ0 (hterms Q₁ Q₂ hQ))
  · rw [← htail, add_assoc, ← ENNReal.ofReal_add hβ0 htail0, sub_add_cancel]
    ring

end LeanPcs.Zk.Masked

end
