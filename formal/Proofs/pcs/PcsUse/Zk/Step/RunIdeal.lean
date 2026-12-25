module

public import PcsUse.Zk.Step.RunIdealSample
public import PcsUse.Zk.Step.RunIdealOpeningStep
public import PcsUse.Zk.Step.RunIdealPlant
public import LeanVM.Pcs.Zk.Step.RunIdeal

/-!
# The run against the ideal opening

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanVM/Pcs/Zk/Step/RunIdeal.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanVM.Pcs.Zk`), which this module imports.

`run_le_ideal`: in the Merkle-lazy run on the honest table, after the choice of an environment
of at most `Q` calls, the history has a mismatch, or the challenges of its opening are in a set
`B`, or a proof of work of the opening finds no nonce, with probability at most that of a view of
the challenges of the ideal opening (`StopView`) being in `B`, plus the freshness term and the
term of the proofs of work. It is assembled here from the steps of `RunIdealSteps.lean`:

* `evTail_of_follows`: on a history that the strategy follows, a mismatch or an opening whose
  challenges are in `B` is an event of the answers in order (`EvTail`).
* `attempt_le`: after an accepted answer to `plant`, with no edge that holds the first round
  message (`Hit`), the opening is bad with probability at most that of the ideal challenges at
  the best point and batching challenge, from `announce_step_proved`, `sample_step_proved`,
  `opening_step_proved`.
* `strategy_le`: the attempts in turn, each `plant` against a uniform point (`plant_step_proved`),
  give the out-of-domain point of the ideal commitment (`idealPoint`).
* `runHas_le`: the masks drawn; an edge holds the first round message rarely (`hit_le_proved`).
* `run_le_ideal`: the environment's choice (`choice_step_proved`), and the terms (`fresh_terms_le`).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`, `[ZkLayoutRare]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare]

open LeanVM LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.KeccakHash
open LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.RpmVcv
open LeanVM.Prover (prodRound)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after draws -/

/-! ## Traces -/

section Trace

variable {Q σ α β : Type} {A : Q → Type}

end Trace

/-! ## The histories of the strategy -/

section Shape

variable {n : Nat} {data : Vector K (ZkLayout.dataLen n)} {B : Vector E n → List E → Level0Coins → Prop}

theorem evTail_cons_plant (z₁ z₂ : List E) (τ : GHistory n) :
    EvTail data B (⟨.plant, (z₁, z₂)⟩ :: τ) =
      ((z₁ ≠ z₂ ∨ z₁.length ≠ n + 2) ∨
        if (z₂.all fun x ↦ !inK x) = true then EvAtt data B z₁ τ else EvTail data B τ) := rfl

/-- A mismatch of a history after a refused answer to `plant` with one point of `n + 2`
coordinates is one of the history. -/
theorem mismatch_of_cons_refused {z : List E × List E} {τ : GHistory n}
    (hz : ¬(z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) (hacc : ¬(z.2.all fun x ↦ !inK x) = true)
    (h : Mismatch data (⟨.plant, z⟩ :: τ)) : Mismatch data τ := by
  rcases h with ⟨z₀, hz₀, hb⟩ | ⟨o, p, v, z', hmem, hv | ⟨z₀, hz₀, hacc₀, hne⟩⟩
  · rcases List.mem_cons.mp hz₀ with he | he
    · obtain rfl : z₀ = z := eq_of_heq (Sigma.mk.inj he).2
      exact absurd hb hz
    · exact .inl ⟨z₀, he, hb⟩
  · rcases List.mem_cons.mp hmem with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · exact .inr ⟨o, p, v, z', he, .inl hv⟩
  · rcases List.mem_cons.mp hmem with he | he
    · exact nomatch (Sigma.mk.inj he).1
    · rcases List.mem_cons.mp hz₀ with he₀ | he₀
      · obtain rfl : z₀ = z := eq_of_heq (Sigma.mk.inj he₀).2
        exact absurd hacc₀ hacc
      · exact .inr ⟨o, p, v, z', he, .inr ⟨z₀, he₀, hacc₀, hne⟩⟩

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A mismatch or an opening whose challenges are in `B`, after an accepted answer to
`plant`**, on a history that the attempt's moves follow, is a bad opening (`EvAtt`). -/
theorem evAtt_of_follows (pick : Pick n) (logInvRate : Nat) (m : Vector K (2 ^ (n + 2)))
    (z : List E × List E) (hz : ¬(z.1 ≠ z.2 ∨ z.1.length ≠ n + 2)) (τ : GHistory n) (a : Unit)
    (hf : (attemptMoves pick logInvRate m z.1).Follows τ a)
    (h : Mismatch data (⟨.plant, z⟩ :: τ) ∨ OpenedIn B (⟨.plant, z⟩ :: τ)) :
    EvAtt data B z.1 τ := by
  rw [attemptMoves] at hf
  cases τ with
  | nil => exact absurd hf Rpm.Free.not_follows_query_nil
  | cons y τ'' =>
    obtain ⟨r, rfl, hr⟩ := Rpm.Free.after_query_cons_iff.mp hf
    have hlift : ∃ hh : History, τ'' = liftHistory hh := by
      rcases r with _ | ⟨p, v, z'⟩
      · rw [openingMoves] at hr
        obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hr
        exact ⟨[], rfl⟩
      · rw [openingMoves] at hr
        obtain ⟨hh, rfl, -⟩ := (follows_iopMoves_iff _ _ _).mp hr
        exact ⟨hh, rfl⟩
    obtain ⟨hh, rfl⟩ := hlift
    rcases h with (⟨z₀, hz₀, hb⟩ | ⟨o, p', v', z'', hmem, hv | ⟨z₀, hz₀, hacc₀, hne⟩⟩) |
      ⟨o, p', v', z'', hmem, hB⟩
    · obtain rfl := plant_mem_attempt hz₀
      exact absurd hb hz
    · obtain rfl := announce_mem_attempt hmem
      exact .inl hv
    · obtain rfl := announce_mem_attempt hmem
      obtain rfl := plant_mem_attempt hz₀
      exact .inr (.inl hne)
    · obtain rfl := announce_mem_attempt hmem
      exact .inr (.inr hB)

/-- **A mismatch or an opening whose challenges are in `B`**, on a history that the
strategy follows, is a bad history of the strategy (`EvTail`). -/
theorem evTail_of_follows (pick : Pick n) (logInvRate : Nat) :
    ∀ (masks : List (Vector K (2 ^ (n + 2)))) (τ : GHistory n) (a : Unit),
      (gameStrategy pick logInvRate masks).Follows τ a → Mismatch data τ ∨ OpenedIn B τ →
        EvTail data B τ
  | [], τ, a, hf, h => by
    rw [gameStrategy] at hf
    obtain ⟨rfl, -⟩ := Rpm.Free.follows_pure_iff.mp hf
    rcases h with (⟨z, hz, -⟩ | ⟨o, p, v, z', hmem, -⟩) | ⟨o, p, v, z', hmem, -⟩
    · exact absurd hz List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
    · exact absurd hmem List.not_mem_nil
  | m :: rest, τ, a, hf, h => by
    rw [gameStrategy] at hf
    cases τ with
    | nil => exact absurd hf Rpm.Free.not_follows_query_nil
    | cons y τ' =>
      obtain ⟨z, rfl, hz⟩ := Rpm.Free.after_query_cons_iff.mp hf
      obtain ⟨z₁, z₂⟩ := z
      rw [evTail_cons_plant]
      by_cases hbad : z₁ ≠ z₂ ∨ z₁.length ≠ n + 2
      · exact .inl hbad
      · refine .inr ?_
        by_cases hacc : (z₂.all fun x ↦ !inK x) = true
        · rw [ite_eq_left hacc]
          have hz' : (attemptMoves pick logInvRate m z₁).Follows τ' a := by
            simp only [hacc, ↓reduceIte] at hz
            exact hz
          exact evAtt_of_follows pick logInvRate m (z₁, z₂) hbad τ' a hz' h
        · rw [ite_eq_right hacc]
          have hz' : (gameStrategy pick logInvRate rest).Follows τ' a := by
            simp only [hacc, Bool.false_eq_true, ↓reduceIte] at hz
            exact hz
          exact evTail_of_follows pick logInvRate rest τ' a hz'
            (h.imp (mismatch_of_cons_refused hbad hacc) openedIn_of_cons_plant)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- The history of an accepted answer to `plant` with one point of `n + 2` coordinates and an
answer to `announce` that claims the data's value and gives the point again has no mismatch. -/
theorem not_mismatch_attempt (z : List E) (hz : z.length = n + 2) (o : E) (p : Vector E n) :
    ¬Mismatch data [⟨.plant, (z, z)⟩, ⟨.announce o, some (p, ZkLayout.value data p, z)⟩] := by
  have hl : ([] : GHistory n) = liftHistory [] := rfl
  rw [hl]
  rintro (⟨z₀, hz₀, hb⟩ | ⟨o', p', v', z'', hmem, hv | ⟨z₀, hz₀, -, hne⟩⟩)
  · obtain rfl := plant_mem_attempt hz₀
    rcases hb with hb | hb
    · exact hb rfl
    · exact hb hz
  · have e := announce_mem_attempt hmem
    injection e with e
    injection e with e1 e
    injection e with e2 e3
    subst e1 e2
    exact hv rfl
  · have e := announce_mem_attempt hmem
    injection e with e
    injection e with e1 e
    injection e with e2 e3
    obtain rfl := plant_mem_attempt hz₀
    exact hne e3

end Shape

/-! ## One attempt -/

section Attempt

variable {choice : EnvChoice} (hvalid : ZkLayout.Valid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), ZkLayout.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])
  (hood : ∀ (p : Vector E choice.n) (z : List E) (c : Level0Coins), ¬ZkLayout.oodOk z →
    B p z c)

/-- At an out-of-domain point where `B` holds everywhere, the ideal challenges' views are in `B`
for sure. -/
theorem prEvent_idealCoins_eq_one {n logInvRate : Nat}
    (B : Vector E n → List E → Level0Coins → Prop)
    {z : List E} (hB : ∀ p c, B p z c) (p : Vector E n) (ε : E) :
    Pr{let b ← idealCoins logInvRate (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] =
      1 := by
  have h1 := prEvent_eq_one_of_forall_mem_support (idealCoins logInvRate
    (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε) (fun b ↦ b) fun b hb ↦ by
      simp only [idealCoins, support_bind, support_pure, Set.mem_iUnion,
        Set.mem_singleton_iff, exists_prop] at hb
      obtain ⟨a, -, pos, -, rfl⟩ := hb
      obtain ⟨c, hc⟩ := StopView.exists ⟨ε, List.ofFn a, pos⟩
      exact ⟨c, hc, hB p c⟩
  simpa only [id_map'] using h1

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- The plant and the announce of an attempt at an admitted point announce admitted points. -/
theorem oodOkIn_attempt {n : Nat} {z' : List E} (hok : ZkLayout.oodOk z') (o : E)
    (p : Vector E n) (v : E) :
    OodOkIn [(⟨.plant, (z', z')⟩ : (q : GMove n) × q.Answer), ⟨.announce o, some (p, v, z')⟩] := by
  intro o' p' v' z'' hm
  have e := announce_mem_attempt (hh := []) hm
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  exact e.2.2 ▸ hok

include hvalid hmax hood in
/-- **An attempt after its opening's first challenge `ε`**: the history is bad or a proof of work
finds no nonce, and no edge holds the first round message of the masks, with probability at most
`G z'` plus the opening's and the proofs of work's terms. Either an edge holds the first round
message at `ε` (then the layout refuses `z'`, and `B` holds everywhere, or the event fails), or the
opening starts fresh (`opening_step_proved`). -/
theorem attempt_sampled_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) (st st' st2 : GState choice.n)
    (p : Vector E choice.n) (z' : List E) (hacc : (z'.all fun x ↦ !inK x) = true)
    (hhide : ZkLayout.hides p = true)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z')
    (seed state : KeccakState)
    (hdrv : st'.1.driver = openDriver choice.n choice.logInvRate st.1.levels
      ⟨plantedRoot choice.n choice.logInvRate st.1.levels,
        evalWords ((realPick choice.n choice.data).committed m) z'⟩
      p (ZkLayout.value choice.data p) z' seed)
    (R : Move.sample.Answer → Rpm.Free (Move Word) Move.Answer Unit)
    (hR : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2) choice.logInvRate
      (ZkLayout.point p).toList z'
      ((realPick choice.n choice.data).opened m z' p (ZkLayout.value choice.data p)) =
        Rpm.Free.query Move.sample R)
    (ε : E) (hε0 : ε ≠ 0)
    (hg2 : st2.1 = { st'.1 with driver := sampledDriver st'.1.driver ε state })
    (hs2 : Sized3 (Nmax + Q₂ + openCost + 1) st2.2.1 st2.2.2)
    (hfreshImp : ∀ g : E, (∀ e ∈ st2.2.1.edges, headOf e.1 ≠ g) →
      FreshStartAt st2.2.1 st2.2.2 state g) :
    Pr{let y ← Rpm.Free.runTrace (gameEnv plainBase choice) (iopMoves (R ε)) st2}[
      (EvAtt choice.data B z' (Rpm.Free.Trace.transcript
          (⟨GMove.announce (evalWords ((realPick choice.n choice.data).committed m) z'),
              (some (p, ZkLayout.value choice.data p, z'), st')⟩ ::
            (⟨GMove.iop Move.sample, (ε, st2)⟩ :: y.1, y.2).1)) ∨
        (Rpm.Free.Trace.finalState st
          (⟨GMove.announce (evalWords ((realPick choice.n choice.data).committed m) z'),
              (some (p, ZkLayout.value choice.data p, z'), st')⟩ ::
            (⟨GMove.iop Move.sample, (ε, st2)⟩ :: y.1, y.2).1)).1.driver.failed = true) ∧
      ¬Rpm.Free.Trace.Any (fun τ ↦ Hit choice.data (m :: rest) (⟨GMove.plant, (z', z')⟩ :: τ)) st
        (⟨GMove.announce (evalWords ((realPick choice.n choice.data).committed m) z'),
            (some (p, ZkLayout.value choice.data p, z'), st')⟩ ::
          (⟨GMove.iop Move.sample, (ε, st2)⟩ :: y.1, y.2).1)] ≤
      Pr{let b ← G z'}[b] + ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) +
        ENNReal.ofReal grindError := by
  by_cases hhit : ∃ e ∈ st2.2.1.edges, headOf e.1 = (prodRound (level0Fold ε
      (ZkLayout.point p).toList z' ((realPick choice.n choice.data).opened m z' p
        (ZkLayout.value choice.data p)) [])).headD 0
  · by_cases hok : ZkLayout.oodOk z'
    swap
    · -- an out-of-domain point the layout does not admit: every challenge is in `B`
      refine (prEvent_le_one _).trans (le_add_right (le_add_right ?_))
      exact le_trans (prEvent_idealCoins_eq_one B (hood · z' · hok) p ε).ge
        (hmax z' p ε hhide)
    -- an edge holds the first round message: the event does not hold
    obtain ⟨e, he, hhead⟩ := hhit
    refine le_trans (le_of_eq ?_) zero_le
    refine prEvent_eq_zero_of_forall_not _ _ fun y hy ↦ hy.2 ?_
    refine .inr (.inl ⟨ε, rfl, e, he, rfl, not_mismatch_attempt z' hz.1 _ p,
      oodOkIn_attempt hok _ _ _, hε0, ?_⟩)
    refine (firstCoeff_cons_plant choice.data m rest (z', z') _ ε).trans
      ((ite_eq_left hacc).trans ?_)
    rw [hhead]
    rfl
  · -- a fresh start
    have hfresh := hfreshImp _ fun e he h ↦ hhit ⟨e, he, h⟩
    have hd2 : st2.1.driver = sampledDriver
        (openDriver choice.n choice.logInvRate st.1.levels
          ⟨plantedRoot choice.n choice.logInvRate st.1.levels,
            evalWords ((realPick choice.n choice.data).committed m) z'⟩ p
          (ZkLayout.value choice.data p) z' seed) ε state := by
      rw [hg2, hdrv]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      ((opening_step_proved hvalid st2 _ _ p _ z' seed state ε _ R hR hz.1 hd2 hs2 hfresh
        B).trans (add_le_add (add_le_add (hmax z' p ε hhide) le_rfl) le_rfl))
    obtain ⟨hev, -⟩ := hy
    have hev' : (ZkLayout.value choice.data p ≠ ZkLayout.value choice.data p ∨
        z' ≠ z' ∨ B p z' (coinsOf (⟨.sample, ε⟩ :: iopPart y.1.transcript))) ∨
        (Rpm.Free.Trace.finalState st2 y.1).1.driver.failed = true := hev
    rcases hev' with (h | h | h) | h
    · exact absurd rfl h
    · exact absurd rfl h
    · exact .inl h
    · exact .inr h

include hvalid hcalls hmax hood in
/-- **One attempt against the ideal challenges**, where `G z` bounds
the views of the ideal challenges at `z` that are in `B`, and `B` holds at the out-of-domain points
the layout does not admit. -/
theorem attempt_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) (z : List E)
    (hacc : (z.all fun x ↦ !inK x) = true) (st : GState choice.n)
    (hs : Sized3 Nmax st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hz : PointAt choice.n choice.logInvRate st.2.1
      (plantedRoot choice.n choice.logInvRate st.1.levels) z)
    (hfail : st.1.driver.failed = false) :
    Pr{let b ← (fun y ↦ (EvAtt choice.data B z y.1.transcript ∨
          (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
          ¬Rpm.Free.Trace.Any (fun τ ↦ Hit choice.data (m :: rest) (⟨.plant, (z, z)⟩ :: τ)) st
            y.1) <$>
        (attemptMoves (realPick choice.n choice.data) choice.logInvRate m z).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← G z}[b] + attErr Nmax Q₂ := by
  rw [attemptMoves, map_runTrace_query]
  refine (prEvent_bind_le_bad _ _
    (fun w ↦ ¬AnnouncePost choice Nmax Q₂ st z
      (evalWords ((realPick choice.n choice.data).committed m) z) w)
    (ε := Pr{let b ← G z}[b] + (ENNReal.ofReal (invErr (Nmax + Q₂ + openCost) 1) +
      (ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) + ENNReal.ofReal grindError)))
    fun w hw hpost ↦ ?_).trans ?_
  · obtain ⟨r, st'⟩ := w
    obtain ⟨hs', hinv', hw1⟩ := not_not.mp hpost
    rcases r with _ | ⟨p, v, z'⟩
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
      obtain ⟨rfl, hhide, rfl, seed, hdrv, hseed⟩ := hw1
      obtain ⟨R, hR⟩ := tableMoves_eq_query (zkLevels choice.n choice.logInvRate)
        (choice.n + 2) choice.logInvRate (ZkLayout.point p).toList z'
        ((realPick choice.n choice.data).opened m z' p (ZkLayout.value choice.data p))
      have hmoves : openingMoves (realPick choice.n choice.data) choice.logInvRate m
          (some (p, ZkLayout.value choice.data p, z')) =
            .query (.iop .sample) fun ε ↦ iopMoves (R ε) := by
        rw [openingMoves, hR, iopMoves]
      dsimp only
      rw [hmoves, map_runTrace_query]
      refine (prEvent_bind_le_bad _ _
        (fun w2 ↦ ¬SamplePost choice (Nmax + Q₂ + openCost) st' w2)
        (ε := Pr{let b ← G z'}[b] + ENNReal.ofReal (openErr (Nmax + Q₂ + openCost + 1)) +
          ENNReal.ofReal grindError)
        fun w2 hw2 hpost2 ↦ ?_).trans ?_
      · obtain ⟨ε, st2⟩ := w2
        obtain ⟨state, hε, hε0, hg2, hs2, hinv2, hfreshImp⟩ := not_not.mp hpost2
        dsimp only at hε hε0 hg2 hs2 hinv2 hfreshImp
        exact attempt_sampled_le hvalid B G hmax hood m rest st st' st2 p z' hacc hhide hz seed
          state hdrv R hR ε hε0 hg2 hs2 hfreshImp
      · refine (add_le_add (sample_step_proved st' _ _ p _ z' seed hdrv hseed hs' hinv')
          le_rfl).trans (le_of_eq ?_)
        ring
  · refine (add_le_add (announce_step_proved hvalid st z _ hs hinv hz hcalls) le_rfl).trans
      (le_of_eq ?_)
    rw [attErr]
    ring

end Attempt

/-! ## The attempts in turn -/

/-- **The bad runs of the strategy** from the state `st`: the history is bad (`EvTail`) or a
proof of work finds no nonce, and no edge holds the first round message that the masks give at
the opening's first challenge. -/
def RunBad {choice : EnvChoice} (B : Vector E choice.n → List E → Level0Coins → Prop)
    (masks : List (Vector K (2 ^ (choice.n + 2)))) (st : GState choice.n)
    (y : Rpm.Free.Trace (GMove choice.n) GMove.Answer (GState choice.n) × Unit) : Prop :=
  (EvTail choice.data B y.1.transcript ∨
      (Rpm.Free.Trace.finalState st y.1).1.driver.failed = true) ∧
    ¬Rpm.Free.Trace.Any (Hit choice.data masks) st y.1

/-- An edge that holds the first round message of the next masks, after a refused answer to
`plant` with one point of `n + 2` coordinates, holds that of the masks. -/
theorem hit_cons_refused {n : Nat} {data : Vector K (ZkLayout.dataLen n)} (m : Vector K (2 ^ (n + 2)))
    (rest : List (Vector K (2 ^ (n + 2)))) (z : List E) (hz : z.length = n + 2)
    (hacc : ¬(z.all fun x ↦ !inK x) = true) (τ : GHistory n) (q : GMove n) (s : GState n)
    (r : q.Answer) (s' : GState n) (h : Hit data rest τ q s r s') :
    Hit data (m :: rest) (⟨.plant, (z, z)⟩ :: τ) q s r s' := by
  obtain ⟨ε, hε, e, he, hq, hmm, hok, h0, hfc⟩ := h
  refine ⟨ε, hε, e, he, hq, fun hm ↦ hmm (mismatch_of_cons_refused ?_ hacc hm),
    hok.cons_plant _, h0, ?_⟩
  · rintro (h | h)
    · exact h rfl
    · exact h hz
  · exact (firstCoeff_cons_plant data m rest (z, z) τ ε).trans ((ite_eq_right hacc).trans hfc)

section Strategy

variable {choice : EnvChoice} (hvalid : ZkLayout.Valid choice.n choice.logInvRate)
  (B : Vector E choice.n → List E → Level0Coins → Prop) (G : List E → ProbComp Prop)
  {Nmax Q₂ : Nat}
  (hcalls : ∀ commitment,
    Common.QueryCostAtMost (lazyOps.env (choice.choosePoint commitment)) callCost Q₂)
  (hmax : ∀ (z : List E) (p : Vector E choice.n) (ε : E), ZkLayout.hides p = true →
    Pr{let b ← idealCoins choice.logInvRate
        (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] ≤ Pr{let b ← G z}[b])
  (hood : ∀ (p : Vector E choice.n) (z : List E) (c : Level0Coins), ¬ZkLayout.oodOk z →
    B p z c)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- The strategy with no masks left has no bad run. -/
theorem strategy_nil (st : GState choice.n) (hfail : st.1.driver.failed = false) :
    Pr{let b ← RunBad B [] st <$>
        (gameStrategy (realPick choice.n choice.data) choice.logInvRate []).runTrace
          (gameEnv plainBase choice) st}[b] = 0 := by
  rw [gameStrategy, Rpm.Free.runTrace_pure, map_pure]
  refine prEvent_pure_of_not ?_
  rintro ⟨hev | hev, -⟩
  · exact hev
  · have hev' : st.1.driver.failed = true := hev
    rw [hfail] at hev'
    exact absurd hev' (by simp)

include hvalid hcalls hmax hood in
/-- **One attempt more.** -/
theorem strategy_cons_le (m : Vector K (2 ^ (choice.n + 2)))
    (rest : List (Vector K (2 ^ (choice.n + 2)))) {N : Nat} (st : GState choice.n)
    (hN : N + plantCost ≤ Nmax) (hs : Sized3 N st.2.1 st.2.2) (hinv : SimInv st.2.1 st.2.2)
    (hfail : st.1.driver.failed = false) (Tl : (Fin (choice.n + 2) → E) → ProbComp Prop)
    (R η' : ℝ≥0∞)
    (ih : ∀ st' : GState choice.n, Sized3 (N + plantCost) st'.2.1 st'.2.2 →
      SimInv st'.2.1 st'.2.2 → st'.1.driver.failed = false →
      Pr{let b ← RunBad B rest st' <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate rest).runTrace
            (gameEnv plainBase choice) st'}[b] ≤ R)
    (hTl : ∀ u, R ≤ Pr{let b ← Tl u}[b] + attErr Nmax Q₂ + η') :
    Pr{let b ← RunBad B (m :: rest) st <$>
        (gameStrategy (realPick choice.n choice.data) choice.logInvRate (m :: rest)).runTrace
          (gameEnv plainBase choice) st}[b] ≤
      Pr{let b ← ($ᵗ (Fin (choice.n + 2) → E)) >>= fun u ↦
          if ((List.ofFn u).all fun x ↦ !inK x) = true then G (List.ofFn u) else Tl u}[b] +
        attErr Nmax Q₂ +
        Pr{let u ← $ᵗ (Fin (choice.n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] *
          η' + ENNReal.ofReal (plantErr N) := by
  rw [gameStrategy, map_runTrace_query]
  refine plant_step_proved hvalid st hs hinv _ _
    (fun u ↦ ((List.ofFn u).all fun x ↦ !inK x) = true) _ η' ?_
  rintro ⟨⟨z1, z2⟩, st'⟩ hw u ⟨h1, h2, hg, hpt, hs', hinv'⟩
  dsimp only at h1 h2 hg hpt hs' hinv'
  subst h1 h2
  have hfail' : st'.1.driver.failed = false := by
    have hd : st'.1.driver = st.1.driver := by rw [hg]
    rw [hd]
    exact hfail
  constructor
  · intro hP
    simp only [hP, ↓reduceIte]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      (attempt_le hvalid B G hcalls hmax hood m rest (List.ofFn u) hP st' (hs'.mono hN) hinv' hpt
        hfail')
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_left hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr h)⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h
  · intro hP
    simp only [hP]
    refine (prEvent_mono_of_support _ _ _ fun y _ hy ↦ ?_).trans
      ((ih st' hs' hinv' hfail').trans (hTl u))
    obtain ⟨hev, hnh⟩ := hy
    have hev' : EvTail choice.data B (⟨.plant, (List.ofFn u, List.ofFn u)⟩ :: y.1.transcript) ∨
        (Rpm.Free.Trace.finalState st' y.1).1.driver.failed = true := hev
    rw [evTail_cons_plant, ite_eq_right hP] at hev'
    refine ⟨?_, fun h ↦ hnh (.inr (trace_any_mono y.1
      (hit_cons_refused m rest (List.ofFn u) List.length_ofFn hP) st' h))⟩
    rcases hev' with ((h | h) | h) | h
    · exact absurd rfl h
    · exact absurd List.length_ofFn h
    · exact .inl h
    · exact .inr h

include hvalid hcalls hmax hood in
/-- **The strategy against the ideal commitment.** -/
theorem strategy_le :
    ∀ (masks : List (Vector K (2 ^ (choice.n + 2)))) (N : Nat) (st : GState choice.n),
      N + masks.length * plantCost ≤ Nmax → Sized3 N st.2.1 st.2.2 → SimInv st.2.1 st.2.2 →
      st.1.driver.failed = false →
      Pr{let b ← RunBad B masks st <$>
          (gameStrategy (realPick choice.n choice.data) choice.logInvRate masks).runTrace
            (gameEnv plainBase choice) st}[b] ≤
        Pr{let b ← idealPoint (choice.n + 2) (masks.length - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr Nmax Q₂ + pErr choice.n masks.length N
  | [], N, st, _, _, _, hfail => (strategy_nil B st hfail).le.trans zero_le
  | [m], N, st, hN, hs, hinv, hfail => by
    have hN' : N + plantCost ≤ Nmax := by simpa using hN
    refine (strategy_cons_le hvalid B G hcalls hmax hood m [] st hN' hs hinv hfail
      (fun u ↦ G (List.ofFn u)) 0 0 (fun st' _ _ hfail' ↦ (strategy_nil B st' hfail').le)
      fun u ↦ zero_le).trans (le_of_eq ?_)
    rw [show ([m].length - 1) = 0 from rfl, idealPoint]
    simp only [ite_self]
    show _ = _ + _ + (_ + _ * 0)
    ring
  | m :: m' :: rest, N, st, hN, hs, hinv, hfail => by
    have hN1 : N + plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN
      omega
    have hN2 : N + plantCost + (m' :: rest).length * plantCost ≤ Nmax := by
      simp only [List.length_cons, Nat.add_mul, one_mul] at hN ⊢
      omega
    refine (strategy_cons_le hvalid B G hcalls hmax hood m (m' :: rest) st hN1 hs hinv hfail
      (fun _ ↦ idealPoint (choice.n + 2) rest.length >>= fun w ↦ G (List.ofFn w)) _
      (pErr choice.n (m' :: rest).length (N + plantCost))
      (fun st' hs' hinv' hfail' ↦
        strategy_le (m' :: rest) (N + plantCost) st' hN2 hs' hinv' hfail')
      fun u ↦ le_rfl).trans (le_of_eq ?_)
    rw [show (m :: m' :: rest).length - 1 = rest.length + 1 from rfl, idealPoint_succ_bind]
    show _ = _ + _ + (_ + _ * _)
    ring

end Strategy

/-! ## The masks drawn -/

/-- **The run after the environment's choice against the ideal commitment**: the event of the opening is on the challenges of the history (`OpenedIn`), and `G`
bounds the views of the ideal challenges that are in `B`. -/
theorem runHas_le (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop)
    (c : EnvChoice × (RomSim × RomCache)) (hvalid : ZkLayout.Valid c.1.n c.1.logInvRate)
    (G : List E → ProbComp Prop) {Q₁ Q₂ : Nat}
    (hcalls : ∀ commitment,
      Common.QueryCostAtMost (lazyOps.env (c.1.choosePoint commitment)) callCost Q₂)
    (hmax : ∀ (z : List E) (p : Vector E c.1.n) (ε : E), ZkLayout.hides p = true →
      Pr{let b ← idealCoins c.1.logInvRate
          (fun p z coins ↦ ∃ c', StopView coins c' ∧ B c.1.n c.1.logInvRate p z c') p z ε}[b] ≤
        Pr{let b ← G z}[b])
    (hood : ∀ (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins),
      ¬ZkLayout.oodOk z → B n logInvRate p z c)
    (hs : Sized3 Q₁ c.2.1 c.2.2) (hinv : SimInv c.2.1 c.2.2) :
    Pr{let b ← runHas realPick (fun choice τ g ↦
        Mismatch choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
          g.driver.failed = true) c}[b] ≤
      Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
        attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ +
        ENNReal.ofReal (hitErr Q₁ Q₂) := by
  rw [runHas, ite_eq_left hvalid]
  have key : ∀ l : List (Vector K (2 ^ (c.1.n + 2))),
      Pr{let b ← (fun y ↦ Mismatch c.1.data y.1.transcript ∨
          OpenedIn (B c.1.n c.1.logInvRate) y.1.transcript ∨
            (Rpm.Free.Trace.finalState (GameState.start c.1.n, c.2) y.1).1.driver.failed = true) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
      Pr{let b ← (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] +
      Pr{let b ← RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) <$>
        (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
          (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] := by
    intro l
    refine (prEvent_mono_of_support _ _
      (fun y ↦ Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1 ∨
        RunBad (B c.1.n c.1.logInvRate) l (GameState.start c.1.n, c.2) y)
      fun y hy hev ↦ ?_).trans (prEvent_or_le _ _ _)
    by_cases hh : Rpm.Free.Trace.Any (Hit c.1.data l) (GameState.start c.1.n, c.2) y.1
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
              (gameStrategy (realPick c.1.n c.1.data) c.1.logInvRate l).runTrace
                (gameEnv plainBase c.1) (GameState.start c.1.n, c.2)}[b] ≤
        Pr{let b ← idealPoint (c.1.n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] +
          attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr c.1.n zkAttempts Q₁ := by
    refine prEvent_bind_le _ _ fun l hl ↦ ?_
    have hlen := length_of_mem_support_masksLaw hl
    have h := strategy_le hvalid (B c.1.n c.1.logInvRate) G hcalls hmax (hood c.1.n c.1.logInvRate) l Q₁
      (GameState.start c.1.n, c.2) (by rw [hlen]) hs hinv rfl
    rw [hlen] at h
    exact h
  refine (add_le_add h1 h2).trans (le_of_eq ?_)
  ring

/-! ## The terms -/

omit [ZkLayoutFacts] in
/-- **A uniform point is refused**, a coordinate in `K`, with probability at most `32 / 2^128`
on an admitted layout. -/
theorem prEvent_refused_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) :
    Pr{let u ← $ᵗ (Fin (n + 2) → E)}[¬((List.ofFn u).all fun x ↦ !inK x) = true] ≤
      ENNReal.ofReal (32 / 2 ^ 128) := by
  refine (prEvent_mono _ _ _ fun u hu ↦ ?_).trans
    ((prEvent_uniform_exists_inK_le (n + 2)).trans (ENNReal.ofReal_le_ofReal ?_))
  · by_contra hne
    refine hu (List.all_eq_true.mpr fun x hx ↦ ?_)
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hx
    have hf : inK (u i) = false := Bool.eq_false_iff.mpr fun h ↦ hne ⟨i, h⟩
    rw [hf]
    rfl
  · obtain ⟨⟨-, hmax, -, -⟩, -⟩ := hvalid.zk
    dsimp only at hmax
    unfold LeanPcs.maxVariables at hmax
    have h32 : ((n + 2 : ℕ) : ℝ) ≤ 32 := by exact_mod_cast hmax
    exact div_le_div_of_nonneg_right h32 (by positivity)

-- The bound's constants are powers of two past the default exponent threshold (256).

-- The bound's constants are powers of two past the default exponent threshold (256).

-- The bound's constants are powers of two past the default exponent threshold (256).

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

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **The best point and batching challenge at each out-of-domain point**: a bound `G z` on the
views in `B` of the ideal challenges at `z`, over every point the layout hides and every batching
challenge, whose average over the ideal out-of-domain points is at most `δ`, if every ideal
opening meets `B` with probability at most `δ`. -/
theorem exists_best_coins {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    (B : Vector E n → List E → Level0Coins → Prop) (δ : ℝ≥0∞)
    (hB : ∀ choose : List E → Vector E n × E, (∀ z, ZkLayout.hides (choose z).1 = true) →
      ∀ queries : ProbComp (List Nat),
        (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
        Pr{let b ← idealOpening (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c)
            choose queries}[b] ≤ δ) :
    ∃ G : List E → ProbComp Prop,
      (∀ (z : List E) (p : Vector E n) (ε : E), ZkLayout.hides p = true →
        Pr{let b ← idealCoins logInvRate (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c)
            p z ε}[b] ≤ Pr{let b ← G z}[b]) ∧
      Pr{let b ← idealPoint (n + 2) (zkAttempts - 1) >>= fun w ↦ G (List.ofFn w)}[b] ≤ δ := by
  by_cases hex : ∃ p₀ : Vector E n, ZkLayout.hides p₀ = true
  swap
  · exact ⟨fun _ ↦ pure False, fun z p ε hp ↦ absurd ⟨p, hp⟩ hex,
      (prEvent_bind_le _ _ fun w _ ↦ (prEvent_pure_of_not id).le).trans zero_le⟩
  have : Finite (Vector E n) :=
    Finite.of_injective (fun v : Vector E n ↦ fun i : Fin n ↦ v[i])
      fun a b h ↦ Vector.ext fun i hi ↦ congrFun h ⟨i, hi⟩
  let coins := fun (z : List E) (pe : Vector E n × E) ↦ prEvent (idealCoins logInvRate
    (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) pe.1 z pe.2)
  have hch : ∀ z : List E, ∃ pe : Vector E n × E, ZkLayout.hides pe.1 = true ∧
      ∀ (p : Vector E n) (ε : E), ZkLayout.hides p = true → coins z (p, ε) ≤ coins z pe := by
    intro z
    obtain ⟨p₀, hp₀⟩ := hex
    have : Nonempty {pe : Vector E n × E // ZkLayout.hides pe.1 = true} := ⟨⟨(p₀, 0), hp₀⟩⟩
    obtain ⟨pe, hpe⟩ := Finite.exists_max
      fun pe : {pe : Vector E n × E // ZkLayout.hides pe.1 = true} ↦ coins z pe.1
    exact ⟨pe.1, pe.2, fun p ε hp ↦ hpe ⟨(p, ε), hp⟩⟩
  choose ch hch1 hch2 using hch
  refine ⟨fun z ↦ idealCoins logInvRate (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c)
    (ch z).1 z (ch z).2, fun z p ε hp ↦ hch2 z p ε hp, ?_⟩
  have h := hB ch hch1 (zkQueries n logInvRate) (zkQueries_length_proved hvalid)
  rwa [idealOpening_eq] at h

omit [ZkLayoutFacts] in
/-- **The terms of the run, added up**: `δ`, one attempt's error, the plants' and the hits' are
within `δ`, the term of the proofs of work, the freshness term less its tail and the choice's
term, when the steps' real terms are (`fresh_tail`). -/
theorem runTerms_le {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate) {Q₁ Q₂ : Nat}
    (δ : ℝ≥0∞) {Q : Nat} {tail : ℝ} (hβ0 : 0 ≤ freshError Q - tail)
    (hterms : hitErr Q₁ Q₂ + (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
        invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
        openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
      (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) ≤
      freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :
    δ + attErr (Q₁ + zkAttempts * plantCost) Q₂ + pErr n zkAttempts Q₁ +
        ENNReal.ofReal (hitErr Q₁ Q₂) ≤
      δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
        ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
  have ha := announceErr_nonneg (Q₁ + zkAttempts * plantCost) Q₂
  have hb := invErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1
  have hc := openErr_nonneg (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)
  have hd := plantErr_nonneg Q₁
  have he := plantErr_nonneg (Q₁ + plantCost)
  have hh := hitErr_nonneg Q₁ Q₂
  have e1 : attErr (Q₁ + zkAttempts * plantCost) Q₂ =
      ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
        invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
        openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
      ENNReal.ofReal grindError := by
    rw [attErr, ENNReal.ofReal_add (add_nonneg ha hb) hc, ENNReal.ofReal_add ha hb]
    ring
  have e2 : pErr n zkAttempts Q₁ ≤
      ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) := by
    show ENNReal.ofReal (plantErr Q₁) + _ * (ENNReal.ofReal (plantErr (Q₁ + plantCost)) +
      _ * 0) ≤ _
    rw [mul_zero, add_zero, ENNReal.ofReal_add hd (mul_nonneg (by positivity) he),
      ENNReal.ofReal_mul (by positivity)]
    exact add_le_add le_rfl (mul_le_mul' (prEvent_refused_le hvalid) le_rfl)
  calc _ ≤ δ + (ENNReal.ofReal (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
          invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
          openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
        ENNReal.ofReal grindError) +
        ENNReal.ofReal (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost)) +
        ENNReal.ofReal (hitErr Q₁ Q₂) := by
        rw [e1]
        exact add_le_add (add_le_add le_rfl e2) le_rfl
    _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (hitErr Q₁ Q₂ +
          (announceErr (Q₁ + zkAttempts * plantCost) Q₂ +
            invErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost) 1 +
            openErr (Q₁ + zkAttempts * plantCost + Q₂ + openCost + 1)) +
          (plantErr Q₁ + 32 / 2 ^ 128 * plantErr (Q₁ + plantCost))) := by
        rw [ENNReal.ofReal_add (add_nonneg hh (add_nonneg (add_nonneg ha hb) hc))
            (add_nonneg hd (mul_nonneg (by positivity) he)),
          ENNReal.ofReal_add hh (add_nonneg (add_nonneg ha hb) hc)]
        ring
    _ ≤ δ + ENNReal.ofReal grindError +
          ENNReal.ofReal (freshError Q - tail + (Q₂ : ℝ) / 2 ^ 192) :=
        add_le_add le_rfl (ENNReal.ofReal_le_ofReal hterms)
    _ = δ + ENNReal.ofReal grindError + ENNReal.ofReal (freshError Q - tail) +
          ENNReal.ofReal ((Q₂ : ℝ) / 2 ^ 192) := by
        rw [ENNReal.ofReal_add hβ0 (by positivity)]
        ring

/-- **The run against the ideal opening.** Let `B` be a set of
challenges that a view (`StopView`) of the challenges of the ideal opening meets with
probability at most `δ`, and that holds at the out-of-domain points the layout does not admit
(`ZkLayout.oodOk`). Then in the Merkle-lazy run of the strategy on the honest
table, after the choice of an environment of at most `Q` calls, the history has a mismatch, or
the challenges of its opening are in `B`, or a proof of work of the opening finds no nonce, with
probability at most `δ` plus the freshness term and the term of the proofs of work. The choice of
the environment (`choice_step_proved`), then the run for the best ideal challenges
(`exists_best_coins`, `runHas_le`), the terms added up (`runTerms_le`). -/
theorem run_le_ideal {env : Environment} {Q : Nat}
    (hD : env.CallsAtMost Q)
    (B : (n : Nat) → Nat → Vector E n → List E → Level0Coins → Prop) (δ : ℝ≥0∞)
    (hB : ∀ (n logInvRate : Nat), ZkLayout.Valid n logInvRate →
      ∀ choose : List E → Vector E n × E, (∀ z, ZkLayout.hides (choose z).1 = true) →
      ∀ queries : ProbComp (List Nat),
        (∀ positions ∈ support queries, positions.length + 3 ≤ 2 ^ 9) →
        Pr{let b ← idealOpening (fun p z coins ↦ ∃ c, StopView coins c ∧ B n logInvRate p z c)
            choose queries}[b] ≤ δ)
    (hood : ∀ (n logInvRate : Nat) (p : Vector E n) (z : List E) (c : Level0Coins),
      ¬ZkLayout.oodOk z → B n logInvRate p z c) :
    Pr{let b ← choiceRun plainBase env (Common.SimState.init Common.KState320.zero, ∅) >>=
        runHas realPick fun choice τ g ↦
          Mismatch choice.data τ ∨ OpenedIn (B choice.n choice.logInvRate) τ ∨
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
  · by_cases hvalid : ZkLayout.Valid c.1.n c.1.logInvRate
    swap
    · rw [runHas, ite_eq_right hvalid]
      exact (prEvent_pure_of_not id).le.trans zero_le
    obtain ⟨G, hmax, hJ⟩ := exists_best_coins hvalid (B c.1.n c.1.logInvRate) δ
      (hB c.1.n c.1.logInvRate hvalid)
    exact (runHas_le B c hvalid G hcalls hmax hood hs hinv).trans
      ((add_le_add (add_le_add (add_le_add hJ le_rfl) le_rfl) le_rfl).trans
        (runTerms_le hvalid δ hβ0 (hterms Q₁ Q₂ hQ)))
  · rw [← htail, add_assoc, ← ENNReal.ofReal_add hβ0 htail0, sub_add_cancel]
    ring

end LeanPcs.Zk.Masked

end
