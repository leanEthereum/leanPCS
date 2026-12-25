module

public import PcsUse.Zk.Step.RunIdealOpening
public import PcsUse.Zk.Step.MerkleWalk
public import LeanPcs.Complete.Levels
public import LeanPcs.WhirProver.Mle
public import LeanPcs.Zk.Step.MerkleFollows
public import PcsUse.Zk.WithHash
public import LeanPcs.Zk.Stop.Defs
public import PcsUse.Zk.Step.LazyOracle
public import LeanPcs.OpenPruned
public import LeanPcs.Complete.Coupling
public import LeanPcs.Complete.Moves
public import LeanPcs.ToMathlib.List
public import LeanPcs.Protocol.KeccakHash
public import LeanPcs.Zk.Step.LazyWalk
public import PcsUse.Zk.Stop.IdealEvent
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanPcs.Protocol.EndToEnd.Sound.Moves
public import LeanPcs.Zk.Stop.Program
public import LeanPcs.Zk.Step.RunIdealOpeningCoins

/-!
# The ideal driver's challenges of level `0`

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Step/RunIdealOpeningCoins.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

`idealDriver_coins_le_proved`, step S5c of the opening from a fresh start
(`RunIdealOpening.lean`): in the ideal driver's run of the script of an
opening, the challenges of level `0` are six uniform fold challenges and positions of the law
`zkQueries`.

* **The bound of a program** (`walkBound`): the probability of an event of the challenges and of
  the positions opened in the committed matrix `0`, along the verifier's program, over uniform
  challenges and every scalar and row read. It composes along `bind` (`walkBound_bind`).
* **The ideal driver's run is within the bound of its program** (`idealRun_le_walkBound`), for a
  script that follows the program until the program ends (`WeakFollows`): a challenge is a
  uniform draw of its own, whether a proof of work left it or not.
* **The bound of the levels** (`walkBound_stop_whirLevels_le`): the fold challenges of the first
  level, the positions that `sampleQueries` gives on uniform challenges, and no opening of the
  committed matrix `0` after that level (`noZero_whirLevels`). The program is worth, at its end,
  one if more challenges make the event hold and zero otherwise (`endValue`).
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`, `[ZkLayoutM2]`, `[ZkLayoutRare]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare]

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier LeanPcs.RpmVcv
open LeanPcs.WhirProver (Script stackWordFast)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## The challenges and the opened positions of a history -/

/-! ## The ideal driver, a move at a time -/

section Ideal

variable {A α : Type}

end Ideal

/-! ## Draws of uniform challenges -/

/-! ## The bound of a program -/

section Bound

variable {A B : Type} {τ : List E → List Nat → ℝ≥0∞}

variable {φ : A → List Nat → List E → List Nat → ℝ≥0∞} {hts : List Nat} {cs : List E}
  {qs : List Nat}

end Bound

/-! ## Programs that only sample -/

/-! ## Programs that never open the committed matrix `0` -/

/-! ## The ideal driver's run is within the bound of its program -/

section IdealRun

variable {A β : Type} (Ev : List E → List Nat → Prop) (τ : List E → List Nat → ℝ≥0∞)

/-- **The ideal driver's run from the program `P` is within `P`'s bound**: from a state of the
driver that has neither stopped nor awaits rows, with or without a challenge that a proof of work
left (`gd`, drawn uniformly), for every script that follows `P` until it ends, the event `Ev` of
the challenges and of the positions opened in the committed matrix `0` is at most as likely as the
bound of `P`, worth `τ` at its end. -/
def IdealRunLe (β : Type) (P : VerifierProgram A) : Prop :=
  ∀ (S : Script β) (cs0 : List (Nat × Word)) (st : KeccakState) (pend : List (E × Nat))
    (trees : List (Tree × Nat)) (front back : Bytes) (heard : History) (failed : Bool)
    (gd : ProbComp (Option E)),
    WeakFollows S P cs0 → (gd = pure none ∨ gd = some <$> ($ᵗ E)) →
    cs0.map (·.1) = trees.map (·.1.height) →
    Pr{let w ← gd >>= fun g ↦
        ((S.moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
          ⟨P, ⟨st, pend, g⟩, trees, front, back, heard, false, false, failed⟩}[
      Ev (challengesOf w.2.heard) (zeroQueries w.2.heard)] ≤
    walkBound τ (fun _ _ cs qs ↦ τ cs qs) P (cs0.map (·.1)) (challengesOf heard)
      (zeroQueries heard)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- At a program that has ended: the event's probability is at most `τ`, if `τ` is at least one
wherever more challenges make the event hold. -/
theorem idealRunLe_ended (hτ : ∀ cs cs' qs, Ev (cs ++ cs') qs → 1 ≤ τ cs qs)
    {P : VerifierProgram A} (hP : (∃ a, P = .ret a) ∨ P = .fail) : IdealRunLe Ev τ β P := by
  rcases hP with ⟨a, rfl⟩ | rfl <;>
  exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ ↦ prEvent_bind_le_of_forall_le _ _ _ fun _ ↦
    prEvent_ended_le Ev τ hτ _ _ (by simp)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A read**: the scalar the script sends, then the bound of the program after it. -/
theorem idealRunLe_read {k : E → VerifierProgram A} (ih : ∀ x, IdealRunLe Ev τ β (k x)) :
    IdealRunLe Ev τ β (.read k) := by
  intro S cs0 st pend trees front back heard failed gd hF hgd hts
  cases S <;> simp only [WeakFollows] at hF
  rename_i x S
  simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveIdeal_send, pure_bind,
    walkBound]
  have h := ih x S cs0 st pend trees front back
    (heard ++ [(⟨.send x, ()⟩ : (q : Move Word) × q.Answer)]) failed gd hF hgd hts
  rw [challengesOf_snoc_send, zeroQueries_snoc_send] at h
  exact h.trans (le_iSup (fun x ↦ walkBound τ (fun _ _ cs qs ↦ τ cs qs) (k x) _ _ _) x)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A challenge**: drawn uniformly (the one a proof of work left, or a fresh one), then the
average of the bounds after it. -/
theorem idealRunLe_sample {k : E → VerifierProgram A} (ih : ∀ c, IdealRunLe Ev τ β (k c)) :
    IdealRunLe Ev τ β (.sample k) := by
  intro S cs0 st pend trees front back heard failed gd hF hgd hts
  cases S <;> simp only [WeakFollows] at hF
  rename_i S
  have hrun : (gd >>= fun g ↦
      (((Script.sample S).moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
        ⟨.sample k, ⟨st, pend, g⟩, trees, front, back, heard, false, false, failed⟩) =
      ($ᵗ E) >>= fun c ↦
        (((S c).moves id (cs0.map (·.2))).interp (driveIdeal fun _ ↦ (0, []))).run
          ⟨k c, ⟨st, pend, none⟩, trees, front, back,
            heard ++ [(⟨.sample, c⟩ : (q : Move Word) × q.Answer)], false, false, failed⟩ := by
    rcases hgd with rfl | rfl
    · simp only [pure_bind, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
        driveIdeal_sample_none, bind_assoc]
    · simp only [bind_map_left, Script.moves, Rpm.Free.interp_query, StateT.run_bind,
        driveIdeal_sample_some, pure_bind]
  rw [hrun, prEvent_bind_eq_sum_fintype]
  simp only [walkBound]
  refine Finset.sum_le_sum fun c _ ↦ mul_le_mul' le_rfl ?_
  have h := ih c (S c) cs0 st pend trees front back
    (heard ++ [(⟨.sample, c⟩ : (q : Move Word) × q.Answer)]) failed (pure none) (hF c)
    (.inl rfl) hts
  rwa [pure_bind, challengesOf_snoc_sample, zeroQueries_snoc_sample] at h

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A proof of work**: it leaves a uniform challenge for the next sample; the same bound. -/
theorem idealRunLe_grind {bits : ℕ} {k : VerifierProgram A} (ih : IdealRunLe Ev τ β k) :
    IdealRunLe Ev τ β (.grind bits k) := by
  intro S cs0 st pend trees front back heard failed gd hF hgd hts
  cases S <;> simp only [WeakFollows] at hF
  rename_i S
  simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, driveIdeal_grind, bind_assoc,
    pure_bind, walkBound]
  refine prEvent_bind_le_of_forall_le _ _ _ fun g ↦ ?_
  have h := ih S cs0 st pend trees front back
    (heard ++ [(⟨.grind, ()⟩ : (q : Move Word) × q.Answer)]) failed (some <$> ($ᵗ E)) hF
    (.inr rfl) hts
  rwa [bind_map_left, challengesOf_snoc_grind, zeroQueries_snoc_grind] at h

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A commitment**: the script's matrix appended to the committed ones and to the trees, with
its height; the same bound. -/
theorem idealRunLe_commit {height width row : ℕ} {k : VerifierProgram A}
    (ih : IdealRunLe Ev τ β k) : IdealRunLe Ev τ β (.commit height width row k) := by
  intro S cs0 st pend trees front back heard failed gd hF hgd hts
  cases S <;> simp only [WeakFollows] at hF
  rename_i W S
  simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind, id_eq, driveIdeal_commit,
    pure_bind, walkBound]
  have h := ih S (cs0 ++ [(height, W)]) st pend (trees ++ [(⟨height, W, #[]⟩, row)]) front back
    (heard ++ [(⟨.commit W, ()⟩ : (q : Move Word) × q.Answer)]) failed gd hF hgd
    (by simp [hts])
  simp only [List.map_append, List.map_cons, List.map_nil] at h
  rwa [challengesOf_snoc_commit, zeroQueries_snoc_commit] at h

/-- The committed matrix at a position where the driver holds a tree, of the tree's height. -/
theorem exists_committed_of_tree {cs0 : List (Nat × Word)} {trees : List (Tree × Nat)}
    (hts : cs0.map (·.1) = trees.map (·.1.height)) {i : ℕ} {tree : Tree} {row : ℕ}
    (htree : trees[i]? = some (tree, row)) : ∃ C, cs0[i]? = some C ∧ C.1 = tree.height := by
  have hsome : (cs0.map (·.1))[i]? = some tree.height := by
    rw [hts, List.getElem?_map, htree]
    rfl
  rw [List.getElem?_map] at hsome
  cases hc : cs0[i]? with
  | none => rw [hc] at hsome; exact absurd hsome (by simp)
  | some C => rw [hc] at hsome; exact ⟨C, rfl, by simpa using hsome⟩

/-- **An opening**: of a missing commitment, the run ends (bound `τ`); of an existing one, the
rows of the committed matrix at the positions, then the bound of the program after them. -/
theorem idealRunLe_query (hτ : ∀ cs cs' qs, Ev (cs ++ cs') qs → 1 ≤ τ cs qs) {i : ℕ}
    {ps : List ℕ} {k : List (List K) → VerifierProgram A}
    (ih : ∀ rows, IdealRunLe Ev τ β (k rows)) : IdealRunLe Ev τ β (.query i ps k) := by
  intro S cs0 st pend trees front back heard failed gd hF hgd hts
  cases S <;> simp only [WeakFollows] at hF
  rename_i S
  cases htree : trees[i]? with
  | none =>
    have hnone : (cs0.map (·.1))[i]? = none := by
      rw [hts, List.getElem?_map, htree]
      rfl
    simp only [walkBound, hnone]
    refine prEvent_bind_le_of_forall_le _ _ _ fun g ↦ ?_
    simp only [Script.moves]
    rw [Rpm.Free.interp_query, StateT.run_bind,
      driveIdeal_query_none _ _ _ _ _ _ _ _ _ _ htree, pure_bind]
    refine (prEvent_ended_le Ev τ hτ _ _ (.inl rfl)).trans_eq ?_
    dsimp only
    rw [challengesOf_snoc_query, zeroQueries_snoc_query]
    simp
  | some tr =>
    obtain ⟨tree, row⟩ := tr
    obtain ⟨C, hC, hC1⟩ := exists_committed_of_tree hts htree
    have hsome : (cs0.map (·.1))[i]? = some tree.height := by
      rw [List.getElem?_map, hC, ← hC1]
      rfl
    have hrows : (ps.map (· % 2 ^ tree.height)).map ((cs0.map (·.2)).getD i fun _ ↦ []) =
        ps.map fun q ↦ C.2 (q % 2 ^ C.1) := by
      rw [show (cs0.map (·.2)).getD i (fun _ ↦ []) = C.2 by
        simp [List.getD_eq_getElem?_getD, hC], List.map_map, hC1]
      rfl
    have hF' := hF C hC
    rw [← hrows] at hF'
    simp only [Script.moves, Rpm.Free.interp_query, StateT.run_bind,
      driveIdeal_query_some _ _ _ _ _ _ _ _ _ _ _ _ htree, pure_bind,
      driveIdeal_rows _ _ _ _ _ _ _ _ _ _ _ _ _ htree, walkBound, hsome]
    have h := ih _ (S _) cs0 st pend trees front back
      (heard ++ [(⟨.query, (i, ps.map (· % 2 ^ tree.height))⟩ : (q : Move Word) × q.Answer)] ++
        [(⟨.rows ((ps.map (· % 2 ^ tree.height)).map ((cs0.map (·.2)).getD i fun _ ↦ [])), ()⟩ :
          (q : Move Word) × q.Answer)])
      failed gd hF' hgd hts
    rw [challengesOf_snoc_rows, challengesOf_snoc_query, zeroQueries_snoc_rows,
      zeroQueries_snoc_query] at h
    exact h.trans (le_iSup (fun rows ↦ walkBound τ (fun _ _ cs qs ↦ τ cs qs) (k rows) _ _ _) _)

end IdealRun

/-! ## The bound of the levels -/

/-! ## The opening -/

/-- The state of the opening's run after the batching challenge. -/
theorem sampledDriver_openDriver (n logInvRate : Nat) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E n) (v : E) (z : List E) (seed state : KeccakState)
    (ε : E) :
    sampledDriver (openDriver n logInvRate levels commitment p v z seed) ε state =
      ⟨stopInK 0 Spec.Whir.initialFold
          (LeanPcs.whirLevels (n + 2) (((zkLevels n logInvRate).head?.map (·.whir.fold)).getD 0)
            (fun x ↦ eqEval (ZkLayout.point p).toList x + ε * eqEval z x) 0 (zkLevels n logInvRate)
            ⟨v + ε * commitment.oodValue, [], []⟩),
        ⟨state, [], none⟩,
        [(⟨zkHeight n logInvRate, fun _ ↦ [], levels⟩, (⟨n + 2, logInvRate⟩ : Shape).lanes)],
        [], [], [⟨.sample, ε⟩], false, false, false⟩ := rfl

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **The challenges read are a view**: if the fold challenges `a` first meet `K` at `j`, the
event read at `ε`, the first `j + 1` of `a` and any later challenges, with no position; otherwise
read at `ε`, `a` and any later challenges with the positions `qs`: either way the event holds at a
view (`StopView`) of `ε`, `a` and `qs`. -/
theorem exists_stopView_of_read (B : Level0Coins → Prop) (ε : E) (a : Fin Spec.Whir.initialFold → E)
    (qs : List Nat)
    (h : match (List.ofFn a).findIdx? (fun x ↦ inK x) with
      | none => ∃ cs', coinsEvent B ([ε] ++ List.ofFn a ++ cs') qs
      | some j => ∃ cs', coinsEvent B ([ε] ++ (List.ofFn a).take (j + 1) ++ cs') []) :
    ∃ c, StopView ⟨ε, List.ofFn a, qs⟩ c ∧ B c := by
  split at h
  · rename_i hfind
    obtain ⟨cs', h⟩ := h
    rw [coinsEvent_append] at h
    exact ⟨_, stopView_of_none hfind, h⟩
  · rename_i j hfind
    obtain ⟨cs', h⟩ := h
    have hj : j < Spec.Whir.initialFold := by
      have := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
      rwa [List.length_ofFn] at this
    have h' : B ⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Spec.Whir.initialFold, []⟩ := h
    refine ⟨⟨ε, ((List.ofFn a).take (j + 1) ++ cs').take Spec.Whir.initialFold, []⟩,
      stopView_of_some (coins := ⟨ε, List.ofFn a, _⟩) hfind rfl ?_ rfl, h'⟩
    show (((List.ofFn a).take (j + 1) ++ cs').take Spec.Whir.initialFold).take (j + 1) =
      (List.ofFn a).take (j + 1)
    rw [List.take_take, Nat.min_eq_left (by omega)]
    exact List.take_left' (by rw [List.length_take, List.length_ofFn]; omega)

/-- **The ideal driver's challenges of level `0`**: the challenges of the history are a view (`StopView`) of
six uniform fold challenges and positions of the law `zkQueries`. -/
theorem idealDriver_coins_le_proved {choice : EnvChoice}
    (hvalid : ZkLayout.Valid choice.n choice.logInvRate) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E choice.n) (v : E) (z : List E)
    (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (ZkLayout.point p).toList z table = .query .sample rest)
    (hz : z.length = choice.n + 2) (B : Vector E choice.n → List E → Level0Coins → Prop) :
    Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
        (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
          state)}[B p z (coinsOf w.2.heard)] ≤
      Pr{let b ← idealCoins choice.logInvRate
          (fun p z coins ↦ ∃ c, StopView coins c ∧ B p z c) p z ε}[b] := by
  obtain ⟨first, tail, hl, hfold, -, -, htail⟩ := ladder_zkValid hvalid.zk
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Spec.Whir.initialFold := hfold
  have hzl : zkLevels choice.n choice.logInvRate =
      ⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail := by
    simp only [zkLevels, hl, Option.getD_some]
  have hheight : zkHeight choice.n choice.logInvRate =
      levelHeight (choice.n + 2) ⟨Spec.Whir.initialFold, rate, queries⟩ := by
    simp only [zkHeight, hzl, List.head?_cons, Option.map_some, Option.getD_some]
  -- the script follows the program until it ends
  have hwf : WeakFollows
      (stopScript 1 Spec.Whir.initialFold
        (proveWhir (⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          table.toArray (ZkLayout.point p).toList z))
      (stopInK 1 Spec.Whir.initialFold
        (LeanPcs.verifyWhir (⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2)
          (ZkLayout.point p).toList v z commitment.oodValue))
      [(levelHeight (choice.n + 2) ⟨Spec.Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] :=
    weakFollows_stopScript _ _ _ _ _
      (proveWhir_weakFollows (shape := ⟨choice.n + 2, choice.logInvRate⟩) hvalid.zk.1 hl table _ _
        (by simp) hz v commitment.oodValue)
  obtain ⟨k0, hk0⟩ : ∃ k0 : E → Script Unit,
      proveWhir (⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail) (choice.n + 2) table.toArray
        (ZkLayout.point p).toList z = Script.sample k0 := ⟨_, rfl⟩
  have hstopS : stopScript 1 Spec.Whir.initialFold (Script.sample k0) =
      Script.sample fun c ↦ stopScript 0 Spec.Whir.initialFold (k0 c) := rfl
  rw [hk0, hstopS, verifyWhir_eq_sample] at hwf
  have hwf' : ∀ c : E, WeakFollows (stopScript 0 Spec.Whir.initialFold (k0 c))
      (stopInK 0 Spec.Whir.initialFold (LeanPcs.whirLevels (choice.n + 2)
        (((⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail : List Level).head?.map
          (·.whir.fold)).getD 0)
        (fun x ↦ eqEval (ZkLayout.point p).toList x + c * eqEval z x) 0
        (⟨⟨Spec.Whir.initialFold, rate, queries⟩, bits⟩ :: tail)
        ⟨v + c * commitment.oodValue, [], []⟩))
      [(levelHeight (choice.n + 2) ⟨Spec.Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)] := hwf
  rw [tableMoves, hzl, hk0, hstopS] at hrest
  simp only [Script.moves] at hrest
  injection hrest with _ hrest
  subst hrest
  -- the run is within the bound of the levels
  have key := idealRun_le_walkBound (coinsEvent (B p z)) (endValue (coinsEvent (B p z)))
    (one_le_endValue _) _ (stopScript 0 Spec.Whir.initialFold (k0 ε)) _ state [] _ [] []
    [⟨.sample, ε⟩] false (pure none) (hwf' ε) (.inl rfl)
    (show [(levelHeight (choice.n + 2) ⟨Spec.Whir.initialFold, rate, queries⟩,
        stackWordFast (choice.n + 2) choice.logInvRate table.toArray)].map (·.1) =
      [((⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩ : Tree),
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)].map (·.1.height) by
      simp [hheight])
  rw [pure_bind] at key
  rw [sampledDriver_openDriver, hzl]
  refine (key.trans (walkBound_stop_whirLevels_le _ _ _ _ ⟨Spec.Whir.initialFold, rate, queries⟩ _ _
    htail _ rfl _ _)).trans ?_
  -- the positions are those of `zkQueries`, and the challenges read are a view
  have hzq : zkQueries choice.n choice.logInvRate =
      (fun r : Option (List Nat) ↦ (r.getD []).map
          (· % 2 ^ levelHeight (choice.n + 2) ⟨Spec.Whir.initialFold, rate, queries⟩)) <$>
        sampleRun (sampleQueries (choice.n + 2 - Spec.Whir.initialFold + rate) queries) := by
    simp only [zkQueries, hzl, List.head?_cons, hheight]
  rw [idealCoins, hzq]
  simp only [bind_pure_comp, Functor.map_map]
  refine prEvent_bind_mono _ _ _ fun a ↦ prEvent_mono _ _ _ fun r ↦ ?_
  exact exists_stopView_of_read (B p z) ε a _

end LeanPcs.Zk.Masked

end
