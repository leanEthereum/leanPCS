module

public import PcsUse.Zk.Step.RunIdealOpening
public import PcsUse.Zk.Step.RunIdealOpeningCoins
public import PcsUse.Zk.Step.RunIdealPlant
public import PcsUse.Zk.Step.RunIdealSample
public import LeanPcs.Protocol.Compile.Rom.Complete
public import LeanPcs.Zk.Step.RunIdealDriver

/-!
# The driver against the ideal driver

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Step/RunIdealDriver.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

`driverLeIdeal`: the comparison of the two drivers on any script (`DriverLeIdeal` of
`RunIdealOpening.lean`), for a driver whose sponge holds at most `rateScalars` waiting scalars.
Without that bound the comparison fails: `absorb` permutes only a queue of exactly `rateScalars`
scalars, and the duplex input reads the first sixteen lanes of the queue, so from a longer queue
every nonce of a search asks `π` at one input and the search fails as its first try does.

* **The states** (`Sz`): at most `M` edges, `M` answers of `F` and `M + 1` rooted states. Calls
  of `H` and programmed points keep them (`piFree_runS`, for a computation that never calls `π`).
* **A call of `π` at a new input that `F` answers** (`fresh_call`): the answer is a uniform state,
  and unless its capacity is that of the input, of an edge, of an answer of `F` or of a rooted
  state (`callErr M`), every input with its last nine lanes is new and answered by `F`, and so
  are the other new inputs of the capacity of the input (`CallPost`).
* **A duplexing against an average** (`duplex_le`): what follows a duplexing at such an input is
  at most as likely as the average, over the uniform answer, of a bound on what follows it.
* **A proof-of-work search** (`search_le`, `grind_le`): by induction on the nonces left, each a
  duplexing at a new input; a nonce passes with probability `2^-bits`, its challenge uniform
  given that.
* **The moves** (`stepLe_send`, `stepLe_sample`, `stepLe_grind`, `stepLe_commit`,
  `stepLe_query`, `stepLe_rows`), each against the ideal driver's (`StepLe`), from ready drivers
  (`stepLe_of_ready`), and the script by induction (`driver_le`).
* **The opening's case** (`opening_le_idealDriver`): the script first sends the scalar of the
  fresh start, absorbed with no call, and the program is within a budget of `2^81` calls
  (`opening_moves_cost`).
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
open LeanPcs.WhirProver (prodRound grindTries)
open LeanPcs.Prover
open LeanPcs.Zk.Calls (cost_bind cost_pure)
open OracleComp OracleSpec
open scoped ENNReal

/-! ## Events after a draw -/

/-! ## The error of the comparison -/

/-! ## The states -/

/-! ## Computations that never call `π` -/

/-- A call of `H` is no call of `π`. -/
theorem permCost_hash (data : Bytes) : Common.QueryCostAtMost (lazyOps.hash data) permCost 0 :=
  Common.isWeightBound_query (spec := LSpec) permCost (.inl (.inr (.inl data)))

/-- The nodes of a tree are hashed with no call of `π`. -/
theorem levelsH_permCost : ∀ (k : Nat) (level : Array Digest320),
    Common.QueryCostAtMost (Prover.levelsH lazyOps.hash k level) permCost 0
  | 0, _ => cost_pure _ _
  | k + 1, level => by
    refine cost_bind (a := 2 ^ k * 0) (b := 0) ?_ (fun _ ↦ cost_bind
      (levelsH_permCost k _) (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
    have h := Calls.arrayMapM_cost (w := permCost) (fun j ↦ hashPairH lazyOps.hash
      (level.getD (2 * j) default) (level.getD (2 * j + 1) default)) 0 (Array.range (2 ^ k))
      fun j _ ↦ permCost_hash _
    rw [Array.size_range] at h
    exact h

/-- A tree is built with no call of `π`. -/
theorem buildTreeH_permCost (height : Nat) (word : Word) :
    Common.QueryCostAtMost (Prover.buildTreeH lazyOps.hash height word) permCost 0 := by
  refine cost_bind (a := 2 ^ height * 0) (b := 0) ?_ (fun _ ↦ cost_bind
    (levelsH_permCost _ _) (fun _ ↦ cost_pure _ 0) le_rfl) (by omega)
  have h := Calls.arrayMapM_cost (w := permCost) (fun i ↦ hashLeafH lazyOps.hash (word i)) 0
    (Array.range (2 ^ height)) fun i _ ↦ permCost_hash _
  rw [Array.size_range] at h
  exact h

/-- The tree of a matrix has the height asked. -/
theorem height_of_mem_support_buildTreeH (height : Nat) (word : Word) :
    ∀ tree ∈ support (Prover.buildTreeH lazyOps.hash height word), tree.height = height := by
  intro tree htree
  rw [buildTreeH_eq, support_map] at htree
  obtain ⟨levels, -, rfl⟩ := htree
  rfl

/-! ## A call of `π` at a new input -/

/-! ## A duplexing -/

/-- **A duplexing is the simulator's step at the duplex input.** -/
theorem runS_duplex (sp : Sponge) (s : RomSim) (c : RomCache) :
    runS (duplex lazyOps.perm sp) s c =
      (fun w ↦ (((⟨state320Equiv.symm w.1.1, [], sp.ground⟩ : Sponge), w.1.2), w.2)) <$>
        simStep (.forward (state320Equiv (duplexInput sp))) s c := by
  show runS (lazyOps.perm (duplexInput sp) >>= fun state ↦
    pure (⟨state, [], sp.ground⟩ : Sponge)) s c = _
  rw [runS_bind, runS_perm, bind_map_left]
  simp only [runS_pure, bind_pure_comp]

/-- **A duplexing at an input that the simulator answered** changes nothing. -/
theorem runS_duplex_hit (sp : Sponge) {s : RomSim} (c : RomCache) {y : Common.KState320}
    (h : Common.forwardLookup s.edges (state320Equiv (duplexInput sp)) = some y) :
    runS (duplex lazyOps.perm sp) s c =
      pure (((⟨state320Equiv.symm y, [], sp.ground⟩ : Sponge), s), c) := by
  rw [runS_duplex, simStep_hit c h, map_pure]

/-- **A duplexing at a new input against an average.** From states of size `M` at which the
duplex input of the sponge is new and answered by `F`: if what follows the duplexing, from the
answer `u` and the states that the call leaves (`CallPost`), has probability at most `a u + η`,
then the duplexing and what follows have probability at most the average of `a` over the states,
`η`, and `callErr M`. -/
theorem duplex_le {M : Nat} {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c)
    (hx : FreshF s c (state320Equiv (duplexInput sp)))
    (F : Sponge → RomSim → RomCache → ProbComp Prop) (a : KeccakState → ℝ≥0∞) (η : ℝ≥0∞)
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (state320Equiv (duplexInput sp)) (state320Equiv u) s' c' →
        Pr{let b ← F ⟨u, [], sp.ground⟩ s' c'}[b] ≤ a u + η) :
    Pr{let b ← runS (duplex lazyOps.perm sp) s c >>= fun w ↦ F w.1.1 w.1.2 w.2}[b] ≤
      (∑ u, a u) / Fintype.card KeccakState + η + callErr M := by
  obtain ⟨next, bad, hdist, hbad, hpost⟩ := fresh_call hs hx
  rw [runS_duplex, bind_map_left, prEvent_bind_of_evalDistEq hdist, bind_map_left]
  refine (prEvent_uniform_bind_le _ (fun y ↦ a (state320Equiv.symm y)) bad (η := η)
    fun y hy ↦ ?_).trans (add_le_add (add_le_add (le_of_eq ?_) le_rfl) hbad)
  · exact h (state320Equiv.symm y) _ _ (by rw [state320Equiv.apply_symm_apply]; exact hpost y hy)
  · have hcard : Fintype.card Common.KState320 = Fintype.card KeccakState := by
      rw [Common.card_kState320, Rom.card_kstate]
    have hsum : ∑ y : Common.KState320, a (state320Equiv.symm y) = ∑ u : KeccakState, a u :=
      Fintype.sum_equiv state320Equiv.symm (fun y ↦ a (state320Equiv.symm y)) a fun y ↦ rfl
    rw [hcard, hsum]

/-! ## The sponge's next inputs -/

/-! ## A move against the ideal driver's -/

/-- **A duplexing at a new input, then a computation, against a uniform challenge**: from the
answer `u` of the call, the computation against the ideal one at the challenge of `u`. -/
theorem stepLe_duplex {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hx : FreshF s c (state320Equiv (duplexInput sp))) (hr : 1 ≤ r)
    {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : E → ProbComp (α × LazyDriver (List E))}
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (state320Equiv (duplexInput sp)) (state320Equiv u) s' c' →
        StepLe (M + 1) (r - 1) (f ⟨u, [], sp.ground⟩) (Y (challengeOf u)) s' c') :
    StepLe M r (duplex lazyOps.perm sp >>= f) (($ᵗ E) >>= Y) s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc, bind_assoc]
  refine (duplex_le hs hx (fun sp₁ s' c' ↦ runS (f sp₁) s' c' >>= fun w ↦ F w.1.1 w.1.2 w.2)
    (fun u ↦ Pr{let b ← Y (challengeOf u) >>= G}[b]) (herr (M + 1) (r - 1))
    fun u s' c' hpost ↦ h u s' c' hpost F G hFG).trans ?_
  rw [Rom.sum_challengeOf_div fun ch ↦ Pr{let b ← Y ch >>= G}[b], ← prEvent_uniform_bind,
    add_assoc]
  exact add_le_add le_rfl (herr_call hr)

/-- **A duplexing at a new input, then a computation, against a computation of the ideal
driver** that does not depend on the answer. -/
theorem stepLe_duplex_const {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hx : FreshF s c (state320Equiv (duplexInput sp))) (hr : 1 ≤ r)
    {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))}
    (h : ∀ (u : KeccakState) (s' : RomSim) (c' : RomCache),
      CallPost M s c (state320Equiv (duplexInput sp)) (state320Equiv u) s' c' →
        StepLe (M + 1) (r - 1) (f ⟨u, [], sp.ground⟩) Y s' c') :
    StepLe M r (duplex lazyOps.perm sp >>= f) Y s c := by
  intro F G hFG
  have h' := stepLe_duplex hs hx hr (Y := fun _ ↦ Y) h F G hFG
  rwa [bind_assoc, OracleComp.prEvent_bind_const] at h'

/-- **A scalar absorbed, then a computation**: the queue of the waiting scalars is permuted if
it is full, at a new input; the sponge after it has new next inputs, at most `rateScalars`
scalars waiting, and the challenge that a proof of work left. -/
theorem stepLe_absorb {α : Type} {M r : Nat} {s : RomSim} {c : RomCache} {sp : Sponge}
    (hs : Sz M s c) (hfr : SpFresh s c sp) (hlen : sp.pending.length ≤ rateScalars) (hr : 1 ≤ r)
    (x : E) (tag : Nat) {f : Sponge → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : ProbComp (α × LazyDriver (List E))}
    (h : ∀ (sp₁ : Sponge) (s' : RomSim) (c' : RomCache), Sz (M + 1) s' c' → SpFresh s' c' sp₁ →
      sp₁.pending.length ≤ rateScalars → sp₁.ground = sp.ground →
        StepLe (M + 1) (r - 1) (f sp₁) Y s' c') :
    StepLe M r (absorb lazyOps.perm sp x tag >>= f) Y s c := by
  by_cases hfull : sp.pending.length = rateScalars
  · have e : absorb lazyOps.perm sp x tag = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, tag)] } := by
      unfold absorb
      exact ite_eq_left hfull
    rw [e, bind_assoc]
    simp only [pure_bind]
    refine stepLe_duplex_const hs hfr.freshF_duplexInput hr fun u s' c' hpost ↦ ?_
    exact h _ s' c' hpost.sz (fun y hy _ ↦ hpost.freshAll' y hy) (Nat.le_of_ble_eq_true rfl) rfl
  · have e : absorb lazyOps.perm sp x tag =
        pure { sp with pending := sp.pending ++ [(x, tag)] } := by
      unfold absorb
      exact (ite_eq_right hfull).trans (pure_bind _ _)
    rw [e, pure_bind]
    refine (h _ s c (hs.mono (Nat.le_succ _)) (hfr.append (x, tag)) ?_ rfl).mono
      (herr_mono (by omega) (by omega))
    have h4 : rateScalars = 4 := rfl
    rw [h4] at hlen hfull ⊢
    show (sp.pending ++ [(x, tag)]).length ≤ 4
    rw [List.length_append, List.length_singleton]
    omega

/-! ## The ideal driver, a move at a time -/

section Ideal

variable {A : Type} (fallback : History → Nat × List Nat)

/-- The rows of an opening of a missing commitment stop the driver. -/
theorem driveLazy_rows_none (fuel : Nat) (opened : List (List K)) (i : Nat) (ps : List Nat)
    (k' : List (List K) → VerifierProgram A) (sp : Sponge) (trees : List (Tree × Nat))
    (front back : Bytes) (heard : History) (h : trees[i]? = none) :
    (driveLazy lazyOps fuel fallback (.rows opened)).run
        ⟨.query i ps k', sp, trees, front, back, heard, true, false, false⟩ =
      (pure ((), ⟨.query i ps k', sp, trees, front, back,
          heard ++ [⟨.rows opened, ()⟩], true, true, false⟩) :
        OracleComp LSpec (Move.Answer (Move.rows opened : Move Word) × LazyDriver A)) := by
  simp only [driveLazy, StateT.run, h]
  rfl

end Ideal

/-! ## The moves that call `π` at most twice -/

section Moves

variable (fb : History → Nat × List Nat)

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **A move at ready drivers decides**: a move other than the rows sent keeps the comparison of
the drivers if it does from agreeing drivers that have neither stopped, nor await rows, nor failed;
from drivers that have stopped or await rows, the move stops both. -/
theorem stepLe_of_ready (q : Move Word) (hq : ∀ opened, q ≠ .rows opened) {M r : Nat}
    {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache} (hinv : HInv M r d d' s c)
    (h : ∀ (program : VerifierProgram (List E)) (sp sp' : Sponge)
      (trees trees' : List (Tree × Nat))
      (front back front' back' : Bytes) (heard : History) (failed' : Bool),
      HInv M r ⟨program, sp, trees, front, back, heard, false, false, false⟩
        ⟨program, sp', trees', front', back', heard, false, false, failed'⟩ s c →
      StepLe M r ((driveLazy lazyOps grindTries fb q).run
          ⟨program, sp, trees, front, back, heard, false, false, false⟩)
        ((driveIdeal fb q).run ⟨program, sp', trees', front', back', heard, false, false, failed'⟩)
        s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb q).run d) ((driveIdeal fb q).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, -, -⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hf
  subst hp ha hst hh hf
  cases stopped with
  | true => cases q <;> exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | true =>
      cases q <;> first
        | exact absurd rfl (hq _)
        | cases program <;> exact stepLe_stop hinv rfl rfl
    | false => exact h _ _ _ _ _ _ _ _ _ _ _ hinv

/-- **A scalar sent**: absorbed by the driver, read by the ideal driver. -/
theorem stepLe_send (x : E) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb (.send x)).run d)
      ((driveIdeal fb (.send x)).run d') s c := by
  refine stepLe_of_ready fb (.send x) (fun _ h ↦ nomatch h) hinv
    fun program sp sp' trees trees' front back front' back' heard failed' hinv ↦ ?_
  obtain ⟨-, -, -, -, hg, ht⟩ := hinv.agree
  dsimp only at hg ht
  cases program with
  | read k =>
    have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
    have hbd : 1 ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True) (k y) (r - 1) :=
      Or.resolve_left hinv.budget Bool.false_ne_true
    rw [driveLazy_send]
    show StepLe M r _ (pure ((), LazyDriver.hear
      ⟨k x, sp', trees', front', back', heard, false, false, failed'⟩ (.send x) ())) s c
    exact stepLe_absorb hinv.sz hinv.fresh hinv.pending hbd.1 x dsObserve
      fun sp₁ s' c' hsz hfr hlen hgr ↦ stepLe_pure
        ⟨⟨rfl, rfl, rfl, rfl, hgr.trans hg, ht⟩, rfl, hlen, hsz, hfr, Or.inr (hmv x),
          Or.inr (hbd.2 x)⟩ le_rfl
  | _ => exact stepLe_stop hinv rfl rfl

/-- **A challenge asked**: squeezed by the driver, drawn by the ideal driver, or for both the
challenge that a proof of work left. -/
theorem stepLe_sample {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb .sample).run d)
      ((driveIdeal fb .sample).run d') s c := by
  refine stepLe_of_ready fb .sample (fun _ h ↦ nomatch h) hinv
    fun program sp sp' trees trees' front back front' back' heard failed' hinv ↦ ?_
  obtain ⟨state, pending, ground⟩ := sp
  obtain ⟨state', pending', ground'⟩ := sp'
  obtain ⟨-, -, -, -, hg, ht⟩ := hinv.agree
  dsimp only at hg ht
  subst hg
  cases program with
  | sample k =>
    have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
    have hbd : 1 ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True) (k y) (r - 1) :=
      Or.resolve_left hinv.budget Bool.false_ne_true
    rw [driveLazy_sample]
    cases ground with
    | some c₀ =>
      show StepLe M r (pure (c₀, LazyDriver.hear
          ⟨k c₀, ⟨state, pending, none⟩, trees, front, back, heard, false, false, false⟩
          .sample c₀))
        (pure (c₀, LazyDriver.hear
          ⟨k c₀, ⟨state', pending', none⟩, trees', front', back', heard, false, false,
            failed'⟩ .sample c₀)) s c
      exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, hinv.pending, hinv.sz,
        hinv.fresh, Or.inr (hmv c₀), Or.inr (hbd.2 c₀)⟩ (herr_mono (by omega) (by omega))
    | none =>
      simp only [squeeze, bind_assoc, pure_bind]
      show StepLe M r _ (($ᵗ E) >>= fun ch ↦ pure (ch, LazyDriver.hear
        ⟨k ch, ⟨state', pending', none⟩, trees', front', back', heard, false, false,
          failed'⟩ .sample ch)) s c
      exact stepLe_duplex hinv.sz hinv.fresh.freshF_duplexInput hbd.1 fun u s' c' hpost ↦
        stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, Nat.zero_le _, hpost.sz,
          hpost.freshAll', Or.inr (hmv _), Or.inr (hbd.2 _)⟩ le_rfl
  | _ => exact stepLe_stop hinv rfl rfl

/-- **A matrix committed**: its tree built and its root absorbed by the driver, its height kept
by the ideal driver. -/
theorem stepLe_commit (word : Word) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim}
    {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb (.commit word)).run d)
      ((driveIdeal fb (.commit word)).run d') s c := by
  refine stepLe_of_ready fb (.commit word) (fun _ h ↦ nomatch h) hinv
    fun program sp sp' trees trees' front back front' back' heard failed' hinv ↦ ?_
  obtain ⟨-, -, -, -, hg, ht⟩ := hinv.agree
  dsimp only at hg ht
  cases program with
  | commit height width row k =>
    have hmv : True ∧ MovesOk k := Or.resolve_left hinv.moves Bool.false_ne_true
    have hbd : height ≤ lazyCosts.height ∧ row ≤ width ∧ width ≤ lazyCosts.width ∧
        lazyCosts.commit height ≤ r ∧
          Calls.PCost lazyCosts (fun _ ↦ True) k (r - lazyCosts.commit height) :=
      Or.resolve_left hinv.budget Bool.false_ne_true
    have hc2 : 2 ≤ lazyCosts.commit height := by
      show 2 ≤ 2 ^ height * 2 + 2
      omega
    have hcr := hbd.2.2.2.1
    rw [driveLazy_commit]
    show StepLe M r _ (pure ((), LazyDriver.hear
      ⟨k, sp', trees' ++ [((⟨height, word, #[]⟩ : Tree), row)], front', back', heard, false,
        false, failed'⟩ (.commit word) ())) s c
    refine stepLe_bind_piFree (buildTreeH_permCost height word) fun tree htree c₁ hc₁ ↦ ?_
    have hth := height_of_mem_support_buildTreeH height word tree htree
    have hheights : (trees ++ [(tree, row)]).map (·.1.height) =
        (trees' ++ [((⟨height, word, #[]⟩ : Tree), row)]).map (·.1.height) := by
      rw [List.map_append, List.map_append, ht]
      exact congrArg (fun h ↦ trees'.map (·.1.height) ++ [h]) hth
    refine stepLe_absorb (hinv.sz.sameF hc₁) (hinv.fresh.sameF hc₁) hinv.pending
      (by omega) _ _ fun sp₀ s₁ c₂ hsz₁ hfr₁ hlen₁ hgr₁ ↦ ?_
    refine stepLe_absorb hsz₁ hfr₁ hlen₁ (by omega) _ _
      fun sp₁ s₂ c₃ hsz₂ hfr₂ hlen₂ hgr₂ ↦ ?_
    exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, (hgr₂.trans hgr₁).trans hg, hheights⟩, rfl,
      hlen₂, hsz₂, hfr₂, Or.inr hmv.2,
      Or.inr (hbd.2.2.2.2.mono (fun _ h ↦ h) (by omega))⟩ le_rfl
  | _ => exact stepLe_stop hinv rfl rfl

omit [ZkLayoutFacts] [ZkLayoutM2] [ZkLayoutRare] in
/-- **An opening asked**: the positions named, by both drivers alike. -/
theorem stepLe_query {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb .query).run d)
      ((driveIdeal fb .query).run d') s c := by
  refine stepLe_of_ready fb .query (fun _ h ↦ nomatch h) hinv
    fun program sp sp' trees trees' front back front' back' heard failed' hinv ↦ ?_
  obtain ⟨-, -, -, -, hg, ht⟩ := hinv.agree
  dsimp only at hg ht
  cases program with
  | query i ps k =>
    cases htr : trees[i]? with
    | none =>
      rw [driveLazy_query_none _ _ i ps k sp trees front back heard htr,
        driveIdeal_query_none fb i ps k sp' trees' front' back' heard failed'
          ((getElem?_of_heights ht i).1 htr)]
      exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
        hinv.fresh, Or.inl rfl, Or.inl rfl⟩ le_rfl
    | some tr =>
      obtain ⟨tree, row⟩ := tr
      obtain ⟨⟨tree', row'⟩, htr', hh'⟩ := (getElem?_of_heights ht i).2 (tree, row) htr
      have hh'' : tree'.height = tree.height := hh'
      rw [driveLazy_query_some _ _ i ps k sp trees front back heard tree row htr,
        driveIdeal_query_some fb i ps k sp' trees' front' back' heard failed' tree' row'
          htr', hh'']
      exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
        hinv.fresh, hinv.moves, hinv.budget⟩ le_rfl
  | _ => exact stepLe_stop hinv rfl rfl

/-- **The rows of an opening sent**: the leaves programmed by the driver, the program going on
for both. -/
theorem stepLe_rows (opened : List (List K)) {M r : Nat} {d d' : LazyDriver (List E)}
    {s : RomSim} {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb (.rows opened)).run d)
      ((driveIdeal fb (.rows opened)).run d') s c := by
  obtain ⟨program, sp, trees, front, back, heard, awaiting, stopped, failed⟩ := d
  obtain ⟨program', sp', trees', front', back', heard', awaiting', stopped', failed'⟩ := d'
  obtain ⟨hp, ha, hst, hh, hg, ht⟩ := hinv.agree
  have hf := hinv.notFailed
  dsimp only at hp ha hst hh hg ht hf
  subst hp ha hst hh hf
  cases stopped with
  | true => exact stepLe_stop hinv rfl rfl
  | false =>
    cases awaiting with
    | false => cases program <;> exact stepLe_stop hinv rfl rfl
    | true =>
      cases program with
      | query i ps k =>
        have hmv : ∀ y, MovesOk (k y) := Or.resolve_left hinv.moves Bool.false_ne_true
        have hbd : lazyCosts.query ps.length ≤ r ∧ ∀ y, Calls.PCost lazyCosts (fun _ ↦ True)
            (k y) (r - lazyCosts.query ps.length) :=
          Or.resolve_left hinv.budget Bool.false_ne_true
        cases htr : trees[i]? with
        | none =>
          rw [driveLazy_rows_none fb _ opened i ps k sp trees front back heard htr,
            driveIdeal_rows_none fb opened i ps k sp' trees' front' back' heard failed'
              ((getElem?_of_heights ht i).1 htr)]
          exact stepLe_pure ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz,
            hinv.fresh, Or.inl rfl, Or.inl rfl⟩ le_rfl
        | some tr =>
          obtain ⟨tree, row⟩ := tr
          obtain ⟨⟨tree', row'⟩, htr', -⟩ := (getElem?_of_heights ht i).2 (tree, row) htr
          rw [driveLazy_rows _ _ opened i ps k sp trees front back heard tree row htr,
            driveIdeal_rows fb opened i ps k sp' trees' front' back' heard failed' tree' row'
              htr']
          refine stepLe_bind_piFree ?_ fun _ _ c₁ hc₁ ↦ stepLe_pure
            ⟨⟨rfl, rfl, rfl, rfl, hg, ht⟩, rfl, hinv.pending, hinv.sz.sameF hc₁,
              hinv.fresh.sameF hc₁, Or.inr (hmv opened),
              Or.inr ((hbd.2 opened).mono (fun _ h ↦ h) (Nat.sub_le _ _))⟩ le_rfl
          split
          · exact forM_permCost _ (fun p ↦
              Common.isWeightBound_query (spec := LSpec) permCost (.inr (.inl _))) _
          · exact cost_pure _ _
      | _ => exact stepLe_stop hinv rfl rfl

end Moves

/-! ## A proof-of-work search -/

/-- A scalar absorbed with no new call joins the queue. -/
theorem runS_absorb_silent {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Silent s sp base pend) (x : E) (tag : Nat) (c : RomCache) :
    runS (absorb lazyOps.perm sp x tag) s c =
      pure (((⟨base, pend ++ [(x, tag)], sp.ground⟩ : Sponge), s), c) := by
  rcases h with ⟨hlen, rfl, rfl⟩ | ⟨hlen, hy, rfl⟩
  · have e : absorb lazyOps.perm sp x tag =
        pure { sp with pending := sp.pending ++ [(x, tag)] } := by
      unfold absorb
      exact (ite_eq_right hlen).trans (pure_bind _ _)
    rw [e, runS_pure]
  · have e : absorb lazyOps.perm sp x tag = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, tag)] } := by
      unfold absorb
      exact ite_eq_left hlen
    rw [e, runS_bind, runS_duplex_hit sp c hy, pure_bind, runS_pure, state320Equiv.symm_apply_apply]

/-- **A nonce absorbed with no new call for its scalar** is a duplexing at its input. -/
theorem runS_absorbNonce_silent {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Silent s sp base pend) (x : E) (c : RomCache) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      runS (duplex lazyOps.perm ⟨base, pend ++ [(x, dsPowNonce)], sp.ground⟩ >>= fun sp₂ ↦
        pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge))) s c := by
  have e : absorbNonce lazyOps.perm sp x = absorb lazyOps.perm sp x dsPowNonce >>= fun sp₁ ↦
      duplex lazyOps.perm sp₁ >>= fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
        ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := rfl
  rw [e, runS_bind, runS_absorb_silent h, pure_bind]

/-- **A nonce whose input the simulator answered** is absorbed with no new call: the sponge is
on the answer, with the challenge of the answer left for the next squeeze. -/
theorem runS_absorbNonce_hit {s : RomSim} {sp : Sponge} {base : KeccakState}
    {pend : List (E × Nat)} (h : Silent s sp base pend) (x : E) (c : RomCache) {u : KeccakState}
    (hy : Common.forwardLookup s.edges
      (state320Equiv (duplexInput ⟨base, pend ++ [(x, dsPowNonce)], sp.ground⟩)) =
        some (state320Equiv u)) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s), c) := by
  rw [runS_absorbNonce_silent h, runS_bind, runS_duplex_hit _ c hy, pure_bind, runS_pure,
    state320Equiv.symm_apply_apply]

/-- **A nonce absorbed by a sponge whose queue is full**: the queue is permuted, and the nonce is
absorbed again from the states that the call leaves. -/
theorem runS_absorbNonce_full {sp : Sponge} (hfull : sp.pending.length = rateScalars) (x : E)
    (s : RomSim) (c : RomCache) :
    runS (absorbNonce lazyOps.perm sp x) s c =
      runS (duplex lazyOps.perm sp) s c >>= fun w ↦
        runS (absorbNonce lazyOps.perm sp x) w.1.2 w.2 := by
  have e : absorbNonce lazyOps.perm sp x = duplex lazyOps.perm sp >>= fun sp₀ ↦
      duplex lazyOps.perm ⟨sp₀.state, sp₀.pending ++ [(x, dsPowNonce)], sp₀.ground⟩ >>=
        fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := by
    have e1 : absorbNonce lazyOps.perm sp x = absorb lazyOps.perm sp x dsPowNonce >>= fun sp₁ ↦
        duplex lazyOps.perm sp₁ >>= fun sp₂ ↦ pure (Keccak.lane sp₂.state 3,
          ({ sp₂ with ground := some (challengeOf sp₂.state) } : Sponge)) := rfl
    have e2 : absorb lazyOps.perm sp x dsPowNonce = duplex lazyOps.perm sp >>= fun sponge ↦
        pure { sponge with pending := sponge.pending ++ [(x, dsPowNonce)] } := by
      unfold absorb
      exact ite_eq_left hfull
    rw [e1, e2, bind_assoc]
    simp only [pure_bind]
  conv_lhs => rw [e, runS_bind]
  refine bind_congr_of_forall_mem_support _ fun w hw ↦ ?_
  rw [runS_duplex, support_map] at hw
  obtain ⟨v, hv, rfl⟩ := hw
  have hq : Silent v.1.2 sp (state320Equiv.symm v.1.1) [] :=
    Or.inr ⟨hfull,
      by rw [state320Equiv.apply_symm_apply]; exact (simStep_forward_support hv).2, rfl⟩
  exact (runS_absorbNonce_silent hq x v.2).symm

/-- A step of the nonce search. -/
theorem searchM_succ (bits : Nat) (sp : Sponge) (n count : Nat) :
    LeanPcs.WhirProver.searchM lazyOps.perm bits sp n (count + 1) =
      absorbNonce lazyOps.perm sp (LeanPcs.WhirProver.nonceOf n) >>= fun r ↦
        if powOk bits r.1 then pure (some (LeanPcs.WhirProver.nonceOf n))
        else LeanPcs.WhirProver.searchM lazyOps.perm bits sp (n + 1) count := by
  rw [LeanPcs.WhirProver.searchM]

/-- **A search from a sponge whose queue is full**: the queue is permuted, and the search runs
from the states that the call leaves. -/
theorem runS_searchM_full {sp : Sponge} (hfull : sp.pending.length = rateScalars)
    (bits n count : Nat) (s : RomSim) (c : RomCache) :
    runS (LeanPcs.WhirProver.searchM lazyOps.perm bits sp n (count + 1)) s c =
      runS (duplex lazyOps.perm sp) s c >>= fun w ↦
        runS (LeanPcs.WhirProver.searchM lazyOps.perm bits sp n (count + 1)) w.1.2 w.2 := by
  simp only [searchM_succ, runS_bind]
  rw [runS_absorbNonce_full hfull, bind_assoc]

/-- **A nonce search against a uniform challenge.** From states of size `M` at which a nonce is
absorbed with no new call for its scalar (`Silent`) and the inputs of the `count` nonces from `n`
are new and answered by `F`: if what follows a found nonce `m`, from states of size at most `T`
in which the simulator answers its input by `u`, has probability at most that of `Gi` at the
challenge of `u`, plus `ε`, then the search and what follows have probability at most that of
`Gi` at a uniform challenge, plus `ε`, `callErr T` a nonce, and the probability that every nonce
fails. -/
theorem search_le (bits : Nat) (hbits : bits ≤ 64) (sp : Sponge) (base : KeccakState)
    (pend : List (E × Nat)) (hpend : pend.length < rateScalars)
    (Kr : Option E → RomSim → RomCache → ProbComp Prop) (Gi : E → ProbComp Prop) (ε : ℝ≥0∞)
    (T : Nat) :
    ∀ (count n M : Nat) (s : RomSim) (c : RomCache), n + count ≤ 2 ^ 64 → M + count ≤ T →
      Sz M s c → Silent s sp base pend →
      (∀ m, n ≤ m → m < n + count → FreshF s c (nonceIn base pend sp.ground m)) →
      (∀ (m : Nat) (u : KeccakState) (s' : RomSim) (c' : RomCache), n ≤ m → m < n + count →
        Sz T s' c' → Silent s' sp base pend →
        Common.forwardLookup s'.edges (nonceIn base pend sp.ground m) = some (state320Equiv u) →
        FreshAll s' c' u →
        Pr{let b ← Kr (some (LeanPcs.WhirProver.nonceOf m)) s' c'}[b] ≤
          Pr{let b ← Gi (challengeOf u)}[b] + ε) →
      Pr{let b ← runS (LeanPcs.WhirProver.searchM lazyOps.perm bits sp n count) s c >>=
          fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤
        Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + count * callErr T + Rom.missProb bits ^ count := by
  intro count
  induction count with
  | zero =>
    intro n M s c _ _ _ _ _ _
    have e : LeanPcs.WhirProver.searchM lazyOps.perm bits sp n 0 = pure none := rfl
    rw [e, runS_pure, pure_bind, pow_zero]
    exact (prEvent_le_one _).trans le_add_self
  | succ count ih =>
    intro n M s c hn hM hs hq hfr hpass
    have hx : FreshF s c (state320Equiv (duplexInput
        ⟨base, pend ++ [(LeanPcs.WhirProver.nonceOf n, dsPowNonce)], sp.ground⟩)) :=
      hfr n le_rfl (by omega)
    rw [searchM_succ, runS_bind, runS_absorbNonce_silent hq, runS_bind]
    simp only [bind_assoc, runS_pure, pure_bind]
    refine (duplex_le hs hx
      (fun sp₂ s' c' ↦ runS (if powOk bits (Keccak.lane sp₂.state 3) = true then
          pure (some (LeanPcs.WhirProver.nonceOf n))
        else LeanPcs.WhirProver.searchM lazyOps.perm bits sp (n + 1) count) s' c' >>=
          fun w ↦ Kr w.1.1 w.1.2 w.2)
      (fun u ↦ if powOk bits (Keccak.lane u 3) = true then Pr{let b ← Gi (challengeOf u)}[b]
        else Pr{let b ← ($ᵗ E) >>= Gi}[b] +
          (count * callErr T + Rom.missProb bits ^ count)) ε
      fun u s' c' hpost ↦ ?_).trans ?_
    · dsimp only
      by_cases hp : powOk bits (Keccak.lane u 3) = true
      · simp only [hp, ↓reduceIte]
        rw [runS_pure, pure_bind]
        exact hpass n u s' c' le_rfl (by omega) (hpost.sz.mono (by omega)) (hq.ext hpost.ext)
          hpost.held hpost.freshAll'
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        refine (ih (n + 1) (M + 1) s' c' (by omega) (by omega) hpost.sz (hq.ext hpost.ext)
          (fun m hm hm' ↦ ?_)
          (fun m u' s'' c'' hm hm' ↦ hpass m u' s'' c'' (by omega) (by omega))).trans
          (le_of_eq (by ring))
        refine hpost.kept _ (fun e ↦ ?_) (nonceIn_cap _ _ _ _ _) (hfr m (by omega) (by omega))
        have := nonceIn_inj hpend (by omega) (by omega) e
        omega
    · have havg := avg_pass_miss bits hbits (fun ch ↦ Pr{let b ← Gi ch}[b])
        (Pr{let b ← ($ᵗ E) >>= Gi}[b] + (count * callErr T + Rom.missProb bits ^ count))
      rw [← prEvent_uniform_bind Gi] at havg
      refine (add_le_add (add_le_add (le_of_eq havg) le_rfl)
        (callErr_mono (by omega : M ≤ T))).trans ?_
      rw [pow_succ']
      exact search_arith _ _ _ _ _ _ (missProb_add bits) (missProb_le_one bits) count

/-- **A proof-of-work search of a sponge whose next inputs are new, against a uniform
challenge.** From states of size `M`: if what follows a found nonce, from states of size at most
`M + 1 + fuel` in which the nonce is absorbed again with no new call and leaves the sponge on a
state `u` with new next inputs, has probability at most that of `Gi` at the challenge of `u`,
plus `ε`, then the search and what follows have probability at most that of `Gi` at a uniform
challenge, plus `ε`, the calls of the search, and the probability that every nonce fails. -/
theorem grind_le (bits : Nat) (hbits : bits ≤ 64) (fuel : Nat) (hfuel1 : 1 ≤ fuel)
    (hfuel : fuel ≤ 2 ^ 64) {M : Nat} {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c)
    (hfr : SpFresh s c sp) (hlen : sp.pending.length ≤ rateScalars)
    (Kr : Option E → RomSim → RomCache → ProbComp Prop) (Gi : E → ProbComp Prop) (ε : ℝ≥0∞)
    (hpass : ∀ (x : E) (u : KeccakState) (s' : RomSim) (c' : RomCache),
      Sz (M + 1 + fuel) s' c' → FreshAll s' c' u →
      runS (absorbNonce lazyOps.perm sp x) s' c' =
        pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s'), c') →
      Pr{let b ← Kr (some x) s' c'}[b] ≤ Pr{let b ← Gi (challengeOf u)}[b] + ε) :
    Pr{let b ← runS (LeanPcs.WhirProver.findNonceBelow lazyOps.perm bits sp fuel) s c >>=
        fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤
      Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + fuel * callErr (M + 1 + fuel) +
        Rom.missProb bits ^ fuel + callErr M := by
  show Pr{let b ← runS (LeanPcs.WhirProver.searchM lazyOps.perm bits sp 0 fuel) s c >>=
    fun w ↦ Kr w.1.1 w.1.2 w.2}[b] ≤ _
  by_cases hfull : sp.pending.length = rateScalars
  · obtain ⟨f', rfl⟩ : ∃ f', fuel = f' + 1 := ⟨fuel - 1, by omega⟩
    rw [runS_searchM_full hfull, bind_assoc]
    refine (duplex_le hs hfr.freshF_duplexInput
      (fun _ s' c' ↦ runS (LeanPcs.WhirProver.searchM lazyOps.perm bits sp 0 (f' + 1)) s' c' >>=
        fun w ↦ Kr w.1.1 w.1.2 w.2) (fun _ ↦ 0)
      (Pr{let b ← ($ᵗ E) >>= Gi}[b] + ε + ((f' + 1 : ℕ) : ℝ≥0∞) * callErr (M + 1 + (f' + 1)) +
        Rom.missProb bits ^ (f' + 1)) fun u s' c' hpost ↦ ?_).trans ?_
    · rw [zero_add]
      exact search_le bits hbits sp u [] (Nat.le_of_ble_eq_true rfl) Kr Gi ε (M + 1 + (f' + 1))
        (f' + 1) 0 (M + 1) s' c' (by omega) (by omega) hpost.sz
        (Or.inr ⟨hfull, hpost.held, rfl⟩)
        (fun m _ _ ↦ SpFresh.freshF_duplexInput
          (sp := ⟨u, [] ++ [(LeanPcs.WhirProver.nonceOf m, dsPowNonce)], sp.ground⟩)
          fun y hy _ ↦ hpost.freshAll' y hy)
        fun m u' s'' c'' _ _ hsz hq hl hfa ↦
          hpass _ u' s'' c'' hsz hfa (runS_absorbNonce_hit hq _ c'' hl)
    · rw [Finset.sum_const_zero, ENNReal.zero_div, zero_add]
  · have hlt : sp.pending.length < rateScalars := lt_of_le_of_ne hlen hfull
    exact (search_le bits hbits sp sp.state sp.pending hlt Kr Gi ε (M + 1 + fuel) fuel 0 M s c
      (by omega) (by omega) hs (Or.inl ⟨hfull, rfl, rfl⟩)
      (fun m _ _ ↦ (hfr.append (LeanPcs.WhirProver.nonceOf m, dsPowNonce)).freshF_duplexInput)
      fun m u' s'' c'' _ _ hsz hq hl hfa ↦
        hpass _ u' s'' c'' hsz hfa (runS_absorbNonce_hit hq _ c'' hl)).trans le_self_add

/-- **A proof-of-work search, then a computation, against a uniform challenge**: from a found
nonce, absorbed again with no new call to a state `u`, the computation against the ideal one at
the challenge of `u`. A search that finds no nonce is paid by the error. -/
theorem stepLe_search {α : Type} (bits : Nat) (hb : bits ≤ Spec.Whir.queryGrindingBits) {M r : Nat}
    {s : RomSim} {c : RomCache} {sp : Sponge} (hs : Sz M s c) (hfr : SpFresh s c sp)
    (hlen : sp.pending.length ≤ rateScalars) (hr : 2 * grindTries + 2 ≤ r)
    {f : Option E → OracleComp LSpec (α × LazyDriver (List E))}
    {Y : E → ProbComp (α × LazyDriver (List E))}
    (h : ∀ (x : E) (u : KeccakState) (s' : RomSim) (c' : RomCache),
      Sz (M + 1 + grindTries) s' c' → FreshAll s' c' u →
      runS (absorbNonce lazyOps.perm sp x) s' c' =
        pure (((Keccak.lane u 3, (⟨u, [], some (challengeOf u)⟩ : Sponge)), s'), c') →
      StepLe (M + 1 + grindTries) (r - (2 * grindTries + 2)) (f (some x)) (Y (challengeOf u))
        s' c') :
    StepLe M r (LeanPcs.WhirProver.findNonceBelow lazyOps.perm bits sp grindTries >>= f)
      (($ᵗ E) >>= Y) s c := by
  intro F G hFG
  rw [runS_bind, bind_assoc, bind_assoc]
  refine (grind_le bits (hb.trans (by decide)) grindTries (by norm_num [grindTries])
    (by norm_num [grindTries]) hs hfr hlen
    (fun o s' c' ↦ runS (f o) s' c' >>= fun w ↦ F w.1.1 w.1.2 w.2) (fun ch ↦ Y ch >>= G)
    (herr (M + 1 + grindTries) (r - (2 * grindTries + 2)))
    fun x u s' c' hsz hfa hrun ↦ h x u s' c' hsz hfa hrun F G hFG).trans ?_
  rw [add_assoc, add_assoc, add_assoc]
  exact add_le_add le_rfl (herr_grind hb hr)

/-! ## The script -/

section Script

variable (fb : History → Nat × List Nat)

/-- **A proof of work asked**: a nonce searched by the driver, a challenge drawn and left by the
ideal driver. -/
theorem stepLe_grind {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim} {c : RomCache}
    (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb .grind).run d)
      ((driveIdeal fb .grind).run d') s c := by
  refine stepLe_of_ready fb .grind (fun _ h ↦ nomatch h) hinv
    fun program sp sp' trees trees' front back front' back' heard failed' hinv ↦ ?_
  obtain ⟨state', pending', ground'⟩ := sp'
  obtain ⟨-, -, -, -, hg, ht⟩ := hinv.agree
  dsimp only at hg ht
  cases program with
  | grind bits k =>
    obtain ⟨hb17, -, hmk⟩ := Or.resolve_left hinv.moves Bool.false_ne_true
    have hbd : 2 * grindTries + 2 ≤ r ∧
        Calls.PCost lazyCosts (fun _ ↦ True) k (r - (2 * grindTries + 2)) :=
      Or.resolve_left hinv.budget Bool.false_ne_true
    rw [driveLazy_grind]
    show StepLe M r _ (($ᵗ E) >>= fun ch ↦ pure ((), LazyDriver.hear
      ⟨k, ⟨state', pending', some ch⟩, trees', front', back', heard, false, false, failed'⟩
      .grind ())) s c
    refine stepLe_search bits hb17 hinv.sz hinv.fresh hinv.pending hbd.1
      fun x u s' c' hsz hfa hrun ↦ ?_
    exact stepLe_bind_of_run hrun (stepLe_pure
      ⟨⟨rfl, rfl, rfl, rfl, rfl, ht⟩, rfl, Nat.zero_le _, hsz, hfa, Or.inr hmk,
        Or.inr hbd.2⟩ le_rfl)
  | _ => exact stepLe_stop hinv rfl rfl

/-- **A move of the script**, by the driver in the oracles against the ideal driver. -/
theorem stepLe_move (q : Move Word) {M r : Nat} {d d' : LazyDriver (List E)} {s : RomSim}
    {c : RomCache} (hinv : HInv M r d d' s c) :
    StepLe M r ((driveLazy lazyOps grindTries fb q).run d) ((driveIdeal fb q).run d') s c := by
  cases q with
  | send x => exact stepLe_send fb x hinv
  | sample => exact stepLe_sample fb hinv
  | grind => exact stepLe_grind fb hinv
  | commit word => exact stepLe_commit fb word hinv
  | query => exact stepLe_query fb hinv
  | rows opened => exact stepLe_rows fb opened hinv

end Script

/-- **The driver against the ideal driver, on any script**, from states of the comparison
(`HInv`): an event of the history of the script's moves, or a failed proof of work, is at most
as likely in the driver's run in the oracles as the event in the ideal driver's run, plus the
error of the states. -/
theorem driver_le : ∀ (c : Rpm.Free (Move Word) Move.Answer Unit) (M r : Nat)
    (d d' : LazyDriver (List E)) (s : RomSim) (cch : RomCache) (Ev : History → Prop),
    HInv M r d d' s cch →
    Pr{let w ← runS ((c.interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run d) s cch}[
        Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← (c.interp (driveIdeal fun _ ↦ (0, []))).run d'}[Ev w.2.heard] + herr M r := by
  intro c
  induction c with
  | pure a =>
    intro M r d d' s cch Ev hinv
    rw [Rpm.Free.interp_pure, StateT.run_pure, runS_pure, Rpm.Free.interp_pure, StateT.run_pure,
      map_pure, map_pure]
    refine le_add_right (le_of_eq (congrArg (fun p : Prop ↦ prEvent (pure p : ProbComp Prop))
      (propext ?_)))
    show (Ev d.heard ∨ d.failed = true) ↔ Ev d'.heard
    rw [hinv.notFailed, hinv.agree.2.2.2.1]
    simp
  | query q k ih =>
    intro M r d d' s cch Ev hinv
    rw [Rpm.Free.interp_query, StateT.run_bind, runS_bind, map_bind, Rpm.Free.interp_query,
      StateT.run_bind, map_bind]
    exact stepLe_move (fun _ ↦ (0, [])) q hinv
      (fun x s' c' ↦ (fun w ↦ Ev w.1.1.2.heard ∨ w.1.1.2.failed = true) <$>
        runS (((k x.1).interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run x.2) s' c')
      (fun z ↦ (fun w ↦ Ev w.2.heard) <$> ((k z.1).interp (driveIdeal fun _ ↦ (0, []))).run z.2)
      fun a d₁ d₁' s' c' M' r' h ↦ ih a M' r' d₁ d₁' s' c' Ev h

/-- **The driver against the ideal driver, on any script** (`DriverLeIdeal`), for a driver whose
sponge holds at most `rateScalars` waiting scalars. The bound on the waiting scalars is needed:
a scalar absorbed by a longer queue is in no lane of the duplex input, so every nonce of a search
would ask `π` at one input, and the search would fail as its first nonce does. -/
theorem driverLeIdeal : DriverLeIdeal :=
  fun N b c d d' s cch Ev hag hf hp hs hfr hm hb ↦
    driver_le c N b d d' s cch Ev ⟨hag, hf, hp, sz_of_sized3 hs, hfr, hm, hb⟩

/-! ## The opening -/

/-- **The opening's program keeps the verifier's moves and budget**: on an admitted layout, the
verification on the zero-knowledge ladder, ended at the first fold challenge of level `0` in `K`,
grinds within `queryGrindingBits` and costs at most a sample and the levels' costs; the ladder is
crude (`Calls.Crude`). -/
theorem opening_moves_cost {n logInvRate : Nat} (hvalid : ZkLayout.Valid n logInvRate)
    {first : Level} {rest' : List Level} (hl : ladder (n + 2) logInvRate = some (first :: rest'))
    (pt : List E) (v : E) (z : List E) (o : E) :
    LeanPcs.Protocol.EndToEnd.Sound.Moves (· ≤ Spec.Whir.queryGrindingBits) True (fun _ ↦ True)
        (fun _ ↦ False)
        (stopInK 1 Spec.Whir.initialFold (verifyWhir (first :: rest') (n + 2) pt v z o)) ∧
      Calls.PCost lazyCosts (fun _ ↦ True)
        (stopInK 1 Spec.Whir.initialFold (verifyWhir (first :: rest') (n + 2) pt v z o))
        (lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts) ∧
      Calls.Crude (first :: rest') := by
  have hq : ∀ level ∈ first :: rest',
      level.whir.queries ≠ 0 ∧ level.foldGrindingBits ≤ Spec.Whir.queryGrindingBits := by
    obtain ⟨f2, r2, hl2, -, -, -, hq2⟩ := LeanPcs.Complete.exists_ladder hvalid.zk.1
    have e : some (first :: rest') = some (f2 :: r2) := hl.symm.trans hl2
    injection e with e
    rw [e]
    exact hq2
  have hcr : Calls.Crude (first :: rest') := by
    obtain ⟨f3, r3, hl3, hcr3⟩ := Calls.ladder_crude hvalid.zk.1
    have e : some (first :: rest') = some (f3 :: r3) := hl.symm.trans hl3
    injection e with e
    rw [e]
    exact hcr3
  have hn : n + 2 ≤ 32 := by
    have := hvalid.zk.1.2.1
    unfold LeanPcs.maxVariables at this
    exact this
  refine ⟨moves_stopInK _ 1 Spec.Whir.initialFold
    (LeanPcs.Complete.moves_verifyWhir (B := Spec.Whir.queryGrindingBits) le_rfl
      (first :: rest') hq (n + 2) pt v z o), Calls.pCost_stopInK _ 1 Spec.Whir.initialFold _ ?_, hcr⟩
  refine Calls.verifyWhir_cost (c := lazyCosts) ?_ (fun _ _ _ ↦ le_rfl) le_rfl
    (first :: rest') _ _ _ _ _ hn (fun l hm ↦ ⟨(hcr.2 l hm).1, (hcr.2 l hm).2.1⟩)
    (fun l hm ↦ ?_)
  · intro a b hab
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by norm_num) hab)) 2
  · have := (hcr.2 l (List.mem_of_mem_tail hm)).2.2
    show _ ≤ 54
    omega

/-- **The opening's driver after its batching challenge**: the stopped verification samples it and
then reads a scalar, and the driver holds the planted tree, the challenge in its history, and that
read next. -/
theorem sampledDriver_openDriver_read {choice : EnvChoice} {first : Level} {rest' : List Level}
    (hl' : zkLevels choice.n choice.logInvRate = first :: rest')
    (hfold : first.whir.fold = Spec.Whir.initialFold) (levels : Array (Array Digest320))
    (commitment : Commitment) (p : Vector E choice.n) (v : E) (z : List E)
    (seed state : KeccakState) (ε : E) :
    ∃ (kV k' : E → VerifierProgram (List E)),
      stopInK 1 Spec.Whir.initialFold (verifyWhir (first :: rest') (choice.n + 2)
        (ZkLayout.point p).toList v z commitment.oodValue) = .sample kV ∧ kV ε = .read k' ∧
      sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed) ε
          state =
        ⟨.read k', ⟨state, [], none⟩,
          [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
            (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
          [], [], [⟨.sample, ε⟩], false, false, false⟩ := by
  unfold openDriver
  rw [hl']
  obtain ⟨⟨fold, rate, queries⟩, bits⟩ := first
  obtain rfl : fold = Spec.Whir.initialFold := hfold
  exact ⟨_, _, rfl, rfl, rfl⟩

/-- **The opening's run against the ideal driver's**: the program, ended at the first fold
challenge of level `0` in `K`, keeps its moves and its budget. -/
theorem opening_le_idealDriver {choice : EnvChoice}
    (hvalid : ZkLayout.Valid choice.n choice.logInvRate) {N : Nat} (s : RomSim) (cch : RomCache)
    (levels : Array (Array Digest320)) (commitment : Commitment) (p : Vector E choice.n) (v : E)
    (z : List E) (seed state : KeccakState) (ε : E) (table : Vector K (2 ^ (choice.n + 2)))
    (rest : E → Rpm.Free (Move Word) Move.Answer Unit)
    (hrest : tableMoves (zkLevels choice.n choice.logInvRate) (choice.n + 2)
      choice.logInvRate (ZkLayout.point p).toList z table = .query .sample rest)
    (hs : Sized3 N s cch)
    (hfresh : FreshStartAt s cch state
      ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0))
    (Ev : History → Prop) :
    Pr{let w ← runS (((rest ε).interp (driveLazy lazyOps grindTries fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed)
            ε state)) s cch}[Ev w.1.1.2.heard ∨ w.1.1.2.failed = true] ≤
      Pr{let w ← ((rest ε).interp (driveIdeal fun _ ↦ (0, []))).run
          (sampledDriver (openDriver choice.n choice.logInvRate levels commitment p v z seed)
            ε state)}[Ev w.2.heard] +
        ENNReal.ofReal (openErr N) + ENNReal.ofReal grindError := by
  obtain ⟨first, rest', hl, hfold, -⟩ := ladder_zkValid hvalid.zk
  have hl' : zkLevels choice.n choice.logInvRate = first :: rest' := by
    simp only [zkLevels, hl, Option.getD_some]
  obtain ⟨hM, hC, hcr⟩ := opening_moves_cost hvalid hl (ZkLayout.point p).toList v z
    commitment.oodValue
  -- the script and the program after the batching challenge: a scalar sent, a scalar read
  obtain ⟨k, hk⟩ := tableMoves_eq_sample_send (logInvRate := choice.logInvRate) first rest'
    hfold (ZkLayout.point p).toList z table
  rw [hl', hk] at hrest
  injection hrest with _ hrest'
  obtain ⟨kV, k', hV, hR, hshape⟩ := sampledDriver_openDriver_read hl' hfold levels commitment p v z
    seed state ε
  rw [hV] at hM hC
  have hM2 : LeanPcs.Protocol.EndToEnd.Sound.Moves (· ≤ Spec.Whir.queryGrindingBits) True
      (fun _ ↦ True) (fun _ ↦ False) (kV ε) := hM ε
  have hC2 := hC.2 ε
  rw [hR] at hM2 hC2
  have hM3 := hM2 ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0)
  have hC3 := hC2.2 ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0)
  have hbudget : lazyCosts.sample + (first :: rest').length * Calls.levelCost lazyCosts -
      lazyCosts.sample - lazyCosts.read ≤ 2 ^ 81 := by
    have h7 := Nat.mul_le_mul_right (Calls.levelCost lazyCosts) hcr.1
    have hb := lazyProve_budget
    omega
  -- the first move of the two drivers, and the comparison from the state after it
  rw [← hrest', hshape]
  beta_reduce
  rw [interp_send_run, driveLazy_send_first, pure_bind, interp_send_run, driveIdeal_send_first,
    pure_bind]
  have h := driverLeIdeal N (2 ^ 81) (k ε ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0),
      ⟨state, [((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0, dsObserve)],
        none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [] ++ ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0).toBytes, [],
      [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0)) ())
    (LazyDriver.hear ⟨k' ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0),
      ⟨state, [], none⟩,
      [(⟨zkHeight choice.n choice.logInvRate, fun _ ↦ [], levels⟩,
        (⟨choice.n + 2, choice.logInvRate⟩ : Shape).lanes)],
      [], [], [⟨.sample, ε⟩], false, false, false⟩
      (.send ((prodRound (level0Fold ε (ZkLayout.point p).toList z table [])).headD 0)) ())
    s cch Ev ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (Nat.le_of_ble_eq_true rfl) hs hfresh
    (Or.inr hM3)
    (Or.inr (hC3.mono (fun _ h ↦ h) hbudget))
  refine h.trans ?_
  rw [add_assoc]
  refine add_le_add (le_of_eq rfl) ?_
  rw [← ENNReal.ofReal_add (by unfold openErr; positivity) (by unfold grindError; positivity)]
  exact ENNReal.ofReal_le_ofReal (hybridErr_le N)

end LeanPcs.Zk.Masked

end
