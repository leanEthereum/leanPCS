module

public import PcsUse.Zk.WithHash
public import LeanPcs.Zk.Stop.Defs
public import PcsUse.Zk.Step.MerkleWalk
public import LeanPcs.Protocol.Compile.SpecRules.Grind
public import LeanPcs.Protocol.EndToEnd.Sound.Moves
public import LeanPcs.Zk.Stop.Program
public import PcsUse.Zk.Step.LazyOracle
public import LeanPcs.OpenPruned
public import LeanPcs.Complete.Coupling
public import LeanPcs.Complete.Moves
public import LeanPcs.ToMathlib.List
public import LeanPcs.Protocol.KeccakHash
public import LeanPcs.Zk.Step.LazyWalk
public import PcsUse.Zk.Calls
public import PcsUse.Zk.Hybrids
public import LeanPcs.Zk.Shapes
public import LeanPcs.Common.RandomPermutationEager
public import LeanPcs.Zk.Stop.Real

/-!
# The real world with the stopped opening

Adapted from leanVM `3f48028f`, `formal/Proofs/lean_vm/LeanPcs/Pcs/Zk/Stop/Real.lean` (vendored in
`formal/Proofs/lean_vm`): leanPCS's zero-knowledge layout replaced by any `ZkLayout`. The declarations that the
layout does not change are the vendored ones (`LeanPcs.Zk`), which this module imports.

The honest prover of the layout, with the opening stopped at the first fold challenge of level
`0` in `K` (`zkProveStopH`), gives the proof the honest prover gives, for every tree hash and
every permutation fixed from the start (`zkProveH_eq_stop`): where a fold challenge is in `K`
both give none.

* `runFromH_stop_cases`: the prover's run on the stopped program and script is the run on the
  program and script, or its bytes start every proof of that run and the verifier's run of the
  stopped program rejects whatever follows them.
* `runH_stopInK_of_tracks`: where the verifier's run of a program returns a value whose reported
  challenges (`Tracks`) are outside `K`, its run of the stopped program returns the same.
* `zkProveH_eq_stop`: the honest prover's proof with the opening stopped is its proof.
-/

@[expose] public section

-- Would need more than three `omit … in` (unused: `[ZkLayout]`, `[ZkLayoutFacts]`).
set_option linter.unusedSectionVars false
-- The layout is an instance of the whole development, `[ZkLayout]`, with no parameter.
set_option linter.concreteInstances false

namespace LeanPcs.Zk.Masked

variable [ZkLayout] [ZkLayoutFacts]

open LeanPcs Spec.Field LeanPcs.Semantics LeanPcs.Protocol LeanPcs.Protocol.KeccakHash
open LeanPcs.Protocol.Compile LeanPcs.Protocol.Verifier
open LeanPcs.WhirProver (Script)
open LeanPcs.Prover
open OracleComp OracleSpec
open scoped ENNReal

/-! ## For every permutation, the same proof -/

section Fixed

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState)

/-! ### The stopped script's moves -/

section ScriptMoves

variable {B : Type} [Inhabited B]

end ScriptMoves

/-! ### The runs, one step at a time -/

section Steps

variable (H : Bytes → Id Digest320) (π : KeccakState → Id KeccakState) (fuel : ℕ) {A B : Type}

end Steps

/-- **`runFromH_stop_cases` at a program**: the prover's run on the stopped program and script is
its run on the program and script, or returns bytes that start every proof of that run, after
which the stopped program's run rejects. -/
def StopCases (fuel : ℕ) {A : Type} (B : Type) [Inhabited B] (P : VerifierProgram A) : Prop :=
  ∀ (s n : ℕ) (S : Option (Script B)) (sp : Sponge) (cs : List (Tree × ℕ)),
    StopDich (runFromH (M := Id) H π fuel (stopInK s n P) (S.map (stopScript s n)) sp cs)
      (runFromH (M := Id) H π fuel P S sp cs) fun front ↦
        ∀ (back : Bytes) (roots : List (Digest320 × ℕ × ℕ × ℕ)),
          runH (M := Id) H π (stopInK s n P) ⟨sp, front ++ back, roots⟩ = none

omit [ZkLayoutFacts] in
/-- A read: the scalar sent, absorbed by both runs, then the program after it. -/
theorem stopCases_read (fuel : ℕ) {A B : Type} [Inhabited B] {k : E → VerifierProgram A}
    (ih : ∀ x, StopCases H π fuel B (k x)) : StopCases H π fuel B (.read k) := by
  intro s n S sp cs
  show StopDich _ _ _
  have h := ih (Script.msgOf S) s n (Script.afterSend S)
    (absorb π sp (Script.msgOf S) dsObserve) cs
  simp only [stopInK, runFromH_read_eq, msgOf_map_stopScript, afterSend_map_stopScript]
  refine StopDich.prepend _ h fun front hf back roots ↦ ?_
  rw [List.append_assoc]
  rcases hg : sp.ground with _ | g
  · simp only [runH, takeScalar_toBytes_append, hg]
    exact hf back roots
  · simp only [runH, takeScalar_toBytes_append, hg]
    rfl

omit [ZkLayoutFacts] in
/-- A sample: a challenge in `K` that the stopped program checks ends it; otherwise the program
after it. -/
theorem stopCases_sample (fuel : ℕ) {A B : Type} [Inhabited B] {k : E → VerifierProgram A}
    (ih : ∀ c, StopCases H π fuel B (k c)) : StopCases H π fuel B (.sample k) := by
  intro s n S sp cs
  show StopDich _ _ _
  rcases s with _ | s
  · rcases n with _ | n
    · exact Or.inl (by rw [stopInK_zero, show Option.map (stopScript 0 0) S = S by
        cases S <;> simp [stopScript_zero]])
    · by_cases hc : inK (squeeze π sp).1 = true
      · refine Or.inr ⟨[], ?_, fun proof _ ↦ ⟨proof, rfl⟩, fun back roots ↦ ?_⟩
        · simp only [stopInK, runFromH_sample_eq, hc, ↓reduceIte]
          rfl
        · simp only [stopInK, runH_sample_eq, hc, ↓reduceIte]
          rfl
      · have hc' : inK (squeeze π sp).1 = false := by simpa using hc
        have h := ih (squeeze π sp).1 0 n (Script.afterSample (squeeze π sp).1 S)
          (squeeze π sp).2 cs
        simp only [stopInK, runFromH_sample_eq, hc', afterSample_map_stopScript_zero n _ hc',
          Bool.false_eq_true, ↓reduceIte]
        refine StopDich.mono h fun front hf back roots ↦ ?_
        simp only [runH_sample_eq, hc']
        exact hf back roots
  · have h := ih (squeeze π sp).1 s n (Script.afterSample (squeeze π sp).1 S) (squeeze π sp).2 cs
    simp only [stopInK, runFromH_sample_eq, afterSample_map_stopScript_succ]
    refine StopDich.mono h fun front hf back roots ↦ ?_
    simp only [runH_sample_eq]
    exact hf back roots

omit [ZkLayoutFacts] in
/-- A proof of work: a nonce found is sent and checked by both runs, then the program after it. -/
theorem stopCases_grind (fuel : ℕ) {A B : Type} [Inhabited B] {bits : ℕ} {k : VerifierProgram A}
    (ih : StopCases H π fuel B k) : StopCases H π fuel B (.grind bits k) := by
  intro s n S sp cs
  show StopDich _ _ _
  simp only [stopInK, runFromH_grind_eq]
  rcases hn : LeanPcs.WhirProver.findNonceBelow π bits sp fuel with _ | nonce
  · exact Or.inl rfl
  · simp only [afterGrind_map_stopScript]
    refine StopDich.prepend _ (ih s n (Script.afterGrind S) (absorbNonce π sp nonce).2 cs)
      fun front hf back roots ↦ ?_
    rw [List.append_assoc]
    rcases hg : sp.ground with _ | g
    · simp only [runH, takeScalar_toBytes_append, hg]
      by_cases hp : powOk bits (absorbNonce π sp nonce).1 = true
      · simp only [bind, hp, ↓reduceIte]
        exact hf back roots
      · simp only [bind, hp]
        rfl
    · simp only [runH, takeScalar_toBytes_append, hg]
      rfl

omit [ZkLayoutFacts] in
/-- A commitment: the root sent and absorbed by both runs, then the program after it. -/
theorem stopCases_commit (fuel : ℕ) {A B : Type} [Inhabited B] {ht w r : ℕ} {k : VerifierProgram A}
    (ih : StopCases H π fuel B k) : StopCases H π fuel B (.commit ht w r k) := by
  intro s n S sp cs
  show StopDich _ _ _
  simp only [stopInK, runFromH_commit_eq, afterCommit_map_stopScript, wordOf_map_stopScript]
  refine StopDich.prepend _ (ih s n (Script.afterCommit S) _ _) fun front hf back roots ↦ ?_
  rw [List.append_assoc]
  rcases hg : sp.ground with _ | g
  · simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg]
    exact hf back _
  · simp only [runH, LeanPcs.Complete.takeRoot_rootScalars, hg]
    rfl

/-- **`runH_stopInK_of_tracks` at a program**: if the program reports its challenges in its values
(`Tracks`) after `cs` and its run from `st` returns `a`, some challenges `cs'` after `cs` are
reported with `a`, and if those the stopped program checks are outside `K` its run returns the
same. -/
def StopTracks {A : Type} (p : ℕ → Prop) (Q : List E → A → Prop) (P : VerifierProgram A) : Prop :=
  ∀ (s n : ℕ) (cs : List E) (st : PcsState) (a : A) (st' : PcsState),
    Tracks p Q cs P → runH (M := Id) H π P st = some (a, st') →
    ∃ cs', Q (cs ++ cs') a ∧ ((∀ x ∈ (cs'.drop s).take n, inK x = false) →
      runH (M := Id) H π (stopInK s n P) st = some (a, st'))

/-- A read: the scalar taken, then the program after it. -/
theorem stopTracks_read {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    {k : E → VerifierProgram A}
    (ih : ∀ x, StopTracks H π p Q (k x)) : StopTracks H π p Q (.read k) := by
  intro s n cs st a' st' hT hr
  rcases htk : takeScalar st.proof with _ | ⟨x, rest⟩
  · simp [runH, htk] at hr
  rcases hg : st.sponge.ground with _ | g
  swap
  · simp [runH, htk, hg] at hr
  simp only [runH, htk, hg] at hr
  obtain ⟨cs', hQ, himp⟩ := ih x s n cs _ a' st' (hT x) hr
  refine ⟨cs', hQ, fun hall ↦ ?_⟩
  simp only [stopInK, runH, htk, hg]
  exact himp hall

/-- A sample: the challenge reported first; the stopped program checks it if it is among the first
`n` after `s`. -/
theorem stopTracks_sample {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    {k : E → VerifierProgram A}
    (ih : ∀ c, StopTracks H π p Q (k c)) : StopTracks H π p Q (.sample k) := by
  intro s n cs st a' st' hT hr0
  have hr : runH (M := Id) H π (k (squeeze π st.sponge).1)
      { st with sponge := (squeeze π st.sponge).2 } = some (a', st') := hr0
  rcases s with _ | s
  · rcases n with _ | n
    · obtain ⟨cs', hQ, -⟩ := ih (squeeze π st.sponge).1 0 0 (cs ++ [(squeeze π st.sponge).1])
        _ a' st' (hT _) hr
      exact ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun _ ↦ hr0⟩
    · obtain ⟨cs', hQ, himp⟩ := ih (squeeze π st.sponge).1 0 n
        (cs ++ [(squeeze π st.sponge).1]) _ a' st' (hT _) hr
      refine ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun hall ↦ ?_⟩
      have hc : inK (squeeze π st.sponge).1 = false := hall _ (by simp)
      simp only [stopInK, runH_sample_eq, hc]
      exact himp (fun x hx ↦ hall x (by simpa using Or.inr hx))
  · obtain ⟨cs', hQ, himp⟩ := ih (squeeze π st.sponge).1 s n (cs ++ [(squeeze π st.sponge).1])
      _ a' st' (hT _) hr
    refine ⟨(squeeze π st.sponge).1 :: cs', by simpa using hQ, fun hall ↦ ?_⟩
    simp only [stopInK, runH_sample_eq]
    exact himp (by simpa using hall)

/-- A proof of work: the nonce taken and checked, then the program after it. -/
theorem stopTracks_grind {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    {bits : ℕ} {k : VerifierProgram A}
    (ih : StopTracks H π p Q k) : StopTracks H π p Q (.grind bits k) := by
  intro s n cs st a' st' hT hr
  rcases htk : takeScalar st.proof with _ | ⟨x, rest⟩
  · simp [runH, htk] at hr
  rcases hg : st.sponge.ground with _ | g
  swap
  · simp [runH, htk, hg] at hr
  simp only [runH, htk, hg] at hr
  by_cases hp : powOk bits (absorbNonce π st.sponge x).1 = true
  · simp only [bind, hp, ↓reduceIte] at hr
    obtain ⟨cs', hQ, himp⟩ := ih s n cs _ a' st' hT hr
    refine ⟨cs', hQ, fun hall ↦ ?_⟩
    simp only [stopInK, runH, htk, hg]
    simp only [bind, hp, ↓reduceIte]
    exact himp hall
  · simp [bind, hp] at hr

/-- A commitment: the root taken and absorbed, then the program after it. -/
theorem stopTracks_commit {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    {ht w r : ℕ} {k : VerifierProgram A}
    (ih : StopTracks H π p Q k) : StopTracks H π p Q (.commit ht w r k) := by
  intro s n cs st a' st' hT hr0
  rcases htk : takeRoot st.proof with _ | ⟨root, low, high, rest⟩
  · simp [runH, htk] at hr0
  rcases hg : st.sponge.ground with _ | g
  swap
  · simp [runH, htk, hg] at hr0
  have hr : runH (M := Id) H π k
      { sponge := absorb π (absorb π st.sponge low dsObserve) high dsObserve, proof := rest,
        roots := st.roots ++ [(root, ht, w, r)] } = some (a', st') := by
    simp only [runH, htk, hg] at hr0
    exact hr0
  obtain ⟨cs', hQ, himp⟩ := ih s n cs _ a' st' hT.2 hr
  refine ⟨cs', hQ, fun hall ↦ ?_⟩
  simp only [stopInK, runH, htk, hg]
  exact himp hall

/-- An opening: the rows taken, then the program after them, which the stopped program runs
alike. -/
theorem stopTracks_query {A : Type} {p : ℕ → Prop} {Q : List E → A → Prop}
    {i : ℕ} {ps : List ℕ}
    {k : List (List K) → VerifierProgram A}
    (ih : ∀ leaves, StopTracks H π p Q (k leaves)) : StopTracks H π p Q (.query i ps k) := by
  intro s n cs st a' st' hT hr0
  rcases hroot : st.roots[i]? with _ | ⟨root, height, width, row⟩
  · simp [runH, hroot] at hr0
  rcases hop : openH H root height width row ps st.proof with _ | ⟨leaves, rest⟩
  · simp [runH, hroot, hop] at hr0
  have hr : runH (M := Id) H π (k leaves) { st with proof := rest } = some (a', st') := by
    simp only [runH, hroot, hop] at hr0
    exact hr0
  obtain ⟨cs', hQ, -⟩ := ih leaves s n cs _ a' st' (hT leaves) hr
  exact ⟨cs', hQ, fun _ ↦ hr0⟩

omit [ZkLayoutFacts] in
/-- **For every tree hash and every permutation, the honest prover and the stopped one give the
same proof**, on an admitted layout: where no fold challenge of level `0` is in `K` the two runs
are one, and where one is both give none. -/
theorem zkProveH_eq_stop {n logInvRate : ℕ} (hvalid : ZkLayout.Valid n logInvRate)
    (committed : Committed ⟨n + 2, logInvRate⟩) (p : Vector E n) (fuel : ℕ) :
    maskedProveH (M := Id) H π committed p fuel =
      zkProveStopH (M := Id) H π committed p fuel := by
  obtain ⟨first, rest, hl, hfold, -, -, -⟩ := ladder_zkValid hvalid.zk
  unfold maskedProveH zkProveStopH
  split
  · rfl
  · simp only [Prover.proveH, proveStopH, verifyFoldsH, hl, id_bind_eq]
    generalize oodPointWith π _ _ = oodPoint
    generalize claimSeedWith π _ _ _ = seed
    have hT := tracks_verifyWhir (p := fun _ ↦ True) (fun _ ↦ trivial) first rest hfold (n + 2)
      (ZkLayout.point p).toList (committed.claimAt (ZkLayout.point p)).value oodPoint committed.commitment.oodValue
    rcases runFromH_stop_cases H π fuel (verifyWhir (first :: rest) (n + 2) (ZkLayout.point p).toList
      (committed.claimAt (ZkLayout.point p)).value oodPoint committed.commitment.oodValue) 1 Spec.Whir.initialFold
      (some (proveWhir (first :: rest) (n + 2) committed.words.toArray (ZkLayout.point p).toList oodPoint))
      ⟨seed, [], none⟩ [(committed.tree, Shape.lanes ⟨n + 2, logInvRate⟩)] with
      h | ⟨front, hf, hp, hb⟩
    · simp only [Option.map_some] at h
      rw [h]
      rfl
    · simp only [Option.map_some] at hf hp
      rw [hf]
      dsimp only
      have e := endOf_none H π (verifyWhir (first :: rest) (n + 2) (ZkLayout.point p).toList
        (committed.claimAt (ZkLayout.point p)).value oodPoint committed.commitment.oodValue) hT
        ⟨seed, [], none⟩
        [(committed.commitment.root, levelHeight (n + 2) first.whir, Shape.lanes ⟨n + 2, logInvRate⟩,
          Shape.lanes ⟨n + 2, logInvRate⟩)] front (fun back roots ↦ hb back roots)
      have e0 := e []
      rw [List.append_nil] at e0
      split
      · next proof hR1 =>
        obtain ⟨back, rfl⟩ := hp proof hR1
        exact (e back).trans e0.symm
      · exact e0.symm

end Fixed

end LeanPcs.Zk.Masked

end