module

public import Pi2.Sound.Frame
public import Pi2.Sound.View
public import PcsUse.Sponge

/-!
# π2's soundness off two events

An accepted outcome of the finer traced experiment has a **view** (`Viewed`): the setups, the PIOP's input, π2's
public input, the verifier's chain and reduction, the openings' verdicts. Two events bound π2 failing
(`fails_imp`):

* `PcsBreak`: the frame is accepted with π2's claims declared last, and they do not hold of the words leanPCS's
  extractor reads at `W` and `Q` (and the setup's honest words, `ClaimsHold`);
* `ChainHit bad`: the frame is accepted, the words are extracted, and a challenge of the chain falls in its bad set.

Off both, `Algebra` gives π2's part (`good_of`).
-/

@[expose] public section

namespace Pi2.Sound

open Spec Spec.Field Spec.LeanIsa Spec.Pi2 Pi2.Piop
open Security.Recursion (Setup Adversary StreamCells deployments instanceAt reduceOf statementOf)
open PcsUse (Always)

/-! ## The view of an accepted outcome -/

/-- **What the verifier saw** of an outcome. -/
structure ViewF where
  st : Setup
  input : Bytes
  statement : Bytes
  publicInput : Bytes
  chain : ChainView
  reduced : Reduced
  verdicts : List Bool

/-- The view's stream: the PIOP's input past the claim. -/
def ViewF.stream (v : ViewF) : Bytes := v.input.drop claimBytesLen

/-- **An outcome's view**: its setups, the PIOP's input and the frame's statement, π2's public input, the chain the
verifier ran and its reduction, the statement the contract returned the frame's, and the block's verdict. -/
def Viewed (fold : Fold) (d : Spec.Recursion.Deployment) (o : OutcomeF) (v : ViewF) : Prop :=
  o.setup = some v.st ∧ Spec.Frame.piopInput o.attempt.data = some v.input ∧
    Spec.Frame.statement o.attempt.data = some v.statement ∧
    publicInputOf (v.input.take claimBytesLen) = some v.publicInput ∧
    o.reads = some ⟨some v.chain, some v.reduced, some v.verdicts⟩ ∧
    v.chain.seedMsg = fold.name ++ (instanceAt d v.st).iv ++ v.input.take claimBytesLen ∧
    v.chain.segs = segs v.stream 0 0 (blocksOf fold) ∧
    verifyCore fold (instanceAt d v.st).spec (statementWords v.publicInput) v.stream v.chain.states =
      some v.reduced ∧
    statementOf (instanceAt d v.st) v.reduced = v.statement ∧ blockOk v.statement o.attempt.openings v.verdicts

/-- **The finer reads are the verifier's**: a reduction read comes with the chain it was read off. -/
def ReadsOk (fold : Fold) (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  ∀ st input r R, o.setup = some st → Spec.Frame.piopInput o.attempt.data = some input → o.reads = some r →
    r.reduced = some R → ∃ c P, r.chain = some c ∧ publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
      verifyCore fold (instanceAt d st).spec (statementWords P) (input.drop claimBytesLen) c.states = some R

export PcsUse (always_true)

theorem always_reduceF (fold : Fold) (inst : Instance) (input : Bytes) :
    Always (reduceF fold inst input) fun p ↦ ∀ R, p.2 = some R → ∃ c P, p.1 = some c ∧
      publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = fold.name ++ inst.iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
      verifyCore fold inst.spec (statementWords P) (input.drop claimBytesLen) c.states = some R := by
  unfold reduceF
  split
  · exact fun R h ↦ by cases h
  next P hP =>
    refine PcsUse.always_bind (always_true _) fun seed _ ↦ PcsUse.always_bind (always_true _) fun sts _ ↦ ?_
    exact fun R h ↦ ⟨_, P, rfl, hP, rfl, rfl, h⟩

theorem always_acceptsF (fold : Fold) (d : Spec.Recursion.Deployment) (st : Setup)
    (attempt : Security.Frame.Attempt) :
    Always (acceptsF fold d st attempt) fun reads ↦ ∀ input r R, Spec.Frame.piopInput attempt.data = some input →
      reads = some r → r.reduced = some R → ∃ c P, r.chain = some c ∧
        publicInputOf (input.take claimBytesLen) = some P ∧
        c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input.take claimBytesLen ∧
        c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf fold) ∧
        verifyCore fold (instanceAt d st).spec (statementWords P) (input.drop claimBytesLen) c.states = some R := by
  unfold acceptsF
  split
  next input statement hin hst =>
    refine PcsUse.always_bind (always_reduceF fold _ input) fun p hp ↦ ?_
    obtain ⟨chain, r⟩ := p
    have key : ∀ (r' : ReadsF), r'.chain = chain → r'.reduced = r → ∀ input' r'' R,
        Spec.Frame.piopInput attempt.data = some input' → some r' = some r'' → r''.reduced = some R →
        ∃ c P, r''.chain = some c ∧ publicInputOf (input'.take claimBytesLen) = some P ∧
          c.seedMsg = fold.name ++ (instanceAt d st).iv ++ input'.take claimBytesLen ∧
          c.segs = segs (input'.drop claimBytesLen) 0 0 (blocksOf fold) ∧
          verifyCore fold (instanceAt d st).spec (statementWords P) (input'.drop claimBytesLen) c.states =
            some R := by
      intro r' hc hr input' r'' R hin' he hR
      rw [hin] at hin'
      cases hin'
      cases he
      rw [hr] at hR
      obtain ⟨c, P, h1, h2⟩ := hp R hR
      exact ⟨c, P, by rw [hc]; exact h1, h2⟩
    dsimp only
    rcases r with _ | reduced
    · exact key ⟨chain, none, none⟩ rfl rfl
    · dsimp only
      split
      · exact PcsUse.always_bind (always_true _) fun vs _ ↦ key ⟨chain, some reduced, some vs⟩ rfl rfl
      · exact key ⟨chain, some reduced, none⟩ rfl rfl
  · exact fun _ _ _ _ h ↦ by cases h

/-- **The finer reads are the verifier's**, on every path of the finer traced experiment. -/
theorem always_readsOk (fold : Fold) (d : Spec.Recursion.Deployment) (program : Spec.KeccakVm.Program)
    (adversary : Adversary) : Always (experimentF fold d program adversary) (ReadsOk fold d) := by
  unfold experimentF
  refine PcsUse.always_bind (always_true _) fun s _ ↦ ?_
  rcases s with _ | st
  · exact fun _ _ _ _ h ↦ by cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    refine PcsUse.always_bind (always_acceptsF fold d st q.1) fun reads hr ↦ ?_
    intro st' input r R hst hin hreads hR
    cases hst
    exact hr input r R hin hreads hR

/-- **An accepted outcome whose reads are the verifier's has a view.** -/
theorem viewed_of_accepted {fold : Fold} {d : Spec.Recursion.Deployment} {o : OutcomeF}
    (hacc : o.coarse.accepted d = true) (hok : ReadsOk fold d o) : ∃ v, Viewed fold d o v := by
  unfold OutcomeF.coarse TraceOutcome.accepted at hacc
  rcases hs : o.setup with _ | st
  · rw [hs] at hacc; cases hacc
  rw [hs] at hacc
  dsimp only at hacc
  rcases hr : o.reads with _ | r
  · rw [hr] at hacc; cases hacc
  rw [hr] at hacc
  rcases hR : r.reduced with _ | R
  · simp [ReadsF.coarse, hR, verdict] at hacc
  rcases hv : r.verdicts with _ | vs
  · simp [ReadsF.coarse, hR, hv, verdict] at hacc
  simp only [Option.map_some, ReadsF.coarse, hR, hv, verdict] at hacc
  rcases hin : Spec.Frame.piopInput o.attempt.data with _ | input
  · rw [hin] at hacc; cases hacc
  rcases hst : Spec.Frame.statement o.attempt.data with _ | statement
  · rw [hin, hst] at hacc; cases hacc
  rw [hin, hst] at hacc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hacc
  obtain ⟨c, P, hc, hP, hseed, hsegs, hcore⟩ := hok st input r R hs hin hr hR
  refine ⟨⟨st, input, statement, P, c, R, vs⟩, hs, hin, hst, hP, ?_, hseed, hsegs, hcore, hacc.1, hacc.2⟩
  rw [hr]
  obtain ⟨chain, reduced, verdicts⟩ := r
  simp only at hc hR hv
  rw [hc, hR, hv]

/-! ## The head's facts -/

/-- A slice within bounds has length `b − a`. -/
theorem length_slice {s : Bytes} {a b : Nat} (h : b ≤ s.length) (hab : a ≤ b) : (slice s a b).length = b - a := by
  unfold slice
  simp only [List.length_take, List.length_drop]
  omega

/-- What `Algebra` asks of the head, and `W`'s commitment's parts. -/
structure HeadFacts (statement : List E) (s : Bytes) (head : Head) : Prop where
  hashes : head.hashes.length = 3
  hashLen : ∀ h ∈ head.hashes, h.length = 40
  scalars : head.scalars = statement ++ head.hashes.flatMap hashLimbs
  roots : head.publicRoots = []
  wRoot : head.witnessRoot = slice s 120 136 ++ slice s 136 160
  wOod : head.witnessOod = Pi1.scalarOfBytes (slice s 160 184)
  qRoot : head.quotientRoot = slice s 184 200 ++ slice s 200 224
  qOod : head.quotientOod = Pi1.scalarOfBytes (slice s 224 248)

/-- The head read from a stream of at least `248` bytes satisfies `HeadFacts`: three 40-byte hashes, its scalars, no
  public roots, and `W`'s and `Q`'s roots and answers at their offsets. -/
theorem headFacts (statement : List E) {s : Bytes} (hs : 248 ≤ s.length) (alpha gamma t : E) :
    HeadFacts statement s (headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
      (slice s 136 160) (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) alpha gamma t) where
  hashes := rfl
  hashLen := by
    intro h hh
    simp only [headOf, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;> exact length_slice (by omega) (by omega)
  scalars := by simp [headOf, List.append_assoc]
  roots := rfl
  wRoot := rfl
  wOod := rfl
  qRoot := rfl
  qOod := rfl

/-- **D8t's reads, viewed**: off the chain's states, the head of the stream's slices. -/
theorem viewValues_results (statement : List E) (s : Bytes) (sts : List Bytes) :
    ∃ vv, viewValues statement (results s 0 valuesBlocks sts) = some vv ∧
      vv.head = headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
        (slice s 136 160) (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) vv.head.alpha
        vv.head.gamma vv.head.t ∧ vv.a.size = 8 := by
  refine ⟨_, rfl, ?_, rfl⟩
  rfl

/-- **S32's reads, viewed.** -/
theorem viewBlock_results (statement : List E) (s : Bytes) (sts : List Bytes) :
    ∃ bv, viewBlock statement (results s 0 blockBlocks sts) = some bv ∧
      bv.head = headOf statement (slice s 0 40) (slice s 40 80) (slice s 80 120) (slice s 120 136)
        (slice s 136 160) (slice s 160 184) (slice s 184 200) (slice s 200 224) (slice s 224 248) bv.head.alpha
        bv.head.gamma bv.head.t := by
  refine ⟨_, rfl, ?_⟩
  rfl

theorem blockFinish_head {spec : VerifierSpec} {head : Head} {theta : E} {tl : BlockTail} {x : E} {b : Array E}
    {rho sigma : E} {red : Reduced} (h : blockFinish spec head theta tl x b rho sigma = some red) :
    red.hashes = head.hashes ∧ red.witnessRoot = head.witnessRoot ∧ red.witnessOod = head.witnessOod ∧
      red.quotientRoot = head.quotientRoot ∧ red.quotientOod = head.quotientOod := by
  unfold blockFinish at h
  obtain ⟨q, -, hq⟩ := Option.map_eq_some_iff.mp h
  subst hq
  generalize stackVars spec.logN = sv
  obtain ⟨_, _, _⟩ := sv
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The block tail's reduction keeps the head's hashes, roots and answers. -/
theorem blockTail_head {spec : VerifierSpec} {head : Head} {c : List E} {x : E} {b : Array E} {rho : E}
    {red : Reduced} (h : blockTail spec head c x b rho = some red) :
    red.hashes = head.hashes ∧ red.witnessRoot = head.witnessRoot ∧ red.witnessOod = head.witnessOod ∧
      red.quotientRoot = head.quotientRoot ∧ red.quotientOod = head.quotientOod := by
  unfold blockTail at h
  dsimp only at h
  split at h
  · cases h
  · exact blockFinish_head h

/-! ## The events -/

/-- `W`'s commitment of a reduction. -/
def wCommit (R : Reduced) : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes R.witnessRoot, R.witnessOod⟩

/-- `Q`'s commitment of a reduction. -/
def qCommit (R : Reduced) : Spec.LeanPcs.Commitment := ⟨Spec.LeanPcs.digestOfBytes R.quotientRoot, R.quotientOod⟩

variable (pcsExt : Security.LeanPcs.CommitmentExtractor)

/-- **π2's claims hold** of the words `pcsExt` extracts at `W` and `Q` from `log`, and of the setup's words. -/
def ClaimsHold (d : Spec.Recursion.Deployment) (log : Security.Rpm.Log) (v : ViewF) : Prop :=
  ∃ W Q, pcsExt (instanceAt d v.st).circuit.witnessShape (wCommit v.reduced) log = some W ∧
    pcsExt (quotientShape (instanceAt d v.st).circuit) (qCommit v.reduced) log = some Q ∧
    Holds W v.reduced.witness ∧ Holds (setupWords (instanceAt d v.st).circuit) v.reduced.setup ∧
        Holds Q v.reduced.quotient

/-- **π2's claims are the frame's last declared ones.** -/
def Declared (d : Spec.Recursion.Deployment) (o : OutcomeF) (v : ViewF) : Prop :=
  o.coarse.declared.drop (o.coarse.declared.length - ((instanceAt d v.st).claims v.reduced).length) =
    (instanceAt d v.st).claims v.reduced

/-- **leanPCS breaks**: an accepted frame declares π2's claims last, and they do not hold of the extracted words. -/
def PcsBreak (fold : Fold) (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  o.coarse.accepted d = true ∧ ∃ v, Viewed fold d o v ∧ Declared d o v ∧ ¬ ClaimsHold pcsExt d o.log v

/-- **A challenge in its bad set**, off the chain's states. -/
def badHit (fold : Fold) (bad : BadSets) (inst : Instance) (statement : List E) (s : Bytes) (sts : List Bytes)
    (W : WWords inst) (Q : QWords inst) : Prop :=
  match fold with
  | .values =>
    match viewValues statement (results s 0 valuesBlocks sts) with
    | some vv =>
      bad.alpha inst vv.head.scalars W vv.head.alpha ∨ bad.gamma inst vv.head.scalars W vv.head.alpha vv.head.gamma ∨
        bad.t inst vv.head.scalars W vv.head.alpha vv.head.gamma Q vv.head.t ∨
        bad.rho inst vv.head.scalars W vv.head.alpha vv.head.gamma Q vv.head.t vv.a vv.sigmaT vv.rho
    | none => False
  | .block =>
    match viewBlock statement (results s 0 blockBlocks sts) with
    | some bv =>
      bad.alpha inst bv.head.scalars W bv.head.alpha ∨ bad.gamma inst bv.head.scalars W bv.head.alpha bv.head.gamma ∨
        bad.t inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t ∨
        bad.x inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t bv.c bv.x ∨
        bad.rhoBlock inst bv.head.scalars W bv.head.alpha bv.head.gamma Q bv.head.t bv.c bv.x bv.b bv.rho
    | none => False

/-- **A challenge falls in its bad set**: an accepted frame, the words extracted at `W` and `Q`, a challenge of the
verifier's chain in its bad set. -/
def ChainHit (fold : Fold) (bad : BadSets) (d : Spec.Recursion.Deployment) (o : OutcomeF) : Prop :=
  o.coarse.accepted d = true ∧ ∃ v W Q, Viewed fold d o v ∧
    pcsExt (instanceAt d v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W ∧
    pcsExt (quotientShape (instanceAt d v.st).circuit) (qCommit v.reduced) o.log = some Q ∧
    badHit fold bad (instanceAt d v.st) (statementWords v.publicInput) v.stream v.chain.states W Q

/-! ## Off the events, π2's part -/

variable {pcsExt}

theorem pi2Extractor_eq {cells : StreamCells} {fold : Fold} {d : Spec.Recursion.Deployment} {o : OutcomeF}
    {v : ViewF} (hv : Viewed fold d o v) (hsh : Shaped fold (instanceAt d v.st)) (hlen : 184 ≤ v.stream.length)
    (hw : wCommit v.reduced = ⟨Spec.LeanPcs.digestOfBytes (slice v.stream 120 136 ++ slice v.stream 136 160),
      Pi1.scalarOfBytes (slice v.stream 160 184)⟩) {W : WWords (instanceAt d v.st)}
    (hW : pcsExt (instanceAt d v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W) :
    Security.Recursion.pi2Extractor cells pcsExt d v.st o.attempt o.log =
      pi1StreamOf (cells d v.st.pi1) (positionValues (instanceAt d v.st).circuit.logN W.toList) := by
  obtain ⟨-, hin, -, hP, -⟩ := hv
  obtain ⟨htr, -, -⟩ := frame_parts hin hP
  unfold Security.Recursion.pi2Extractor
  simp only [htr, Option.bind]
  rw [witnessCommitment_eq _ hsh.hReads (v.input.drop claimBytesLen) hlen]
  simp only [ViewF.stream] at hw
  rw [← hw]
  simp only [hW]

/-- **Off the events, `Algebra` gives π2's part.** -/
theorem good_of {fold : Fold} {cells : StreamCells} {bad : BadSets} (alg : Algebra fold cells bad)
    {d : Spec.Recursion.Deployment} (hd : d ∈ deployments fold) {o : OutcomeF} {v : ViewF}
    (hv : Viewed fold d o v) (hc : ClaimsHold pcsExt d o.log v)
    (hnb : ∀ W Q, pcsExt (instanceAt d v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W →
      pcsExt (quotientShape (instanceAt d v.st).circuit) (qCommit v.reduced) o.log = some Q →
      ¬ badHit fold bad (instanceAt d v.st) (statementWords v.publicInput) v.stream v.chain.states W Q) :
    Pi2Good cells pcsExt d o.coarse := by
  obtain ⟨W, Q, hW, hQ, hhW, hhS, hhQ⟩ := hc
  have hnb' := hnb W Q hW hQ
  have hv' := hv
  obtain ⟨hs, hin, -, hP, hreads, -, -, hcore, -, -⟩ := hv'
  obtain ⟨-, hpub, hPlen⟩ := frame_parts hin hP
  have hsh := alg.shaped hd v.st
  have hred : o.coarse.reduced = some v.reduced := by
    simp [OutcomeF.coarse, TraceOutcome.reduced, hreads, ReadsF.coarse]
  unfold verifyCore at hcore
  split_ifs at hcore with hlen
  cases fold with
  | values =>
    obtain ⟨vv, hvv, hhead, hsize⟩ := viewValues_results (statementWords v.publicInput) v.stream v.chain.states
    simp only [coreOf, coreValues, blocksOf, hvv, Option.bind_some] at hcore
    split_ifs at hcore with hall
    have hR : v.reduced = valuesReduced (instanceAt d v.st).spec vv.head vv.a vv.sigmaT vv.rho :=
      (Option.some.inj hcore).symm
    have hl : v.stream.length = 464 := hlen.symm
    have HF := headFacts (statementWords v.publicInput) (s := v.stream) (by omega) vv.head.alpha vv.head.gamma
      vv.head.t
    rw [← hhead] at HF
    simp only [badHit, hvv, not_or] at hnb'
    obtain ⟨C, hrun, hC, hH⟩ := alg.values rfl d hd v.st v.publicInput vv.head vv.a vv.sigmaT vv.rho W Q hPlen
      HF.hashes HF.hashLen HF.scalars HF.roots (by rw [hsize]; rfl) hall (hR ▸ hhW) (hR ▸ hhS) (hR ▸ hhQ)
      hnb'.1 hnb'.2.1 hnb'.2.2.1 hnb'.2.2.2
    refine ⟨v.st, v.reduced, C, hs, hred, ?_, hC, by rw [hR]; exact hH⟩
    simp only [OutcomeF.coarse]
    rw [hpub, pi2Extractor_eq hv hsh (by omega) (by rw [hR]; simp only [wCommit, valuesReduced, HF.wRoot, HF.wOod])
      hW]
    exact hrun
  | block =>
    obtain ⟨bv, hbv, hhead⟩ := viewBlock_results (statementWords v.publicInput) v.stream v.chain.states
    simp only [coreOf, coreBlock, blocksOf, hbv, Option.bind_some] at hcore
    have hl : v.stream.length = 728 := hlen.symm
    have HF := headFacts (statementWords v.publicInput) (s := v.stream) (by omega) bv.head.alpha bv.head.gamma
      bv.head.t
    rw [← hhead] at HF
    obtain ⟨hhash, hwr, hwo, -, -⟩ := blockTail_head hcore
    simp only [badHit, hbv, not_or] at hnb'
    obtain ⟨C, hrun, hC, hH⟩ := alg.block rfl d hd v.st v.publicInput bv.head bv.c bv.x bv.b bv.rho v.reduced W Q
      hPlen HF.hashes HF.hashLen HF.scalars HF.roots hcore hhW hhS hhQ
      hnb'.1 hnb'.2.1 hnb'.2.2.1 hnb'.2.2.2.1 hnb'.2.2.2.2
    refine ⟨v.st, v.reduced, C, hs, hred, ?_, hC, by rw [hhash]; exact hH⟩
    simp only [OutcomeF.coarse]
    rw [hpub, pi2Extractor_eq hv hsh (by omega) (by simp only [wCommit, hwr, hwo, HF.wRoot, HF.wOod]) hW]
    exact hrun

end Pi2.Sound

end
