module

public import Chain.Sound.View
public import Pi2.Sound.Core

/-!
# π2's soundness on a target, off two events

This file generalizes `Pi2.Sound.Core` to a target. Off a leanPCS break (`PcsBreak`) and a challenge in its bad set
(`ChainHit`), the algebra gives π2's part (`good_of`).
-/

@[expose] public section

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Security.Recursion (Setup statementOf)
open Security.Pi1 (FrameAdversary)
open PcsUse (Always always_true)

variable (T : Target)

/-- An outcome's view is its setups, the PIOP's input and statement, π2's public input, the verifier's chain and
reduction, and the block's verdicts. -/
def Viewed (o : OutcomeF) (v : ViewF) : Prop :=
  o.setup = some v.st ∧ Spec.Frame.piopInput o.attempt.data = some v.input ∧
    Spec.Frame.statement o.attempt.data = some v.statement ∧
    publicInputOf (v.input.take claimBytesLen) = some v.publicInput ∧
    o.reads = some ⟨some v.chain, some v.reduced, some v.verdicts⟩ ∧
    v.chain.seedMsg = T.fold.name ++ (T.instanceAt v.st).iv ++ v.input.take claimBytesLen ∧
    v.chain.segs = segs v.stream 0 0 (blocksOf T.fold) ∧
    verifyCore T.fold (T.instanceAt v.st).spec (statementWords v.publicInput) v.stream v.chain.rates =
      some v.reduced ∧
    statementOf (T.instanceAt v.st) v.reduced = v.statement ∧ blockOk v.statement o.attempt.openings v.verdicts

/-- The finer reads are the verifier's. A reduction comes with the chain it is read off. -/
def ReadsOk (o : OutcomeF) : Prop :=
  ∀ st input r R, o.setup = some st → Spec.Frame.piopInput o.attempt.data = some input → o.reads = some r →
    r.reduced = some R → ∃ c P, r.chain = some c ∧ publicInputOf (input.take claimBytesLen) = some P ∧
      c.seedMsg = T.fold.name ++ (T.instanceAt st).iv ++ input.take claimBytesLen ∧
      c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf T.fold) ∧
      verifyCore T.fold (T.instanceAt st).spec (statementWords P) (input.drop claimBytesLen) c.rates = some R

theorem always_acceptsF (st : Setup) (attempt : Security.Frame.Attempt) :
    Always (T.acceptsF st attempt) fun reads ↦ ∀ input r R, Spec.Frame.piopInput attempt.data = some input →
      reads = some r → r.reduced = some R → ∃ c P, r.chain = some c ∧
        publicInputOf (input.take claimBytesLen) = some P ∧
        c.seedMsg = T.fold.name ++ (T.instanceAt st).iv ++ input.take claimBytesLen ∧
        c.segs = segs (input.drop claimBytesLen) 0 0 (blocksOf T.fold) ∧
        verifyCore T.fold (T.instanceAt st).spec (statementWords P) (input.drop claimBytesLen) c.rates = some R := by
  unfold acceptsF
  split
  next input statement hin hst =>
    refine PcsUse.always_bind (always_reduceF T.fold _ input) fun p hp ↦ ?_
    obtain ⟨chain, r⟩ := p
    have key : ∀ (r' : ReadsF), r'.chain = chain → r'.reduced = r → ∀ input' r'' R,
        Spec.Frame.piopInput attempt.data = some input' → some r' = some r'' → r''.reduced = some R →
        ∃ c P, r''.chain = some c ∧ publicInputOf (input'.take claimBytesLen) = some P ∧
          c.seedMsg = T.fold.name ++ (T.instanceAt st).iv ++ input'.take claimBytesLen ∧
          c.segs = segs (input'.drop claimBytesLen) 0 0 (blocksOf T.fold) ∧
          verifyCore T.fold (T.instanceAt st).spec (statementWords P) (input'.drop claimBytesLen) c.rates =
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

/-- On every path of the finer traced experiment, the finer reads are the verifier's. -/
theorem always_readsOk (a : FrameAdversary) : Always (T.experimentF a) T.ReadsOk := by
  unfold experimentF
  refine PcsUse.always_bind (always_true _) fun s _ ↦ ?_
  rcases s with _ | st
  · exact fun _ _ _ _ h ↦ by cases h
  · refine PcsUse.always_bind (always_true _) fun q _ ↦ ?_
    refine PcsUse.always_bind (T.always_acceptsF st q.1) fun reads hr ↦ ?_
    intro st' input r R hst hin hreads hR
    cases hst
    exact hr input r R hin hreads hR

variable {T} in
/-- An accepted outcome whose reads are the verifier's has a view. -/
theorem viewed_of_accepted {o : OutcomeF} (hacc : T.accepted o.coarse = true) (hok : T.ReadsOk o) :
    ∃ v, T.Viewed o v := by
  unfold OutcomeF.coarse accepted at hacc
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

variable (pcsExt : Security.LeanPcs.CommitmentExtractor)

/-- π2's claims hold of the words `pcsExt` extracts at `W` and `Q` from `log`, and of the setup's words. -/
def ClaimsHold (log : Security.Rpm.Log) (v : ViewF) : Prop :=
  ∃ W Q, pcsExt (T.instanceAt v.st).circuit.witnessShape (wCommit v.reduced) log = some W ∧
    pcsExt (quotientShape (T.instanceAt v.st).circuit) (qCommit v.reduced) log = some Q ∧
    Holds W v.reduced.witness ∧ Holds (setupWords (T.instanceAt v.st).circuit) v.reduced.setup ∧
        Holds Q v.reduced.quotient

/-- π2's claims are the frame's last declared ones. -/
def Declared (o : OutcomeF) (v : ViewF) : Prop :=
  o.coarse.declared.drop (o.coarse.declared.length - ((T.instanceAt v.st).claims v.reduced).length) =
    (T.instanceAt v.st).claims v.reduced

/-- leanPCS breaks when an accepted frame declares π2's claims last and they do not hold of the extracted words. -/
def PcsBreak (o : OutcomeF) : Prop :=
  T.accepted o.coarse = true ∧ ∃ v, T.Viewed o v ∧ T.Declared o v ∧ ¬ T.ClaimsHold pcsExt o.log v

/-- A challenge falls in its bad set when an accepted frame has the words extracted at `W` and `Q` and a challenge of
the verifier's chain is in its bad set. -/
def ChainHit (bad : BadSets) (o : OutcomeF) : Prop :=
  T.accepted o.coarse = true ∧ ∃ v W Q, T.Viewed o v ∧
    pcsExt (T.instanceAt v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W ∧
    pcsExt (quotientShape (T.instanceAt v.st).circuit) (qCommit v.reduced) o.log = some Q ∧
    badHit T.fold bad (T.instanceAt v.st) (statementWords v.publicInput) v.stream v.chain.rates W Q

variable {T pcsExt}

/-- The target's extractor reads the stream at the cells of the words `pcsExt` extracts under `W`'s root. -/
theorem streamOf_eq {o : OutcomeF} {v : ViewF} (hv : T.Viewed o v) (hsh : Shaped T.fold (T.instanceAt v.st))
    (hlen : 160 ≤ v.stream.length)
    (hw : wCommit v.reduced = ⟨Spec.LeanPcs.digestOfBytes (slice v.stream 120 136 ++ slice v.stream 136 160)⟩)
    {W : WWords (T.instanceAt v.st)}
    (hW : pcsExt (T.instanceAt v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W) :
    T.streamOf pcsExt v.st o.attempt.data o.log =
      some (innerStreamOf (T.cellsAt v.st.fixed) (positionValues (T.instanceAt v.st).circuit.logN W.toList)) := by
  obtain ⟨-, hin, -, hP, -⟩ := hv
  obtain ⟨htr, -, -⟩ := frame_parts hin hP
  unfold streamOf
  simp only [htr, Option.bind_eq_bind, Option.bind_some]
  rw [witnessCommitment_eq _ hsh.hReads (v.input.drop claimBytesLen) hlen]
  simp only [ViewF.stream] at hw
  rw [← hw]
  simp only [Option.bind_some, hW, Option.pure_def]

/-- Off the events, the algebra gives π2's part. -/
theorem good_of {bad : BadSets} (alg : T.Algebra bad) {o : OutcomeF} {v : ViewF}
    (hv : T.Viewed o v) (hc : T.ClaimsHold pcsExt o.log v)
    (hnb : ∀ W Q, pcsExt (T.instanceAt v.st).circuit.witnessShape (wCommit v.reduced) o.log = some W →
      pcsExt (quotientShape (T.instanceAt v.st).circuit) (qCommit v.reduced) o.log = some Q →
      ¬ badHit T.fold bad (T.instanceAt v.st) (statementWords v.publicInput) v.stream v.chain.rates W Q) :
    T.Pi2Good pcsExt o.coarse := by
  obtain ⟨W, Q, hW, hQ, hhW, hhS, hhQ⟩ := hc
  have hnb' := hnb W Q hW hQ
  have hv' := hv
  obtain ⟨hs, hin, -, hP, hreads, -, -, hcore, -, -⟩ := hv'
  obtain ⟨-, hpub, hPlen⟩ := frame_parts hin hP
  have hsh := alg.shaped v.st
  have hred : o.coarse.reduced = some v.reduced := by
    simp [OutcomeF.coarse, TraceOutcome.reduced, hreads, ReadsF.coarse]
  unfold verifyCore at hcore
  split_ifs at hcore with hlen
  generalize hf : T.fold = fold at hcore hlen hnb'
  cases fold with
  | values =>
    obtain ⟨vv, hvv, hhead, hsize⟩ := viewValues_results (statementWords v.publicInput) v.stream v.chain.rates
    simp only [coreOf, coreValues, blocksOf, hvv, Option.bind_some] at hcore
    split_ifs at hcore with hall
    have hR : v.reduced = valuesReduced (T.instanceAt v.st).spec vv.head vv.a vv.sigmaT vv.rho :=
      (Option.some.inj hcore).symm
    have hl : v.stream.length = 416 := hlen.symm
    have HF := headFacts (statementWords v.publicInput) (s := v.stream) (by omega) vv.head.alpha vv.head.gamma
      vv.head.t
    rw [← hhead] at HF
    simp only [badHit, hvv, not_or] at hnb'
    obtain ⟨C, hrun, hC, hH⟩ := alg.values hf v.st v.publicInput vv.head vv.a vv.sigmaT vv.rho W Q hPlen
      HF.hashes HF.hashLen HF.scalars HF.roots (by rw [hsize, hf]; rfl) hall (hR ▸ hhW) (hR ▸ hhS) (hR ▸ hhQ)
      hnb'.1 hnb'.2.1 hnb'.2.2.1 hnb'.2.2.2
    refine ⟨v.st, v.reduced, _, C, hs, hred, streamOf_eq hv hsh (by omega)
      (by rw [hR]; simp only [wCommit, valuesReduced, HF.wRoot]) hW, ?_, hC, by rw [hR]; exact hH⟩
    simp only [OutcomeF.coarse]
    rw [hpub]
    exact hrun
  | block =>
    obtain ⟨bv, hbv, hhead⟩ := viewBlock_results (statementWords v.publicInput) v.stream v.chain.rates
    simp only [coreOf, coreBlock, blocksOf, hbv, Option.bind_some] at hcore
    have hl : v.stream.length = 680 := hlen.symm
    have HF := headFacts (statementWords v.publicInput) (s := v.stream) (by omega) bv.head.alpha bv.head.gamma
      bv.head.t
    rw [← hhead] at HF
    obtain ⟨hhash, hwr, -⟩ := blockTail_head hcore
    simp only [badHit, hbv, not_or] at hnb'
    obtain ⟨C, hrun, hC, hH⟩ := alg.block hf v.st v.publicInput bv.head bv.c bv.x bv.b bv.rho v.reduced W Q
      hPlen HF.hashes HF.hashLen HF.scalars HF.roots hcore hhW hhS hhQ
      hnb'.1 hnb'.2.1 hnb'.2.2.1 hnb'.2.2.2.1 hnb'.2.2.2.2
    refine ⟨v.st, v.reduced, _, C, hs, hred, streamOf_eq hv hsh (by omega)
      (by simp only [wCommit, hwr, HF.wRoot]) hW, ?_, hC, by rw [hhash]; exact hH⟩
    simp only [OutcomeF.coarse]
    rw [hpub]
    exact hrun

end Chain.Target

end
