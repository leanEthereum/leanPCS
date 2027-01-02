module

public import Chain.Sound.ChainGame
public import Pi2.Sound.ChainMain

/-!
# π2's chain on a target, off its bad answers

This file generalizes `Pi2.Sound.ChainMain` to a target. A challenge of π2's verifier's chain in its bad set
(`ChainHitV`) is, in the transcript of the cut experiment's calls, a capacity-bad step, a fresh rate answer in
`allBad2`, or an unstable root (`chainHitV_bad`).
-/

@[expose] public section

open Security

namespace Chain.Target

open Spec LeanVM.Parameters Spec.Pi2 Pi2.Piop LeanPcs.Field Pi2.Sound
open LeanVM.Protocol.KeccakHash (digestHalves)
open LeanVM.Protocol.Verifier (eOfNat gen)
open Pi2.Chain PcsUse.Rate
open LeanVM (PermutationTranscript)
open PcsUse (FreshBad answersOf RunIn FwdIn)
open Security.Recursion (Setup)

variable {T : Target}

/-- Before the first setup commitment can be read off the answers, the transcript is inside the record of its honest
commitment. Past the record, the answers of any clean prefix give it. -/
theorem lt_of_c1Of_none {L1 : Rpm.Log} {Tr : LeanVM.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
    (hA : CommitFacts T.shape T.words c1 (LeanPcs.commitQueries L1))
    (hpre : LeanPcs.commitQueries L1 <+: Tr) (hc : ¬ PcsUse.CapBad Tr) (hs : ¬ FreshBad PcsUse.stableBad Tr) {n : ℕ}
    (h : T.c1Of (answersOf (Tr.take n)) = none) : n < (LeanPcs.commitQueries L1).length := by
  by_contra hge
  push Not at hge
  have hpre' : LeanPcs.commitQueries L1 <+: Tr.take n := by
    obtain ⟨u, hu⟩ := hpre
    refine ⟨u.take (n - (LeanPcs.commitQueries L1).length), ?_⟩
    rw [← hu, List.take_append, List.take_of_length_le hge]
  have h' : T.c1Of (answersOf (Tr.take n)) = some c1 :=
    hA.1 (Tr.take n) _ hpre' (PcsUse.not_capBad_take hc n) (PcsUse.not_freshBad_take hs n)
  rw [h'] at h
  cases h

/-- No chain message is born inside the honest first setup commitment. Its chain-tagged evaluations there start a
leaf, and a message that starts a leaf makes its predecessor's answer `fixedBad`. -/
theorem not_born_in_setup {L1 : Rpm.Log} {Tr : LeanVM.PermutationTranscript} {c1 : Spec.LeanPcs.Commitment}
    (hA : CommitFacts T.shape T.words c1 (LeanPcs.commitQueries L1))
    (hpre : LeanPcs.commitQueries L1 <+: Tr) (hc : ¬ PcsUse.CapBad Tr)
    (hf : ¬ FreshRateBad T.allBad2 Tr) {x : Bytes}
    {a : RateAns} {n : ℕ} (hb : Born Tr (x ++ [LeanPcs.chainTag]) a n) (hn : n < (LeanPcs.commitQueries L1).length)
    (hx : 40 ≤ x.length) {xp : Bytes} {ap : RateAns} {kp : ℕ}
    (hp : Born Tr (xp ++ [LeanPcs.chainTag]) ap kp) (hxp : x.take Spec.Chain.stateBytes = stateOfA ap) : False := by
  have hTn : Tr.take (n + 1) = (LeanPcs.commitQueries L1).take (n + 1) := by
    obtain ⟨u, hu⟩ := hpre
    rw [← hu, List.take_append_of_le_length (by omega)]
  have hev : (x ++ [LeanPcs.chainTag], a.digest) ∈
      LeanPcs.pcsEvaluations ((LeanPcs.commitQueries L1).take (n + 1)) := by
    have h2 := PcsUse.lookupEval_mem hb.after
    rw [hTn] at h2
    rw [pcsEvaluations_eq_map]
    exact List.mem_map.mpr ⟨_, h2, rfl⟩
  have hm := hA.2 (capBad_prefix' hpre hc) (n + 1) _ _ hev (by simp)
    (by simp only [List.length_append, List.length_singleton]; omega)
  rw [List.take_append_of_le_length hx, hxp] at hm
  exact not_bad_of_born' hf hp (Or.inr (Or.inr ⟨by simp, by simpa using hm⟩))

/-- π2's instances have the fold's shapes. -/
theorem shapes_instanceAt (hN : ∀ root, (T.circuitAt root).logN = foldLogN T.fold) (st : Setup) :
    (T.instanceAt st).circuit.witnessShape = wShape0 T.fold ∧
      quotientShape (T.instanceAt st).circuit = qShape0 T.fold :=
  ⟨by rw [instanceAt_circuit, Circuit.witnessShape, hN]; rfl, by rw [instanceAt_circuit, quotientShape, hN]; rfl⟩

/-- A challenge of the chain in its bad set is a bad step, a fresh bad rate answer or an unstable root of the
transcript of the cut experiment's calls. -/
theorem chainHitV_bad (hN : ∀ root, (T.circuitAt root).logN = foldLogN T.fold)
    {v : OutcomeV} {Lv : Rpm.Log}
    (hset : ∀ st, v.1.1.1 = some st → ∃ L1 L2, v.1.2 = L1 ++ L2 ∧
      CommitFacts T.shape T.words st.fixed (LeanPcs.commitQueries L1))
    (hver : VerRuns (LeanPcs.commitQueries Lv) v.2) (h : T.ChainHitV v) :
    PcsUse.CapBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshRateBad T.allBad2 (LeanPcs.commitQueries (v.1.2 ++ Lv)) ∨
      FreshBad PcsUse.stableBad (LeanPcs.commitQueries (v.1.2 ++ Lv)) := by
  by_contra hno
  simp only [not_or] at hno
  obtain ⟨hc, hf, hs⟩ := hno
  obtain ⟨st, input, P, c, R, hst, hin, hP, hx, hseed, hsegs, hcore, W, Q, hW, hQ, hbad⟩ := h
  set Tr := LeanPcs.commitQueries (v.1.2 ++ Lv) with hT
  have hf' : ¬ FreshRateBad (allBad (chainSpec T.fold) (rTriv T.fold)) Tr :=
    fun h' ↦ hf (freshRateBad_mono h' fun _ _ _ hb ↦ Or.inr (Or.inl hb))
  have hslen := length_of_verifyCore hcore
  -- The chain's messages are born in order.
  obtain ⟨a₀, msgs, hm⟩ := chainMsgs_of_verRuns hc (fun _ ↦ PcsUse.mem_commitQueries_append_right) hver hx
  obtain ⟨kl, hl⟩ := born_of_answer hm.label
  choose kb hkb using fun i (h : i < msgs.length) ↦ born_of_answer (hm.answer i h)
  have hord := born_ordered (chainSpec T.fold) (rTriv T.fold) hf' hl hm.take_state kb hkb
  -- The bad round `j` has its message born at `kb j`.
  obtain ⟨j, hj, hrb⟩ := badHit_roundBad (badHit_instOf hbad)
  have hjl : j < msgs.length := by rw [hm.length, hsegs, segs_length_eq hslen]; exact hj
  -- The first honest commitment is a prefix of the transcript.
  obtain ⟨L1, L2, hlog, hA⟩ := hset st hst
  have hpre : LeanPcs.commitQueries L1 <+: Tr := by
    rw [hT, hlog, List.append_assoc, PcsUse.commitQueries_append]
    exact List.prefix_append _ _
  rcases hc1 : T.c1Of (answersOf (Tr.take (kb j hjl))) with _ | c1
  · -- Before it is read, round `j`'s message is born inside the first commitment.
    have hlenj : msgs[j].1.length = Spec.Chain.stateBytes + segLen T.fold j := by
      rw [hm.fst j hjl, List.length_append, hm.length_head hjl, hsegs, segs_getD_length hslen]
    have hn := lt_of_c1Of_none hA hpre hc hs hc1
    have hx : 40 ≤ msgs[j].1.length := by rw [hlenj]; exact Nat.le_add_right _ _
    rcases j with _ | j
    · exact not_born_in_setup hA hpre hc hf (hkb 0 hjl) hn hx hl (hm.take_state 0 hjl)
    · exact not_born_in_setup hA hpre hc hf (hkb _ hjl) hn hx (hkb j (by omega)) (hm.take_state _ hjl)
  -- Once read, it is the first honest commitment, and round `j`'s answer is in `BadAt2 j`.
  have e1 : c1 = st.fixed := by
    have h1 : T.c1Of (answersOf Tr) = some c1 :=
      honestCommitOf_mono (fun x v hx ↦ PcsUse.answersOf_take_end hs hx) hc1
    have h2 : T.c1Of (answersOf Tr) = some st.fixed := hA.1 Tr _ hpre hc hs
    rw [h2] at h1
    exact (Option.some.inj h1).symm
  subst e1
  have hlogT : LeanPcs.commitQueries v.1.2 = Tr.take (LeanPcs.commitQueries v.1.2).length := by
    rw [hT, PcsUse.commitQueries_append]
    exact (List.take_left' rfl).symm
  have htc : (LeanPcs.commitQueries v.1.2).length ≤ Tr.length := by
    rw [hT, PcsUse.commitQueries_append, List.length_append]
    omega
  have hkn : ∀ i (hi : i < msgs.length), i ≤ j → kb i hi ≤ kb j hjl := fun i hi hij ↦ by
    rcases Nat.lt_or_eq_of_le hij with h | rfl
    exacts [((hord j hjl).2 i h).le, le_rfl]
  obtain ⟨hshW, hshQ⟩ := shapes_instanceAt hN ⟨st.fixed, default, []⟩
  refine not_bad_of_born' hf (hkb j hjl) (Or.inl ⟨j, hj, by simp, c.seedMsg, msgs.take j, ?_, st.fixed,
    by rw [lookupEval_digests]; exact hc1, P, ?_, wordsList (T.instOf st.fixed) W Q (j + 1), ?_, ?_⟩)
  · rw [List.dropLast_concat]
    exact walk_eq (chainSpec T.fold) (rTriv T.fold) hf' hl hm.take_state kb hkb (hord j hjl).1 j hjl (hord j hjl).2
  · unfold labelInput
    rw [hseed, drop_label _ _ _ (length_iv _)]
    exact hP
  · rw [List.dropLast_concat, map_fst_take_succ hjl]
    exact forall₂_wordsList hf' hs hm hslen hsegs hcore kb hkb hjl hkn (hkb j hjl).lt.le hlogT htc hshW hshQ
      hW hQ
  · rw [List.dropLast_concat, map_fst_take_succ hjl]
    exact roundBad_wordsList ((hm.roundBad_iff hslen hsegs hjl).mpr hrb)

end Chain.Target

end
