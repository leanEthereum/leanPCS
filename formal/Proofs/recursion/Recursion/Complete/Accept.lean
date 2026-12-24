module

public import Recursion.Complete.Post
public import Membership.Completeness.Frame
public import Recursion.End

/-!
# The honest frame is accepted at any permutation, off a degenerate `α`

At a function `g` for the permutation (`honest_accepts`): π1's proof made with π1's recorded graph returning its
claims, and π2's proof made, the traced frame check at `g` draws a head, and unless its `α` is degenerate
(`Pi2.Complete.alphaBad`) it accepts. π2's honest witness holds π2's relation and its reads are π1's claims' hashes
(`Pi2.Complete.WitnessFacts`); the verifier's reduction of the stream, which the prover ran, has claims that hold on the
committed words (`Pi2.Complete.AlgebraFacts`); so the statement π2's contract returns is `pcs_statement` of π1's three
claims and π2's three, and each opening is accepted (π1's by `Pi1Honest`, π2's as leanPCS's honest openings).
-/

@[expose] public section

namespace Recursion.Complete

open Spec Spec.Pi2 LeanVM.Parameters LeanVM.Semantics Recursion.Natural
open Security.Recursion

/-! ## The frame's bytes -/

/-- **A frame with a 32-byte key and message parses back**: its PIOP input and its statement. -/
theorem frame_parse32 {rc : Frame.ResolvedClaim} {S tr : Bytes} (hk : rc.key.length = 32) (hm : rc.msg.length = 32)
    (hz : rc.key.any (· != 0) = true) (hS : S.length = 40) :
    Frame.piopInput (Frame.proofFrame rc S tr) = some (rc.bytes ++ tr) ∧
      Frame.statement (Frame.proofFrame rc S tr) = some S := by
  have hb : rc.bytes = 32 :: 32 :: (rc.key ++ rc.msg) := by
    simp [Frame.ResolvedClaim.bytes, hk, hm]
  have hst : Frame.proofStart (Frame.proofFrame rc S tr) = some 66 := by
    unfold Frame.proofFrame
    rw [hb]
    simp only [Frame.proofStart, List.cons_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
      List.length_append, hk, hm, Frame.statementLen, Frame.h40Bytes, hS]
    have h32 : (32 : UInt8).toNat = 32 := rfl
    rw [List.append_assoc, List.append_assoc, h32, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega), hz]
    simp [Frame.keyLengths]
  have hlen : (rc.bytes).length = 66 := by rw [hb]; simp [hk, hm]
  refine ⟨?_, ?_⟩
  · simp only [Frame.piopInput, hst, Option.bind_eq_bind, Option.bind_some]
    unfold Frame.proofFrame
    rw [show 66 + Frame.statementLen = (rc.bytes ++ S).length by simp [hlen, hS, Frame.statementLen, Frame.h40Bytes],
      List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
      ← List.append_assoc, List.drop_left]
    rfl
  · simp only [Frame.statement, hst, Option.bind_eq_bind, Option.bind_some]
    unfold Frame.proofFrame
    rw [← hlen, List.append_assoc, List.drop_left, List.take_append_of_le_length (by simp [hS, Frame.statementLen,
      Frame.h40Bytes]), List.take_of_length_le (by simp [hS, Frame.statementLen, Frame.h40Bytes])]
    rfl

/-- **The frame's resolved claim of a choice in scope**: a 32-byte key naming a nonzero address, the public input,
`66` bytes, π2's (`publicInputOf`). -/
theorem claimOf_facts {choice : CompletenessChoice} (hpi : choice.publicInput.length = 32)
    (ha : choice.address.length = Frame.piopBytes) (hz : choice.address.any (· != 0) = true) :
    (claimOf choice).key.length = 32 ∧ (claimOf choice).msg.length = 32 ∧
      (claimOf choice).key.any (· != 0) = true ∧ (claimOf choice).bytes.length = claimBytesLen ∧
      Spec.Pi2.publicInputOf (claimOf choice).bytes = some choice.publicInput := by
  have hk : (claimOf choice).key.length = 32 := by simp [claimOf, Frame.emptyKey, ha, Frame.piopBytes]
  have hkz : (claimOf choice).key.any (· != 0) = true := by simp only [claimOf, Frame.emptyKey, List.any_append, hz,
    Bool.true_or]
  have hb : (claimOf choice).bytes = 32 :: 32 :: ((claimOf choice).key ++ choice.publicInput) := by
    simp [Frame.ResolvedClaim.bytes, claimOf, hpi, Frame.emptyKey, ha, Frame.piopBytes]
  have hl : (claimOf choice).bytes.length = claimBytesLen := by
    rw [hb]; simp [hk, hpi, claimBytesLen, keyBytes, msgBytes]
  refine ⟨hk, hpi, hkz, hl, ?_⟩
  rw [hb]
  unfold Spec.Pi2.publicInputOf
  simp only
  split_ifs with hc
  · simp [keyBytes, hk]
  · exfalso
    apply hc
    refine ⟨by rw [← hb]; exact hl, rfl, rfl, ?_⟩
    simp [slice, claimOf, Frame.emptyKey, ha, Frame.piopBytes, keyBytes]

/-! ## The honest prover's parts -/

section Id

variable (π : KeccakState → Id KeccakState)

/-- **A proof the honest prover makes on a witness**: its stream, the verifier's reduction, the setup committed again,
the three openings. -/
theorem proveWitness_some {inst : Instance} {claim reads : Bytes} {w : Array K} {proof : Spec.Pi2.Proof}
    (h : Id.run (proveWitnessWith π inst claim reads w) = some proof) :
    ∃ stream wCom qCom reduced sCom pw ps pq,
      Id.run (streamWith π inst claim reads w) = some (stream, wCom, qCom) ∧
      Id.run (inst.verifyWith π claim stream) = some reduced ∧
      Id.run (LeanPcs.Prover.commit π inst.circuit.setupShape (setupWords inst.circuit)) = some sCom ∧
      Id.run (LeanPcs.Prover.prove π wCom (Membership.toPoint _ reduced.witness.1)) = some pw ∧
      Id.run (LeanPcs.Prover.prove π sCom (Membership.toPoint _ reduced.setup.1)) = some ps ∧
      Id.run (LeanPcs.Prover.prove π qCom (Membership.toPoint _ reduced.quotient.1)) = some pq ∧
      proof = ⟨stream, ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩ := by
  unfold proveWitnessWith at h
  simp only [Id.run_bind] at h
  split at h
  · rename_i stream wCom qCom h1
    simp only [Id.run_bind] at h
    split at h
    · rename_i reduced h2
      simp only [Id.run_bind] at h
      split at h
      · rename_i sCom h3
        simp only [Id.run_bind] at h
        split at h
        · rename_i pw h4
          simp only [Id.run_bind] at h
          split at h
          · rename_i ps h5
            simp only [Id.run_bind] at h
            split at h
            · rename_i pq h6
              exact ⟨stream, wCom, qCom, reduced, sCom, pw, ps, pq, h1, h2, h3, h4, h5, h6,
                (Option.some.inj h).symm⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- **An honest opening of a claim that holds is accepted** on π2's claim bytes. -/
theorem verify_honest {n : ℕ} (hv : (⟨n, Frame.logInvRate⟩ : LeanPcs.Shape).Valid) {words : Vector K (2 ^ n)}
    {c : LeanPcs.Prover.Committed ⟨n, Frame.logInvRate⟩}
    (hc : Id.run (LeanPcs.Prover.commit π ⟨n, Frame.logInvRate⟩ words) = some c) (pt : List E) (hlen : pt.length = n)
    (value : E) (hval : value = (c.claimAt (Membership.toPoint n pt)).value) {op : Bytes}
    (hp : Id.run (LeanPcs.Prover.prove π c (Membership.toPoint n pt)) = some op) :
    Id.run (LeanPcs.verifyBytesWith π Frame.logInvRate
      (claimBytesOf (LeanPcs.digestBytes c.commitment.root) c.commitment.oodValue (pt, value)) op) = true := by
  subst hlen
  obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove π hv words hc _ hp
  have hcl : c.claimAt (Membership.toPoint pt.length pt) = ⟨⟨pt.toArray, by simp⟩, value⟩ := by
    rw [hval]
    unfold LeanPcs.Prover.Committed.claimAt
    rw [Membership.Completeness.toPoint_eq]
  rw [hcl] at hf
  rw [Pi2.Sound.claimBytesOf_eq (LeanPcs.digestBytes_length _), LeanPcs.digestOfBytes_digestBytes]
  rw [PcsUse.verifyBytesWith_claimBytes π hv]
  simp only [LeanPcs.verifyWith]
  show (LeanPcs.verifyFoldsWith (M := Id) π ⟨pt.length, Frame.logInvRate⟩ c.commitment
    ⟨⟨pt.toArray, by simp⟩, value⟩ op).isSome = true
  rw [hf]
  rfl

end Id

/-! ## Lists -/

/-- Lists of `k`-byte strings (`0 < k`) with one concatenation are one. -/
theorem eq_of_flatten_eq {k : ℕ} (hk : 0 < k) :
    ∀ {L M : List Bytes}, (∀ x ∈ L, x.length = k) → (∀ x ∈ M, x.length = k) → L.flatten = M.flatten → L = M
  | [], [], _, _, _ => rfl
  | [], y :: M, _, hM, h => by
    have := congrArg List.length h
    simp [hM y (by simp)] at this
    omega
  | x :: L, [], hL, _, h => by
    have := congrArg List.length h
    simp [hL x (by simp)] at this
    omega
  | x :: L, y :: M, hL, hM, h => by
    simp only [List.flatten_cons] at h
    have hx := hL x (by simp)
    have hy := hM y (by simp)
    have hxy : x = y := by
      have := congrArg (List.take k) h
      rwa [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega), List.take_of_length_le (by omega)] at this
    subst hxy
    rw [eq_of_flatten_eq hk (fun z hz ↦ hL z (by simp [hz])) (fun z hz ↦ hM z (by simp [hz]))
      (List.append_cancel_left h)]

/-! ## The honest frame -/

/-- A claim at a list's point is the words' multilinear extension there. -/
theorem claimAt_value {n : ℕ} (c : LeanPcs.Prover.Committed ⟨n, Frame.logInvRate⟩) (pt : List E)
    (h : pt.length = n) :
    (c.claimAt (Membership.toPoint n pt)).value =
      LeanVM.Protocol.Verifier.multilinearEval (c.words.toList.map ofK) pt := by
  subst h
  unfold LeanPcs.Prover.Committed.claimAt
  rw [Membership.Completeness.toPoint_eq]
  rfl

/-- A shape of `n` variables, `16 ≤ n ≤ 32`, at leanPCS's rate, is valid. -/
theorem shape_valid {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) : (⟨n, Frame.logInvRate⟩ : LeanPcs.Shape).Valid :=
  ⟨h1, h2, by simp [Frame.logInvRate], by simp [Frame.logInvRate]⟩

/-- **The honest frame is accepted at a function, off a degenerate `α`**: at `g`, π2's setup commitment `g`'s honest
one, a choice in scope, π1's proof made (π1's Fiat–Shamir Keccak-f[1600]) with π1's recorded graph returning its
claims, π2's proof made: the traced frame check draws a head, and accepts unless its `α` is in `alphaBad`. -/
theorem honest_accepts {F : Fold} (hw : Pi2.Complete.WitnessFacts F) (ha : AlgebraClaims F)
    (hwz : WitnessNonzero F) (hp : Pi1Honest) (hd : Deployed F) {d : Spec.Recursion.Deployment} (hdd : d ∈ deployments F)
    (g : KeccakState → KeccakState) (program : Spec.KeccakVm.Program) (st : Setup)
    {sc : LeanPcs.Prover.Committed (circuitAt d st.pi1).setupShape}
    (hsc : Id.run (LeanPcs.Prover.commit (M := Id) g (circuitAt d st.pi1).setupShape
      (setupWords (circuitAt d st.pi1))) = some sc) (hst : sc.commitment = st.pi2)
    {choice : CompletenessChoice} (hv : choice.Valid d program) {pi1 : Spec.Pi1.Proof}
    (h1 : Id.run (Spec.Pi1.proveWith (m := Id) keccakPerm g d.pi1Shape programIv program choice.publicInput
      choice.witness) = some pi1) (hf : pi1FailsOf d st choice pi1 = false) {pi2 : Spec.Pi2.Proof}
    (h2 : Id.run (Spec.Pi2.proveWith (m := Id) g (instanceAt d st) (planAt d.fold d.pi1Shape programIv st.pi1)
      (claimOf choice).bytes pi1.stream) = some pi2) :
    ∃ head, (Id.run (checkTWith (m := Id) g d st (frameOf choice pi1 pi2))).1 = some head ∧
      (head.alpha ∉ Pi2.Complete.alphaBad (instanceAt d st).circuit →
        (Id.run (checkTWith (m := Id) g d st (frameOf choice pi1 pi2))).2 = true) := by
  obtain ⟨hpi, -, -, haddr, hnz⟩ := hv
  set pi1Claims := pi1.openings.map Prod.fst with hpc
  obtain ⟨hl3, hop1⟩ := hp.accepted g d.pi1Shape (pi1Shape_mem hdd) programIv program choice.publicInput choice.witness pi1 h1
  have hgraph : (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)
      choice.publicInput pi1.stream = some pi1Claims := by
    unfold pi1FailsOf at hf
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
    exact hf.2
  obtain ⟨hcalls, hreads, hholds, hsat, hsig⟩ := hw d hdd st.pi1 choice.publicInput pi1.stream pi1Claims hpi hgraph
  set inst := instanceAt d st with hinst
  set plan := planAt d.fold d.pi1Shape programIv st.pi1 with hplan
  set w := plan.witness (plan.words choice.publicInput pi1.stream) with hwd
  set reads := plan.reads w with hrd
  have hc1 : inst.pi1Calls = [] := hcalls
  obtain ⟨hk, hm, hkz, hcl, hpo⟩ := claimOf_facts hpi haddr hnz
  set claim := (claimOf choice).bytes with hclaim
  -- π2's proof, unfolded
  have h2' : Id.run (proveWitnessWith (m := Id) g inst claim reads w) = some pi2 := by
    unfold Spec.Pi2.proveWith at h2
    rw [hpo] at h2
    exact h2
  obtain ⟨stream, wCom, qCom, reduced, sCom, pw, ps, pq, hstr, hver, hsCom, hpw, hps, hpq, rfl⟩ :=
    proveWitness_some g h2'
  -- the verifier's head
  obtain ⟨head, hT⟩ : ∃ head, Id.run (verifyTWith (m := Id) g inst claim stream) = some (head, reduced) := by
    have e := verifyWith_eq (m := Id) g inst claim stream
    rw [e] at hver
    rcases hvt : Id.run (verifyTWith (m := Id) g inst claim stream) with _ | ⟨hd', r'⟩
    · rw [Id.run_map, hvt] at hver; cases hver
    · rw [Id.run_map, hvt] at hver
      cases hver
      exact ⟨hd', rfl⟩
  have hhead := headOf_of_verifyT g hT
  obtain ⟨publicInput', s₁, s₂, hpo', hrun1, hrun2⟩ := verifyT_parts g hT
  rw [hpo] at hpo'
  cases hpo'
  have hfold : inst.spec.fold = F := hd.fold d hdd st.pi1
  have hfacts : Pi2.Sound.Facts inst := hd.facts d hdd st
  have hhs := post_tailWith g inst.spec head _ _ _ hrun2
  obtain ⟨hhl, hh40⟩ := post_headWith g inst.spec _ _ _ _ hrun1
  have hreads3 : inst.spec.reads = List.replicate 3 .hash := hd.reads d hdd st.pi1
  rw [hreads3] at hhl
  simp only [List.filter_replicate, beq_self_eq_true, ↓reduceIte, List.length_replicate] at hhl
  -- the frame
  set pi2Claims := (((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]).map Prod.fst
  have hS := Membership.Completeness.pcsStatement_length (fun x ↦ keccakF1600 x) (pi1Claims ++ pi2Claims)
  have hparse := frame_parse32 (S := Frame.pcsStatement (pi1Claims ++ pi2Claims)) (tr := stream) hk hm hkz hS
  have htake : (claim ++ stream).take claimBytesLen = claim := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hdrop : (claim ++ stream).drop claimBytesLen = stream := by
    rw [← hcl]; exact List.drop_left
  have hcheck : Id.run (checkTWith (m := Id) g d st (frameOf choice pi1 ⟨stream, ((inst.claims reduced).drop
      inst.pi1Calls.length).zip [pw, ps, pq]⟩)) =
      if statementOf inst reduced = Frame.pcsStatement (pi1Claims ++ pi2Claims) then
        (some head, Id.run (Frame.blockProvesWith (m := Id) g (fun c ↦ pure (Frame.pcsStatement c))
          (Frame.pcsStatement (pi1Claims ++ pi2Claims)) (pi1.openings ++ ((inst.claims reduced).drop
            inst.pi1Calls.length).zip [pw, ps, pq])))
      else (some head, false) := by
    unfold checkTWith frameOf
    simp only
    rw [hparse.1, hparse.2]
    simp only [Id.run_bind]
    rw [htake, hdrop, hT]
    simp only
    split <;> rfl
  refine ⟨head, by rw [hcheck]; split <;> rfl, fun halpha ↦ ?_⟩
  -- the algebra
  have hlen1 : pi1Claims.length = 3 := by rw [hpc, List.length_map, hl3]
  have hrl : reads.length = 120 := by
    rw [hreads, Recursion.Reduce.length_flatten_claimHash, hlen1]
  have hreads3' : inst.spec.reads = [.hash, .hash, .hash] := hreads3
  have hrow : inst.spec.logRow = Pi2.Sound.foldLogRow F := hd.logRow d hdd st.pi1
  have hdiag : Pi2.Sound.blockCheck F inst.circuit = true := hd.blockDiag d hdd st.pi1
  obtain ⟨hwr, hwo, hqr, hqo, hhash, hwl, hwv, hsl, hsv, hql, hqv⟩ :=
    ha inst g claim reads w choice.publicInput stream wCom qCom head hfold hfacts hpo hreads3' hrow hdiag hrl hsig
      hholds hsat (fun hb ↦ hwz hb d hdd st.pi1 choice.publicInput pi1.stream pi1Claims hpi hgraph) hstr hhead halpha
      reduced hver
  obtain ⟨⟨ww, hwc⟩, ⟨qw, hqc⟩⟩ := streamWith_commits g hstr
  -- π2's claims and the hashes
  have hcl3 : inst.claims reduced = [claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness,
      claimBytesOf (LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup,
      claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient] := by
    simp [Instance.claims, hc1]
  have hp2 : pi2Claims = inst.claims reduced := by simp [pi2Claims, hcl3, hc1]
  have hhashes : reduced.hashes = pi1Claims.map Frame.claimHash := by
    refine eq_of_flatten_eq (k := 40) (by norm_num) (fun x hx ↦ hh40 x (hhs ▸ hx))
      Recursion.Reduce.claimHash_length_mem ?_
    rw [hhash, hhs, hhl, ← hreads, List.take_of_length_le (by omega)]
  have hstmt : statementOf inst reduced = Frame.pcsStatement (pi1Claims ++ pi2Claims) := by
    rw [statementOf, hhashes, hp2, Frame.pcsStatement_eq, List.map_append]
    rfl
  rw [hcheck]
  simp only [hstmt, ↓reduceIte]
  -- the openings
  have hvw : (⟨(stackVars inst.circuit.logN).1, Frame.logInvRate⟩ : LeanPcs.Shape).Valid :=
    shape_valid (by simp only [stackVars, minLogStack]; omega)
      (by have := hfacts.logN_le; simp only [stackVars, minLogStack]; omega)
  have hvq : (⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩ : LeanPcs.Shape).Valid :=
    shape_valid (by simp only [stackVars, minLogStack]; omega)
      (by have := hfacts.logN_le; simp only [stackVars, minLogStack]; omega)
  have hvs : (⟨(stackVars inst.circuit.logN).2.2, Frame.logInvRate⟩ : LeanPcs.Shape).Valid :=
    shape_valid (by simp only [stackVars, minLogStack]; omega)
      (by have := hfacts.logN_le; simp only [stackVars, minLogStack]; omega)
  have hsCom' : Id.run (LeanPcs.Prover.commit (M := Id) g (circuitAt d st.pi1).setupShape
      (setupWords (circuitAt d st.pi1))) = some sCom := hsCom
  have hscs : sCom = sc := Option.some.inj (hsCom'.symm.trans hsc)
  subst hscs
  have hsw := Membership.Completeness.commit_words_id g hsc
  have ow : Id.run (LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate
      (claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness) pw) = true := by
    rw [hwr, hwo]
    exact verify_honest g hvw hwc reduced.witness.1 hwl reduced.witness.2 hwv hpw
  have oq : Id.run (LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate
      (claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient) pq) = true := by
    rw [hqr, hqo]
    exact verify_honest g hvq hqc reduced.quotient.1 hql reduced.quotient.2 hqv hpq
  have os : Id.run (LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate
      (claimBytesOf (LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup) ps) = true := by
    have hset : inst.setup = sCom.commitment := hst.symm
    rw [hset]
    refine verify_honest g hvs hsc reduced.setup.1 hsl reduced.setup.2 ?_ hps
    have hca := claimAt_value (n := (stackVars inst.circuit.logN).2.2) sCom reduced.setup.1 hsl
    rw [hca, hsw]
    exact hsv
  have wf : ∀ (root : Bytes) (ood : E) (c : Spec.Pi2.Claim) (n : ℕ), root.length = 40 → c.1.length = n →
      (⟨n, Frame.logInvRate⟩ : LeanPcs.Shape).Valid → Frame.wellFormed (claimBytesOf root ood c) = true := by
    intro root ood c n hr hn hvn
    subst hn
    rw [Pi2.Sound.claimBytesOf_eq hr]
    exact Membership.Completeness.wellFormed_claimBytes hvn _ _
  have hwrl : reduced.witnessRoot.length = 40 := by rw [hwr]; exact LeanPcs.digestBytes_length _
  have hqrl : reduced.quotientRoot.length = 40 := by rw [hqr]; exact LeanPcs.digestBytes_length _
  set cw := claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness
  set cs := claimBytesOf (LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup
  set cq := claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient
  set L := pi1.openings ++ [(cw, pw), (cs, ps), (cq, pq)] with hL
  have hver' : ∀ a b, (a, b) ∈ L → Id.run (LeanPcs.verifyBytesWith (M := Id) g Frame.logInvRate a b) = true := by
    intro a b ho
    rcases List.mem_append.mp ho with ho | ho
    · exact (hop1 _ ho).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at ho
      rcases ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ow
      · exact os
      · exact oq
  have hwf' : (L.map Prod.fst).all Frame.wellFormed = true := by
    rw [List.all_eq_true]
    intro c hc
    rw [hL, List.map_append, List.mem_append] at hc
    rcases hc with hc | hc
    · obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
      exact (hop1 o ho).1
    · simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact wf _ _ _ _ hwrl hwl hvw
      · exact wf _ _ _ _ (LeanPcs.digestBytes_length _) hsl hvs
      · exact wf _ _ _ _ hqrl hql hvq
  have hlen' : (L.map Prod.fst).length = 6 := by simp [hL, hl3]
  have hfst : L.map Prod.fst = pi1Claims ++ pi2Claims := by
    rw [hp2, hcl3, hL, List.map_append, hpc]
    rfl
  have hops : pi1.openings ++ ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq] = L := by
    rw [hcl3, hc1, hL]
    rfl
  rw [hops]
  unfold Frame.blockProvesWith
  simp only [Id.run_bind, Id.run_pure, hfst]
  rw [← hfst, hwf', hlen']
  simp only [Frame.maxPcsClaimsPerStatement, beq_self_eq_true, Bool.and_true]
  simpa using hver'

end Recursion.Complete

/-- info: 'Recursion.Complete.honest_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Recursion.Complete.honest_accepts

end
