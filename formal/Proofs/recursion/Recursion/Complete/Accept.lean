module

public import Recursion.Complete.Post
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest
public import Recursion.End
public import Recursion.Complete.Trace
import Pi2.Sound.Claims
import PcsUse.Claim
import LeanPcs.Complete.Deterministic
import LeanPcs.OpenPruned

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

open Spec Spec.Pi2 Spec.Field Spec.Keccak Spec.LeanIsa Recursion.Natural LeanPcs.Field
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
structure ClaimFacts (choice : CompletenessChoice) : Prop where
  keyLen : (claimOf choice).key.length = 32
  msgLen : (claimOf choice).msg.length = 32
  keyNonzero : (claimOf choice).key.any (· != 0) = true
  bytesLen : (claimOf choice).bytes.length = claimBytesLen
  publicInput : Spec.Pi2.publicInputOf (claimOf choice).bytes = some choice.publicInput

theorem claimOf_facts {choice : CompletenessChoice} (hpi : choice.publicInput.length = 32)
    (ha : choice.address.length = Frame.piopBytes) (hz : choice.address.any (· != 0) = true) :
    ClaimFacts choice := by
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
      Id.run (Spec.LeanPcs.Prover.commit π inst.circuit.setupShape (setupWords inst.circuit)) = some sCom ∧
      Id.run (Spec.LeanPcs.Prover.prove π wCom (Membership.toPoint _ reduced.witness.1)) = some pw ∧
      Id.run (Spec.LeanPcs.Prover.prove π sCom (Membership.toPoint _ reduced.setup.1)) = some ps ∧
      Id.run (Spec.LeanPcs.Prover.prove π qCom (Membership.toPoint _ reduced.quotient.1)) = some pq ∧
      proof = ⟨stream, ((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]⟩ := by
  unfold proveWitnessWith at h
  simp only [Id.run_bind] at h
  split at h
  next stream wCom qCom h1 =>
    simp only [Id.run_bind] at h
    split at h
    next reduced h2 =>
      simp only [Id.run_bind] at h
      split at h
      next sCom h3 =>
        simp only [Id.run_bind] at h
        split at h
        next pw h4 =>
          simp only [Id.run_bind] at h
          split at h
          next ps h5 =>
            simp only [Id.run_bind] at h
            split at h
            next pq h6 =>
              exact ⟨stream, wCom, qCom, reduced, sCom, pw, ps, pq, h1, h2, h3, h4, h5, h6,
                (Option.some.inj h).symm⟩
            · simp at h
          · simp at h
        · simp at h
      · simp at h
    · simp at h
  · simp at h

/-- **An honest opening of a claim that holds is accepted** on π2's claim bytes. -/
theorem verify_honest {n : ℕ} (hv : (⟨n, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) {words : Vector K (2 ^ n)}
    {c : Spec.LeanPcs.Prover.Committed ⟨n, Frame.logInvRate⟩}
    (hc : Id.run (Spec.LeanPcs.Prover.commit π ⟨n, Frame.logInvRate⟩ words) = some c) (pt : List E) (hlen : pt.length =
      n)
    (value : E) (hval : value = (c.claimAt (Membership.toPoint n pt)).value) {op : Bytes}
    (hp : Id.run (Spec.LeanPcs.Prover.prove π c (Membership.toPoint n pt)) = some op) :
    Id.run (Spec.LeanPcs.verifyBytesWith π Frame.logInvRate
      (claimBytesOf (Spec.LeanPcs.digestBytes c.commitment.root) c.commitment.oodValue (pt, value)) op) = true := by
  subst hlen
  obtain ⟨folds, hf⟩ := LeanPcs.Complete.verifyFoldsWith_prove π hv words hc _ hp
  have hcl : c.claimAt (Membership.toPoint pt.length pt) = ⟨⟨pt.toArray, by simp⟩, value⟩ := by
    rw [hval]
    unfold Spec.LeanPcs.Prover.Committed.claimAt
    rw [PcsUse.Honest.toPoint_eq]
  rw [hcl] at hf
  rw [Pi2.Sound.claimBytesOf_eq (LeanPcs.digestBytes_length _), LeanPcs.digestOfBytes_digestBytes]
  rw [PcsUse.verifyBytesWith_claimBytes π hv]
  simp only [Spec.LeanPcs.verifyWith]
  show (Spec.LeanPcs.verifyFoldsWith (M := Id) π ⟨pt.length, Frame.logInvRate⟩ c.commitment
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
theorem claimAt_value {n : ℕ} (c : Spec.LeanPcs.Prover.Committed ⟨n, Frame.logInvRate⟩) (pt : List E)
    (h : pt.length = n) :
    (c.claimAt (Membership.toPoint n pt)).value =
      Spec.Verifier.multilinearEval (c.words.toList.map ofK) pt := by
  subst h
  unfold Spec.LeanPcs.Prover.Committed.claimAt
  rw [PcsUse.Honest.toPoint_eq]
  rfl

/-- A shape of `n` variables, `16 ≤ n ≤ 32`, at leanPCS's rate, is valid. -/
theorem shape_valid {n : ℕ} (h1 : 16 ≤ n) (h2 : n ≤ 32) : (⟨n, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid :=
  ⟨h1, h2, by simp [Frame.logInvRate], by simp [Frame.logInvRate]⟩

/-- **π2's three stacked shapes are valid** (`W`'s, `Q`'s, the setup's) at an instance with `Facts`. -/
theorem stackShapes_valid {inst : Instance} (hf : Pi2.Sound.Facts inst) :
    (⟨(stackVars inst.circuit.logN).1, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid ∧
      (⟨(stackVars inst.circuit.logN).2.1, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid ∧
      (⟨(stackVars inst.circuit.logN).2.2, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid := by
  have := hf.logN_le
  refine ⟨shape_valid ?_ ?_, shape_valid ?_ ?_, shape_valid ?_ ?_⟩
  all_goals simp only [stackVars, minLogStack]; omega

/-- **A claim at a 40-byte root and a point of a valid shape's length is well-formed.** -/
theorem wellFormed_claimBytesOf {root : Bytes} (ood : E) {c : Spec.Pi2.Claim} {n : ℕ} (hr : root.length = 40)
    (hn : c.1.length = n) (hv : (⟨n, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) :
    Frame.wellFormed (claimBytesOf root ood c) = true := by
  subst hn
  rw [Pi2.Sound.claimBytesOf_eq hr]
  exact PcsUse.Honest.wellFormed_claimBytes hv _ _

/-- **The reduction's hashes are π1's claims' hashes**: three 40-byte hashes whose concatenation is the reads' first
120 bytes, the reads being π1's three claims' hashes. -/
theorem hashes_eq_claimHash {reduced : Reduced} {claims : List Bytes} {reads : Bytes} (hl : claims.length = 3)
    (hreads : reads = (claims.map Frame.claimHash).flatten) (h3 : reduced.hashes.length = 3)
    (h40 : ∀ x ∈ reduced.hashes, x.length = 40)
    (hhash : reduced.hashes.flatten = reads.take (40 * reduced.hashes.length)) :
    reduced.hashes = claims.map Frame.claimHash := by
  have hrl : reads.length = 120 := by rw [hreads, Recursion.Reduce.length_flatten_claimHash, hl]
  refine eq_of_flatten_eq (k := 40) (by norm_num) h40 Recursion.Reduce.claimHash_length_mem ?_
  rw [hhash, h3, ← hreads, List.take_of_length_le (by omega)]

section Honest

variable (π : KeccakState → Id KeccakState)

/-- **π2's verifier reduced is its traced verifier with a head**: a reduction by `verifyWith` is one by
`verifyTWith`, at some head. -/
theorem exists_verifyT_of_verify {inst : Instance} {claim stream : Bytes} {reduced : Reduced}
    (h : Id.run (inst.verifyWith π claim stream) = some reduced) :
    ∃ head, Id.run (verifyTWith π inst claim stream) = some (head, reduced) := by
  rw [verifyWith_eq π inst claim stream, Id.run_map] at h
  rcases hvt : Id.run (verifyTWith π inst claim stream) with _ | ⟨hd', r'⟩
  · rw [hvt] at h; cases h
  · rw [hvt] at h
    cases h
    exact ⟨hd', rfl⟩

/-- **The traced check of the honest frame**: for a choice in scope (a 32-byte public input, a nonzero address), π2's
transcript reduced by π2's traced verifier to `head, reduced`, the check draws `head` and returns the block's verdict
on π1's and π2's openings iff the returned statement is the frame's (`false` otherwise). -/
theorem checkT_frameOf (d : Spec.Recursion.Deployment) (st : Setup) {choice : CompletenessChoice}
    (hpi : choice.publicInput.length = 32) (ha : choice.address.length = Frame.piopBytes)
    (hz : choice.address.any (· != 0) = true) (pi1 : Spec.Pi1.Proof) (pi2 : Spec.Pi2.Proof) {head reduced}
    (hT : Id.run (verifyTWith π (instanceAt d st) (claimOf choice).bytes pi2.transcript) = some (head, reduced)) :
    Id.run (checkTWith π d st (frameOf choice pi1 pi2)) =
      if statementOf (instanceAt d st) reduced =
          Frame.pcsStatement (pi1.openings.map Prod.fst ++ pi2.openings.map Prod.fst) then
        (some head, Id.run (Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c))
          (Frame.pcsStatement (pi1.openings.map Prod.fst ++ pi2.openings.map Prod.fst))
          (pi1.openings ++ pi2.openings)))
      else (some head, false) := by
  obtain ⟨hk, hm, hkz, hcl, -⟩ := claimOf_facts hpi ha hz
  have hS : (Frame.pcsStatement (pi1.openings.map Prod.fst ++ pi2.openings.map Prod.fst)).length = 40 :=
    PcsUse.Honest.pcsStatement_length (fun x ↦ keccakF1600 x) _
  have hparse := frame_parse32 (tr := pi2.transcript) hk hm hkz hS
  unfold checkTWith frameOf
  simp only
  rw [hparse.1, hparse.2]
  simp only [Id.run_bind]
  rw [List.take_left' hcl, List.drop_left' hcl, hT]
  simp only
  split <;> rfl

/-- **A block of accepted openings proves their statement**: `1 ≤ k ≤ 16` openings, each claim well-formed and
accepted by leanPCS's verifier at `π`; the block proves `pcs_statement` of their claims. -/
theorem blockProves_of_accepted {L : List (Bytes × Bytes)} (h1 : 1 ≤ L.length)
    (h16 : L.length ≤ Frame.maxPcsClaimsPerStatement)
    (hL : ∀ o ∈ L, Frame.wellFormed o.1 = true ∧
      Id.run (Spec.LeanPcs.verifyBytesWith π Frame.logInvRate o.1 o.2) = true) :
    Id.run (Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c)) (Frame.pcsStatement (L.map Prod.fst))
      L) = true := by
  have hwf : (L.map Prod.fst).all Frame.wellFormed = true := List.all_eq_true.mpr fun c hc ↦ by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact (hL o ho).1
  unfold Frame.blockProvesWith
  simp only [Id.run_bind, Id.run_pure, hwf, List.length_map]
  simpa [h1, h16] using fun a b h ↦ (hL (a, b) h).2

/-- **π2's three honest openings are well-formed and accepted**: on the claims of a reduction of the honest stream
that hold on the committed words (`Pi2.Complete.HonestClaims`), `W`'s, the setup's and `Q`'s openings made by the honest
prover. -/
theorem pi2_openings_accepted {inst : Instance} (hf : Pi2.Sound.Facts inst) {claim reads : Bytes} {w : Array K}
    {stream : Bytes} {wCom qCom} (hstr : Id.run (streamWith π inst claim reads w) = some (stream, wCom, qCom))
    {reduced : Reduced} (hc : Pi2.Complete.HonestClaims inst reads wCom qCom reduced)
    {sCom : Spec.LeanPcs.Prover.Committed inst.circuit.setupShape}
    (hsc : Id.run (Spec.LeanPcs.Prover.commit π inst.circuit.setupShape (setupWords inst.circuit)) = some sCom)
    (hset : inst.setup = sCom.commitment) {pw ps pq : Bytes}
    (hpw : Id.run (Spec.LeanPcs.Prover.prove π wCom (Membership.toPoint _ reduced.witness.1)) = some pw)
    (hps : Id.run (Spec.LeanPcs.Prover.prove π sCom (Membership.toPoint _ reduced.setup.1)) = some ps)
    (hpq : Id.run (Spec.LeanPcs.Prover.prove π qCom (Membership.toPoint _ reduced.quotient.1)) = some pq) :
    ∀ o ∈ [(claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness, pw),
        (claimBytesOf (Spec.LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup, ps),
        (claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient, pq)],
      Frame.wellFormed o.1 = true ∧ Id.run (Spec.LeanPcs.verifyBytesWith π Frame.logInvRate o.1 o.2) = true := by
  obtain ⟨hwr, hwo, hqr, hqo, -, hwl, hwv, hsl, hsv, hql, hqv⟩ := hc
  obtain ⟨⟨ww, hwc⟩, ⟨qw, hqc⟩⟩ := streamWith_commits π hstr
  obtain ⟨hvw, hvq, hvs⟩ := stackShapes_valid hf
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · refine ⟨wellFormed_claimBytesOf _ (by rw [hwr]; exact LeanPcs.digestBytes_length _) hwl hvw, ?_⟩
    rw [hwr, hwo]
    exact verify_honest π hvw hwc reduced.witness.1 hwl reduced.witness.2 hwv hpw
  · refine ⟨wellFormed_claimBytesOf _ (LeanPcs.digestBytes_length _) hsl hvs, ?_⟩
    rw [hset]
    refine verify_honest π hvs hsc reduced.setup.1 hsl reduced.setup.2 ?_ hps
    rw [claimAt_value (n := (stackVars inst.circuit.logN).2.2) sCom reduced.setup.1 hsl,
      PcsUse.Honest.commit_words_id π hsc]
    exact hsv
  · refine ⟨wellFormed_claimBytesOf _ (by rw [hqr]; exact LeanPcs.digestBytes_length _) hql hvq, ?_⟩
    rw [hqr, hqo]
    exact verify_honest π hvq hqc reduced.quotient.1 hql reduced.quotient.2 hqv hpq

end Honest

/-- **The honest frame is accepted at a function, off a degenerate `α`**: at `g`, π2's setup commitment `g`'s honest
one, a choice in scope, π1's proof made (π1's Fiat–Shamir Keccak-f[1600]) with π1's recorded graph returning its
claims, π2's proof made: the traced frame check draws a head, and accepts unless its `α` is in `alphaBad`. -/
theorem honest_accepts {F : Fold} (hw : Pi2.Complete.WitnessFacts F) (ha : AlgebraClaims F)
    (hwz : WitnessNonzero F) (hp : Pi1Honest) (hd : Deployed F) {d : Spec.Recursion.Deployment}
    (hdd : d ∈ deployments F)
    (g : KeccakState → KeccakState) (program : Spec.KeccakVm.Program) (st : Setup)
    {sc : Spec.LeanPcs.Prover.Committed (circuitAt d st.pi1).setupShape}
    (hsc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (circuitAt d st.pi1).setupShape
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
  obtain ⟨hl3, hop1⟩ :=
      hp.accepted g d.pi1Shape (pi1Shape_mem hdd) programIv program choice.publicInput choice.witness pi1 h1
  have hgraph : (Spec.Pi1.record d.pi1Shape st.pi1).run (Spec.Pi1.contractIv d.pi1Shape programIv st.pi1)
      choice.publicInput pi1.stream = some (pi1.openings.map Prod.fst) := by
    unfold pi1FailsOf at hf
    simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hf
    exact hf.2
  obtain ⟨hcalls, hreads, hholds, hsat, hsig⟩ :=
    hw d hdd st.pi1 choice.publicInput pi1.stream _ hpi hgraph
  set inst := instanceAt d st
  set plan := planAt d.fold d.pi1Shape programIv st.pi1
  set w := plan.witness (plan.words choice.publicInput pi1.stream)
  set reads := plan.reads w
  have hc1 : inst.pi1Calls = [] := hcalls
  have hpo := (claimOf_facts hpi haddr hnz).publicInput
  -- π2's proof, unfolded, and the verifier's head
  have h2' : Id.run (proveWitnessWith (m := Id) g inst (claimOf choice).bytes reads w) = some pi2 := by
    unfold Spec.Pi2.proveWith at h2
    rw [hpo] at h2
    exact h2
  obtain ⟨stream, wCom, qCom, reduced, sCom, pw, ps, pq, hstr, hver, hsCom, hpw, hps, hpq, rfl⟩ :=
    proveWitness_some g h2'
  obtain ⟨head, hT⟩ := exists_verifyT_of_verify g hver
  obtain ⟨publicInput', s₁, s₂, hpo', hrun1, hrun2⟩ := verifyT_parts g hT
  rw [hpo] at hpo'
  cases hpo'
  have hfacts : Pi2.Sound.Facts inst := hd.facts d hdd st
  have hreads3 : inst.spec.reads = [.hash, .hash, .hash] := hd.reads d hdd st.pi1
  have hhs := post_tailWith g inst.spec head _ _ _ hrun2
  obtain ⟨hhl, hh40⟩ := post_headWith g inst.spec _ _ _ _ hrun1
  rw [hreads3] at hhl
  have hcheck := checkT_frameOf g d st hpi haddr hnz pi1 ⟨stream, ((inst.claims reduced).drop
    inst.pi1Calls.length).zip [pw, ps, pq]⟩ hT
  refine ⟨head, by rw [hcheck]; split <;> rfl, fun halpha ↦ ?_⟩
  -- the algebra: π2's claims hold on the committed words, its hashes are π1's claims'
  have hc := ha inst g (claimOf choice).bytes reads w choice.publicInput stream wCom qCom head
    (hd.fold d hdd st.pi1) hfacts hpo hreads3 (hd.logRow d hdd st.pi1) (hd.blockDiag d hdd st.pi1)
    (by rw [hreads, Recursion.Reduce.length_flatten_claimHash, List.length_map, hl3]) hsig hholds hsat
    (hwz d hdd st.pi1 choice.publicInput pi1.stream _ hpi hgraph) hstr
    (headOf_of_verifyT g hT) halpha reduced hver
  have hhashes : reduced.hashes = (pi1.openings.map Prod.fst).map Frame.claimHash :=
    hashes_eq_claimHash (by rw [List.length_map, hl3]) hreads (by rw [hhs, hhl]; rfl)
      (fun x hx ↦ hh40 x (hhs ▸ hx)) hc.2.2.2.2.1
  have hcl3 : inst.claims reduced = [claimBytesOf reduced.witnessRoot reduced.witnessOod reduced.witness,
      claimBytesOf (Spec.LeanPcs.digestBytes inst.setup.root) inst.setup.oodValue reduced.setup,
      claimBytesOf reduced.quotientRoot reduced.quotientOod reduced.quotient] := by
    simp [Instance.claims, hc1]
  have hstmt : statementOf inst reduced = Frame.pcsStatement (pi1.openings.map Prod.fst ++
      (((inst.claims reduced).drop inst.pi1Calls.length).zip [pw, ps, pq]).map Prod.fst) := by
    rw [statementOf, hhashes, Frame.pcsStatement_eq, List.map_append, hc1, hcl3]
    rfl
  rw [hcheck, ite_eq_left hstmt]
  -- the openings: π1's (`Pi1Honest`) and π2's
  have hscs : sCom = sc := Option.some.inj (hsCom.symm.trans hsc)
  subst hscs
  have h2o := pi2_openings_accepted g hfacts hstr hc hsCom hst.symm hpw hps hpq
  rw [hc1, hcl3, ← List.map_append]
  refine blockProves_of_accepted g ?_ ?_ fun o ho ↦ ?_
  · simp
  · simp [hl3, Frame.maxPcsClaimsPerStatement]
  · rcases List.mem_append.mp ho with ho | ho
    · exact hop1 o ho
    · exact h2o o ho
end Recursion.Complete

end
