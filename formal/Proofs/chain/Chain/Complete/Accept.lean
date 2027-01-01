module

public import Chain.Complete.Trace
public import Chain.Complete.Iface
public import Chain.Complete.Post
public import Base.Ntt.Basis
public import Base.Ntt.Transform
public import PcsUse.Honest
public import Chain.ClaimHashes
import Chain.Bridge
import Pi2.Sound.Claims
import PcsUse.Claim
import LeanPcs.Complete.Deterministic
import LeanPcs.OpenPruned

/-!
# The honest frame is accepted at any permutation, off a degenerate `α`

The frame's bytes parse back (`frame_parse32`), its hashes are the claims' (`hashes_eq_claimHash`), and π2's honest
openings are accepted (`pi2_openings_accepted`). At a function for the permutation, the frame check accepts the honest
frame unless its `α` is degenerate (`honest_accepts`).
-/

open LeanPCS

@[expose] public section

open Security

namespace Chain.Complete

section

open Spec Spec.Pi2 Spec.Field Spec.Keccak Spec.LeanIsa LeanPcs.Field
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
      proof = ⟨stream, ((inst.claims reduced).drop inst.innerCalls.length).zip [pw, ps, pq]⟩ := by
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
      (claimBytesOf (Spec.LeanPcs.digestBytes c.commitment.root) (pt, value)) op) = true := by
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
theorem wellFormed_claimBytesOf {root : Bytes} {c : Spec.Pi2.Claim} {n : ℕ} (hr : root.length = 40)
    (hn : c.1.length = n) (hv : (⟨n, Frame.logInvRate⟩ : Spec.LeanPcs.Shape).Valid) :
    Frame.wellFormed (claimBytesOf root c) = true := by
  subst hn
  rw [Pi2.Sound.claimBytesOf_eq hr]
  exact PcsUse.Honest.wellFormed_claimBytes hv _ _

/-- **The reduction's hashes are the claims' hashes**: three 40-byte hashes whose concatenation is the reads' first
120 bytes, the reads being three claims' hashes. -/
theorem hashes_eq_claimHash {reduced : Reduced} {claims : List Bytes} {reads : Bytes} (hl : claims.length = 3)
    (hreads : reads = (claims.map Frame.claimHash).flatten) (h3 : reduced.hashes.length = 3)
    (h40 : ∀ x ∈ reduced.hashes, x.length = 40)
    (hhash : reduced.hashes.flatten = reads.take (40 * reduced.hashes.length)) :
    reduced.hashes = claims.map Frame.claimHash := by
  have hrl : reads.length = 120 := by rw [hreads, Chain.length_flatten_claimHash, hl]
  refine eq_of_flatten_eq (k := 40) (by norm_num) h40 Chain.claimHash_length_mem ?_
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

/-- **A block of accepted openings proves their statement**: `1 ≤ k ≤ 64` openings, each claim well-formed and
accepted by leanPCS's verifier at `π`; the block proves `pcs_statement` of their claims. -/
theorem blockProves_of_accepted {L : List (Bytes × Bytes)} (h1 : 1 ≤ L.length)
    (hk : L.length ≤ Frame.maxPcsClaimsPerStatement)
    (hL : ∀ o ∈ L, Frame.wellFormed o.1 = true ∧
      Id.run (Spec.LeanPcs.verifyBytesWith π Frame.logInvRate o.1 o.2) = true) :
    Id.run (Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c)) (Frame.pcsStatement (L.map Prod.fst))
      L) = true := by
  have hwf : (L.map Prod.fst).all Frame.wellFormed = true := List.all_eq_true.mpr fun c hc ↦ by
    obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hc
    exact (hL o ho).1
  unfold Frame.blockProvesWith
  simp only [Id.run_bind, Id.run_pure, hwf, List.length_map]
  simpa [h1, hk] using fun a b h ↦ (hL (a, b) h).2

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
    ∀ o ∈ [(claimBytesOf reduced.witnessRoot reduced.witness, pw),
        (claimBytesOf (Spec.LeanPcs.digestBytes inst.setup.root) reduced.setup, ps),
        (claimBytesOf reduced.quotientRoot reduced.quotient, pq)],
      Frame.wellFormed o.1 = true ∧ Id.run (Spec.LeanPcs.verifyBytesWith π Frame.logInvRate o.1 o.2) = true := by
  obtain ⟨hwr, hqr, -, hwl, hwv, hsl, hsv, hql, hqv⟩ := hc
  obtain ⟨⟨ww, hwc⟩, ⟨qw, hqc⟩⟩ := streamWith_commits π hstr
  obtain ⟨hvw, hvq, hvs⟩ := stackShapes_valid hf
  intro o ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · refine ⟨wellFormed_claimBytesOf (by rw [hwr]; exact LeanPcs.digestBytes_length _) hwl hvw, ?_⟩
    rw [hwr]
    exact verify_honest π hvw hwc reduced.witness.1 hwl reduced.witness.2 hwv hpw
  · refine ⟨wellFormed_claimBytesOf (LeanPcs.digestBytes_length _) hsl hvs, ?_⟩
    rw [hset]
    refine verify_honest π hvs hsc reduced.setup.1 hsl reduced.setup.2 ?_ hps
    rw [claimAt_value (n := (stackVars inst.circuit.logN).2.2) sCom reduced.setup.1 hsl,
      PcsUse.Honest.commit_words_id π hsc]
    exact hsv
  · refine ⟨wellFormed_claimBytesOf (by rw [hqr]; exact LeanPcs.digestBytes_length _) hql hvq, ?_⟩
    rw [hqr]
    exact verify_honest π hvq hqc reduced.quotient.1 hql reduced.quotient.2 hqv hpq

end Honest

end

open Spec Spec.Pi2 Spec.Field Spec.Keccak LeanPcs.Field
open Security.Middle
open LeanPCS.Security.Recursion (Setup statementOf)

/-! ## The frame's bytes -/

/-- The frame's resolved claim, a 32-byte key naming a nonzero address and a 32-byte message, `66` bytes, π2's. -/
structure ClaimFacts (claim : Frame.ResolvedClaim) : Prop where
  keyLen : claim.key.length = 32
  msgLen : claim.msg.length = 32
  keyNonzero : claim.key.any (· != 0) = true
  bytesLen : claim.bytes.length = claimBytesLen
  publicInput : Spec.Pi2.publicInputOf claim.bytes = some claim.msg

theorem claimOf_facts (d : Deployment) (i : Input) : ClaimFacts (claimOf d i) := by
  have ha : d.address.toList.length = Frame.piopBytes := by simp [Frame.piopBytes]
  have hpi : i.toList.length = 32 := by simp
  have hk : (claimOf d i).key.length = 32 := by
    simp [claimOf, Deployment.key, Frame.emptyKey, ha, Frame.piopBytes]
  have hkz : (claimOf d i).key.any (· != 0) = true := by
    simp only [claimOf, Deployment.key, Frame.emptyKey, List.any_append, d.nonzero, Bool.true_or]
  have hb : (claimOf d i).bytes = 32 :: 32 :: ((claimOf d i).key ++ i.toList) := by
    simp [Frame.ResolvedClaim.bytes, claimOf, hpi, Deployment.key, Frame.emptyKey, ha, Frame.piopBytes]
  have hl : (claimOf d i).bytes.length = claimBytesLen := by
    rw [hb]; simp [hk, claimBytesLen, keyBytes, msgBytes]
  have hk' : d.key.length = 32 := hk
  refine ⟨hk, hpi, hkz, hl, ?_⟩
  rw [hb]
  unfold Spec.Pi2.publicInputOf
  simp only
  split_ifs with hc
  · simp [keyBytes, claimOf, List.drop_left' hk']
  · exfalso
    apply hc
    refine ⟨by rw [← hb]; exact hl, rfl, rfl, ?_⟩
    simp [slice, claimOf, Deployment.key, Frame.emptyKey, ha, Frame.piopBytes, keyBytes]

/-- A frame with a 32-byte key and message starts its proof at `66`. -/
theorem proofStart_frame {rc : Frame.ResolvedClaim} {S tr : Bytes} (hk : rc.key.length = 32)
    (hm : rc.msg.length = 32) (hz : rc.key.any (· != 0) = true) (hS : S.length = 40) :
    Frame.proofStart (Frame.proofFrame rc S tr) = some 66 := by
  have hb : rc.bytes = 32 :: 32 :: (rc.key ++ rc.msg) := by
    simp [Frame.ResolvedClaim.bytes, hk, hm]
  unfold Frame.proofFrame
  rw [hb]
  simp only [Frame.proofStart, List.cons_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
    List.length_append, hk, hm, Frame.statementLen, Frame.h40Bytes, hS]
  have h32 : (32 : UInt8).toNat = 32 := rfl
  rw [List.append_assoc, List.append_assoc, h32, List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega), hz]
  simp [Frame.keyLengths]

/-- The honest frame names M's input. -/
theorem inputOf_frameOf (d : Deployment) (i : Input) (proof : Middle.Proof) (pi2 : Spec.Pi2.Proof) :
    inputOf d (frameOf (claimOf d i) proof pi2).data = some i := by
  obtain ⟨hk, hm, hkz, -, -⟩ := claimOf_facts d i
  have hS : (Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst)).length = 40 :=
    PcsUse.Honest.pcsStatement_length (fun x ↦ keccakF1600 x) _
  have hst := proofStart_frame (tr := pi2.transcript) hk hm hkz hS
  have hr : Frame.resolvedClaim (frameOf (claimOf d i) proof pi2).data = some (claimOf d i) := by
    have hk' : d.key.length = 32 := hk
    have hm' : i.toList.length = 32 := hm
    have hdata : (frameOf (claimOf d i) proof pi2).data = 32 :: 32 :: (d.key ++ (i.toList ++
        (Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst) ++ pi2.transcript))) := by
      simp [frameOf, Frame.proofFrame, Frame.ResolvedClaim.bytes, claimOf, hk', hm']
    have h32 : (32 : UInt8).toNat = 32 := rfl
    have hst' : Frame.proofStart (frameOf (claimOf d i) proof pi2).data = some 66 := hst
    unfold Frame.resolvedClaim
    rw [hst', hdata]
    simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.headD_cons, h32, List.drop_succ_cons,
      List.drop_zero, List.take_left' hk', List.drop_left' hk']
    rw [show 66 - 2 - 32 = 32 from rfl, List.take_left' hm']
    rfl
  unfold inputOf
  rw [hr]
  simp [claimOf, Vector.toList]

/-! ## The honest frame checked -/

section Honest

variable (π : KeccakState → Id KeccakState)

/-- The traced check of the honest frame. π2's transcript reduced by π2's
traced verifier to `head, reduced`, the check draws `head` and returns the block's verdict on M's and π2's openings
iff the returned statement is the frame's. -/
theorem checkT_frameOf (T : Target) (st : Setup) {claim : Frame.ResolvedClaim} (hcf : ClaimFacts claim)
    (proof : Middle.Proof) (pi2 : Spec.Pi2.Proof) {head reduced}
    (hT : Id.run (verifyTWith π (T.instanceAt st) claim.bytes pi2.transcript) = some (head, reduced)) :
    Id.run (checkTWith π T st (frameOf claim proof pi2)) =
      if statementOf (T.instanceAt st) reduced =
          Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst) then
        (some head, Id.run (Frame.blockProvesWith π (fun c ↦ pure (Frame.pcsStatement c))
          (Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst))
          (proof.openings.toList ++ pi2.openings)))
      else (some head, false) := by
  obtain ⟨hk, hm, hkz, hcl, -⟩ := hcf
  have hS : (Frame.pcsStatement ((proof.openings.toList ++ pi2.openings).map Prod.fst)).length = 40 :=
    PcsUse.Honest.pcsStatement_length (fun x ↦ keccakF1600 x) _
  have hparse := Chain.Complete.frame_parse32 (tr := pi2.transcript) hk hm hkz hS
  unfold checkTWith frameOf
  simp only
  rw [hparse.1, hparse.2]
  simp only [Id.run_bind]
  rw [List.take_left' hcl, List.drop_left' hcl, hT]
  simp only
  split <;> rfl

end Honest

/-- π2's honest proof has three openings. -/
theorem proveWitness_openings {π : KeccakState → Id KeccakState} {inst : Instance} {claim reads : Bytes}
    {w : Array K} {proof : Spec.Pi2.Proof} (h : Id.run (proveWitnessWith π inst claim reads w) = some proof) :
    proof.openings.length = 3 := by
  obtain ⟨-, -, -, reduced, -, pw, ps, pq, -, -, -, -, -, -, rfl⟩ := proveWitness_some π h
  simp [Instance.claims]

/-- The honest frame is accepted at a function, off a degenerate `α`. At `g`,
π2's setup commitment `g`'s honest one, M's proof with the graph returning its claims and its openings well-formed and
accepted at `g`, and π2's proof made, the traced frame check draws a head and accepts unless its `α` is in
`alphaBad`. -/
theorem honest_accepts {T : Target} (hw : WitnessFacts T) (ha : AlgebraClaims T.fold) (hwz : WitnessNonzero T)
    (hd : Deployed T) (g : KeccakState → KeccakState) (st : Setup)
    {sc : Spec.LeanPcs.Prover.Committed (T.circuitAt st.fixed).setupShape}
    (hsc : Id.run (Spec.LeanPcs.Prover.commit (M := Id) g (T.circuitAt st.fixed).setupShape
      (setupWords (T.circuitAt st.fixed))) = some sc) (hst : sc.commitment = st.pi2)
    {claim : Frame.ResolvedClaim} (hcf : ClaimFacts claim) {proof : Middle.Proof}
    (hgraph : (T.graph st.fixed).run (T.iv st.fixed) claim.msg proof.stream = some (proof.openings.toList.map Prod.fst))
    (hop1 : ∀ o ∈ proof.openings.toList, Frame.wellFormed o.1 = true ∧
      Id.run (Spec.LeanPcs.verifyBytesWith (M := Id) (fun x ↦ pure (g x)) Frame.logInvRate o.1 o.2) = true)
    {pi2 : Spec.Pi2.Proof}
    (h2 : Id.run (Spec.Pi2.proveWith (m := Id) g (T.instanceAt st) (T.planAt st.fixed) claim.bytes proof.stream) =
      some pi2) :
    ∃ head, (Id.run (checkTWith (m := Id) g T st (frameOf claim proof pi2))).1 = some head ∧
      (head.alpha ∉ Pi2.Complete.alphaBad (T.instanceAt st).circuit →
        (Id.run (checkTWith (m := Id) g T st (frameOf claim proof pi2))).2 = true) := by
  have hl3 : proof.openings.toList.length = 3 := by simp
  obtain ⟨hcalls, hreads, hholds, hsat, hsig⟩ := hw st.fixed claim.msg proof.stream _ hcf.msgLen hgraph
  set inst := T.instanceAt st
  set plan := T.planAt st.fixed
  set w := plan.witness (plan.words claim.msg proof.stream)
  set reads := plan.reads w
  have hc1 : inst.innerCalls = [] := hcalls
  have hpo := hcf.publicInput
  -- π2's proof, unfolded, and the verifier's head
  have h2' : Id.run (proveWitnessWith (m := Id) g inst claim.bytes reads w) = some pi2 := by
    unfold Spec.Pi2.proveWith at h2
    rw [hpo] at h2
    exact h2
  obtain ⟨stream, wCom, qCom, reduced, sCom, pw, ps, pq, hstr, hver, hsCom, hpw, hps, hpq, rfl⟩ :=
    proveWitness_some g h2'
  obtain ⟨head, hT⟩ := exists_verifyT_of_verify g hver
  obtain ⟨publicInput', s₁, s₂, hpo', hrun1, hrun2⟩ := verifyT_parts g hT
  rw [hpo] at hpo'
  cases hpo'
  have hfacts : Pi2.Sound.Facts inst := hd.facts st
  have hreads3 : inst.spec.reads = [.hash, .hash, .hash] := hd.reads st.fixed
  have hhs := post_tailWith g inst.spec head _ _ _ hrun2
  obtain ⟨hhl, hh40⟩ := post_headWith g inst.spec _ _ _ _ hrun1
  rw [hreads3] at hhl
  have hcheck := checkT_frameOf g T st hcf proof ⟨stream, ((inst.claims reduced).drop
    inst.innerCalls.length).zip [pw, ps, pq]⟩ hT
  refine ⟨head, by rw [hcheck]; split <;> rfl, fun halpha ↦ ?_⟩
  -- the algebra: π2's claims hold on the committed words, its hashes are M's claims'
  have hc := ha inst g claim.bytes reads w claim.msg stream wCom qCom head
    (hd.fold st.fixed) hfacts hpo hreads3 (hd.logRow st.fixed) (hd.blockDiag st.fixed)
    (by rw [hreads, Chain.length_flatten_claimHash, List.length_map, hl3]) hsig hholds hsat
    (hwz st.fixed claim.msg proof.stream) hstr
    (headOf_of_verifyT g hT) halpha reduced hver
  have hhashes : reduced.hashes = (proof.openings.toList.map Prod.fst).map Frame.claimHash :=
    hashes_eq_claimHash (by rw [List.length_map, hl3]) hreads (by rw [hhs, hhl]; rfl)
      (fun x hx ↦ hh40 x (hhs ▸ hx)) hc.2.2.1
  have hcl3 : inst.claims reduced = [claimBytesOf reduced.witnessRoot reduced.witness,
      claimBytesOf (Spec.LeanPcs.digestBytes inst.setup.root) reduced.setup,
      claimBytesOf reduced.quotientRoot reduced.quotient] := by
    simp [Instance.claims, hc1]
  have hstmt : statementOf inst reduced = Frame.pcsStatement ((proof.openings.toList ++
      ((inst.claims reduced).drop inst.innerCalls.length).zip [pw, ps, pq]).map Prod.fst) := by
    rw [statementOf, hhashes, Frame.pcsStatement_eq]
    simp only [List.map_append, hc1, hcl3]
    rfl
  rw [hcheck, ite_eq_left hstmt]
  -- the openings: M's and π2's
  have hscs : sCom = sc := Option.some.inj (hsCom.symm.trans hsc)
  subst hscs
  have h2o := pi2_openings_accepted g hfacts hstr hc hsCom hst.symm hpw hps hpq
  rw [hc1, hcl3]
  refine blockProves_of_accepted g ?_ ?_ fun o ho ↦ ?_
  · simp
  · simp [Frame.maxPcsClaimsPerStatement]
  · rcases List.mem_append.mp ho with ho | ho
    · exact hop1 o ho
    · exact h2o o ho

/-! ## The honest chain traced -/

/-- The honest chain's result is the traced experiment's. -/
theorem expT_eq {d : Deployment} {fold : Spec.Pi2.Fold} {graph : Root → Spec.Record.Graph} (hg : Graphed d fold graph)
    (hm : MiddleHonest d) (base : StockProver) (a : Setup → Rpm.Comp (Input × Execution)) :
    Prod.snd <$> honestChain d fold base plainOuter a = TOut.result <$> expT d (targetOf d fold graph) base a := by
  unfold honestChain expT
  rw [chainSetup_target hg]
  simp only [map_bind]
  refine bind_congr fun s ↦ ?_
  rcases s with _ | st
  · simp only [map_bind, map_pure]
  · simp only [map_bind]
    refine bind_congr fun c ↦ ?_
    obtain ⟨i, e⟩ := c
    unfold honestWith
    dsimp only
    rcases hb : Id.run (base keccakPerm d.program i e d.rate) with _ | u
    · simp only [map_pure]
    · simp only
      by_cases hu : acceptsU d.program i u
      · simp only [hu, Bool.not_true, Bool.false_eq_true, ↓reduceIte, map_bind]
        refine bind_congr fun o ↦ ?_
        rcases o with _ | proof
        · simp only [map_pure]
        · unfold restWith
          simp only [checked_eq hm, map_bind]
          refine bind_congr fun v ↦ bind_congr fun r ↦ ?_
          by_cases hvr : (!v || !r) = true
          · simp only [hvr, ↓reduceIte, map_pure]
          · simp only [hvr, Bool.false_eq_true, ↓reduceIte]
            unfold wrap plainOuter
            rw [instanceAt_target hg, hg.compiled]
            simp only [bind_assoc, map_bind]
            refine bind_congr fun o ↦ ?_
            rcases o with _ | pi2
            · simp only [pure_bind, map_pure]
            · by_cases hl : (pi2.openings.length != 3) = true
              · simp only [hl, ↓reduceIte, pure_bind, map_pure]
              · simp only [hl, Bool.false_eq_true, ↓reduceIte, pure_bind, map_bind, map_pure]
                change frameAccepts d _ (frameOf (claimOf d i) proof pi2) >>= _ = _
                rw [frameAccepts_eq d _ st _ (by rw [inputOf_frameOf]; rfl), bind_map_left]
      · simp only [hu, Bool.not_false, ↓reduceIte, map_pure]

end Chain.Complete

end
