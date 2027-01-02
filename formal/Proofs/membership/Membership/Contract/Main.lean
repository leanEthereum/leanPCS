module

public import Membership.Contract.Transcript
public import Security.Contracts
import PcsUse.Frame

/-!
# The membership contract is its verifier

**`contract_eq_verifyFrame`**: on every input, the deployed contract (`Spec.Membership.contract`, the deployed
graph run on the calldata at Keccak-f[1600], `Spec.Evm.run`) returns exactly what the verifier
(`Spec.Membership.verifyFrame`) returns: the statement `pcs_statement` of the three claims, or a revert where the
verifier rejects. So `Security.Contracts.MembershipContractIsVerifier` holds (`contractIsVerifier`), kernel-checked,
with no hypothesis. And the model of the games is the deployed verifier, by definition, given that the deployed
index commitment is the games' honest one (`modelIsDeployed`).

The proof: the entry's checks are the verifier's (`entryOk_iff`: the length, the lengths `32, 40`, a zero
`piop_key`); the graph's leaves hold the verifier's transcript (`leafOK`); the node it requires nonzero holds the
denominators' product (`checkId_spec`), which vanishes exactly where `claimsAt` rejects
(`claimsAt_eq`); otherwise the claims' nodes hold the verifier's claims (`reduceIds_spec`) and the contract packs
them, with the roots it copies from the calldata (or holds as constants, for the index), into the claims' bytes
(`claimBytes_eq`), whose `pcs_statement` it returns.

Everything is over the whole input space: no hypothesis on the calldata, no evaluated check. The equality is at
Keccak-f[1600], the deployed permutation (`Spec.Evm.run`); the games run the verifier over the random permutation
(`Spec.Membership.verifyFrameWith`), not the graph, so no statement of the graph over a permutation is needed: the
graph evaluates every node, and its four chain hashes are the verifier's chain's, in order.
-/

@[expose] public section

namespace Security.Contracts

theorem membershipIndexCheck_iff : membershipIndexCheck () = true ↔ MembershipIndexIsDeployed := decide_eq_true_iff

end Security.Contracts

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership LeanVM.Parameters LeanPcs.Protocol Base.Evm Program Formula LeanVM.Protocol

local notation "W" => Base.Evm.W Spec.Membership.Data.graph
attribute [local irreducible] Base.Evm.W

local notation "V" => Base.Evm.V Spec.Membership.Data.graph

/-! ## The entry -/

theorem beNat_pair (a b : UInt8) : beNat [a, b] = 256 * 32 + 40 ↔ [a, b] = ([32, 40] : Bytes) := by
  simp only [beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, List.cons.injEq, and_true]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  constructor
  · intro h
    exact ⟨UInt8.toNat_inj.mp (by simp; omega), UInt8.toNat_inj.mp (by simp; omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The entry's checks**: the length, the claim's lengths `32, 40`, a zero `piop_key`. -/
theorem entryOk_iff (d : Bytes) : entryOk Data.graph d = true ↔
    d.length = 274 ∧ d.take 2 = [32, 40] ∧ ((d.drop 22).take 12).all (· == 0) = true := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, show Data.graph.inputLen = 274 from rfl,
    show Data.graph.keyLen = 32 from rfl, show Data.graph.msgLen = 40 from rfl]
  constructor
  · rintro ⟨⟨hl, h2⟩, hk⟩
    rw [bytesAt_eq (by omega)] at h2 hk
    obtain ⟨a, b, rest, rfl⟩ : ∃ a b rest, d = a :: b :: rest := by
      match d, hl with
      | a :: b :: rest, _ => exact ⟨a, b, rest, rfl⟩
    rw [List.drop_zero, show List.take 2 (a :: b :: rest) = [a, b] from rfl] at h2
    exact ⟨hl, (beNat_pair a b).mp h2, (beNat_eq_zero_iff _).mp hk⟩
  · rintro ⟨hl, h2, hk⟩
    rw [bytesAt_eq (by omega), bytesAt_eq (by omega), List.drop_zero]
    refine ⟨⟨hl, ?_⟩, (beNat_eq_zero_iff _).mpr hk⟩
    rw [h2]
    rfl

/-! ## The contract, unfolded -/

/-- The deployed graph's run: the entry, the value required nonzero, the statement of the claims it packs. -/
theorem contract_eq (d : Bytes) : Spec.Membership.contract d =
    if entryOk Data.graph d = true then
      if W d 108 = 0 then none
      else some (Frame.h40 Frame.statementTag (Frame.statementInput
        (Data.graph.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals Data.graph d) c))))
    else none := by
  have hz : Data.graph.zero = [] := rfl
  have hn : Data.graph.nonzero = [108] := rfl
  have hg : Data.graph.given = (0, 0) := rfl
  unfold Spec.Membership.contract Evm.run runWith
  by_cases he : entryOk Data.graph d = true
  · simp only [he, hz, hn, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_nil, List.all_cons,
      Bool.and_true, Bool.false_or]
    simp only [Id.run_bind]
    have hv : (evalWith keccakPerm Data.graph d).run = vals Data.graph d := rfl
    have hw' : wordAt (vals Data.graph d) 108 = W d 108 := (W_def _ _).symm
    rw [hv, hw']
    by_cases hw : W d 108 = 0
    · simp [hw]
    · simp [hw, bytesAt, Frame.statementInput]
      rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## The verifier, unfolded -/

/-- The commitments the input names: `W`'s and `T`'s roots. -/
def commitmentsOf (d : Bytes) : Commitments :=
  ⟨⟨Spec.LeanPcs.digestOfBytes ((d.drop 74).take 40)⟩, ⟨Spec.LeanPcs.digestOfBytes ((d.drop 114).take 40)⟩⟩

theorem wellFormed_iff {d : Bytes} (hlen : d.length = 274) :
    (stmtOf d).wellFormed = ((d.drop 22).take 12).all (· == 0) := by
  simp [stmtOf, parseInput, Statement.wellFormed, hlen, List.drop_take, List.drop_drop]

/-- **The verifier**: the entry's checks, then the statement of `claimsAt`'s claims on the input's commitments. -/
theorem verifyFrame_eq (d : Bytes) : verifyFrame d =
    if d.length = 274 ∧ d.take 2 = [32, 40] ∧ ((d.drop 22).take 12).all (· == 0) = true then
      (claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
        (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV).map fun cl ↦
          Frame.pcsStatement (cl.pcsClaims Data.indexCommitment (commitmentsOf d))
    else none := by
  unfold verifyFrame verifyFrameWith verifyFrameAt verifyFrameBy
  by_cases hlen : d.length = 274
  swap
  · simp [hlen, inputLen]
  by_cases h2 : d.take 2 = [32, 40]
  swap
  · simp [hlen, h2, inputLen]
  simp only [hlen, h2, inputLen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_and,
    parseInput_eq]
  unfold verifyWith verifyBy
  rw [wellFormed_iff hlen, show logRows = 22 from rfl]
  by_cases hk : ((d.drop 22).take 12).all (· == 0) = true
  swap
  · simp [hk]
  simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [reduce_eq]
  have h0 : halvesRoot (rootAt d 74) = some ((d.drop 74).take 40) := halvesRoot_rootHalves (by simp [hlen])
  have h1 : halvesRoot (rootAt d 114) = some ((d.drop 114).take 40) := halvesRoot_rootHalves (by simp [hlen])
  rcases claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
    (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV with _ | cl
  · rfl
  · simp only [Option.map_some, h0, h1]
    rfl

/-! ## The claims' bytes -/

theorem wordValue_node (d : Bytes) (i : Nat) : wordValue d (vals Data.graph d) (.node i) = W d i :=
  (W_def _ _).symm

theorem drop_wordBytes {d : Bytes} {i : Nat} (h : isWord nodesL i = true) :
    (wordBytes (wordValue d (vals Data.graph d) (.node i))).drop 8 = elementBytes (V d i) := by
  rw [wordValue_node, ofE_V replayable d h, wordBytes_ofE, List.drop_left' (by simp)]

/-- **A claim's packed bytes** are the verifier's claim's: its point and value at word nodes, its root words the
commitment's bytes, the root tail's low 24 bytes replaced by the first coordinate's. -/
theorem claimBytes_eq {d : Bytes} (c : Evm.Claim) (pts : List Nat) (v : Nat) (hp : c.point = pts.map .node)
    (hv : c.value = .node v) (hw : ∀ i ∈ v :: pts, isWord nodesL i = true) (on : Spec.LeanPcs.Commitment)
    (hroot : ∀ x : E, wordBytes (wordValue d (vals Data.graph d) c.rootHead) ++
      wordBytes ((wordValue d (vals Data.graph d) c.rootTail >>> 192 <<< 192) ||| ofE x) =
        Spec.LeanPcs.digestBytes on.root ++ elementBytes x)
    (cl : Spec.Membership.Claim) (hcp : pts.map (V d) = cl.point) (hcv : V d v = cl.value) :
    claimBytes d (vals Data.graph d) c = cl.bytes on := by
  obtain ⟨clp, clv⟩ := cl
  subst hcp hcv
  set es : List Nat := pts ++ [v]
  have hes : pts.map Word.node ++ [Word.node v] = es.map .node := by simp [es]
  have hwe : ∀ i ∈ es, isWord nodesL i = true := fun i hi ↦ by
    rcases List.mem_append.mp hi with hi | hi
    · exact hw i (List.mem_cons_of_mem _ hi)
    · rw [List.mem_singleton.mp hi]; exact hw v List.mem_cons_self
  obtain ⟨e0, es', hes'⟩ : ∃ e0 es', es = e0 :: es' := by
    rcases hc : es with _ | ⟨e0, es'⟩
    · simp [es] at hc
    · exact ⟨e0, es', rfl⟩
  have hflat : (es.map (V d)).flatMap elementBytes = (pts.map (V d)).flatMap elementBytes ++ elementBytes (V d v) := by
    simp [es, List.flatMap_append]
  have hhead : wordValue d (vals Data.graph d) ((es.map Word.node).headD (.const 0)) = ofE (V d e0) := by
    rw [hes', List.map_cons, List.headD_cons, wordValue_node, ofE_V replayable d (hwe e0 (by rw [hes']; simp))]
  have htail : ((es.map Word.node).tail).flatMap (fun x ↦ (wordBytes (wordValue d (vals Data.graph d) x)).drop 8) =
      (es'.map (V d)).flatMap elementBytes := by
    rw [hes', List.map_cons, List.tail_cons, List.flatMap_map, List.flatMap_map]
    exact List.flatMap_congr fun i hi ↦ drop_wordBytes (hwe i (by rw [hes']; exact List.mem_cons_of_mem _ hi))
  simp only [claimBytes, Spec.Membership.Claim.bytes, Spec.LeanPcs.claimBytes, hp, hv, List.length_map]
  rw [hes, hhead, htail, List.append_assoc, List.append_assoc, ← List.append_assoc (wordBytes _), hroot,
    List.append_assoc, ← List.flatMap_cons (f := elementBytes), ← List.map_cons (f := V d), ← hes', hflat]
  simp only [LeanPcs.Claim.encode, Vector.length_toList, List.length_map, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, List.append_assoc]
  rfl

/-- The index root's tail word's 32 bytes: its last 8 bytes, then zeros. -/
def idxTailBytes : Bytes := ((Spec.LeanPcs.digestBytes Data.indexCommitment.root).drop 32) ++ List.replicate 24 0

/-- The index commitment's root, as the contract holds it: two words, its first 32 bytes big-endian, then the second
(`idxTail`) its last 8 bytes then zeros. `graph_claims` checks them against the contract graph's constants. -/
def idxHead : Nat := beNat ((Spec.LeanPcs.digestBytes Data.indexCommitment.root).take 32)

/-- The index root's second word in the contract (`idxHead`). -/
def idxTail : Nat := beNat idxTailBytes

theorem idx_words :
    wordBytes (idxHead % wordModulus) ++ idxTailBytes.take 8 = Spec.LeanPcs.digestBytes Data.indexCommitment.root ∧
    idxTail % wordModulus = beNat idxTailBytes ∧ idxTailBytes.length = 32 := by
  decide +kernel

theorem wordValue_const (d : Bytes) (vs : Array Value) (w : Nat) : wordValue d vs (.const w) = w % wordModulus :=
  rfl

/-- The index claim's root words are the index commitment's bytes, the first coordinate's after them. -/
theorem idx_bytes (d : Bytes) (vs : Array Value) (x : E) : wordBytes (wordValue d vs (.const idxHead)) ++
    wordBytes ((wordValue d vs (.const idxTail) >>> 192 <<< 192) ||| ofE x) =
      Spec.LeanPcs.digestBytes Data.indexCommitment.root ++ elementBytes x := by
  obtain ⟨h1, h2, h3⟩ := idx_words
  rw [wordValue_const, wordValue_const, h2, wordBytes_tail h3, ← List.append_assoc, h1]

/-- The claims' points and values are word nodes. -/
theorem words_isWord (o : Out) (ho : reduceIds = some o) :
    (∀ i ∈ o.wVal :: o.wPt, isWord nodesL i = true) ∧ (∀ i ∈ o.fVal :: o.fPt, isWord nodesL i = true) ∧
      (∀ i ∈ o.cVal :: o.cPt, isWord nodesL i = true) := by
  have e : reduceIds.map (fun o ↦ ((o.wVal :: o.wPt).all (isWord nodesL) && (o.fVal :: o.fPt).all (isWord nodesL) &&
      (o.cVal :: o.cPt).all (isWord nodesL))) = some true := by decide +kernel
  rw [ho, Option.map_some, Option.some.injEq] at e
  simp only [Bool.and_eq_true, List.all_eq_true] at e
  exact ⟨e.1.1, e.1.2, e.2⟩

/-- **The graph's claims**: their roots, and the program's points and values. -/
theorem graph_claims (o : Out) (h : outClaims o = Data.graph.claims.map fun c ↦ (c.point, c.value)) :
    Data.graph.claims = [⟨.calldata 74, .calldata 106, o.wPt.map .node, .node o.wVal⟩,
      ⟨.const idxHead, .const idxTail, o.fPt.map .node, .node o.fVal⟩,
      ⟨.calldata 114, .calldata 146, o.cPt.map .node, .node o.cVal⟩] := by
  have hh : Data.graph.claims.map (fun c ↦ (c.rootHead, c.rootTail)) =
      [(.calldata 74, .calldata 106), (.const idxHead, .const idxTail), (.calldata 114, .calldata 146)] := by
    decide +kernel
  generalize Data.graph.claims = l at h hh ⊢
  rcases l with _ | ⟨⟨a0, b0, p0, v0⟩, _ | ⟨⟨a1, b1, p1, v1⟩, _ | ⟨⟨a2, b2, p2, v2⟩, _ | ⟨c3, l⟩⟩⟩⟩ <;>
    simp only [outClaims, List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, reduceCtorEq, and_false,
      and_true] at h hh ⊢
  obtain ⟨⟨hp0, hv0⟩, ⟨hp1, hv1⟩, ⟨hp2, hv2⟩⟩ := h
  obtain ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩ := hh
  subst hp0 hv0 hp1 hv1 hp2 hv2
  exact ⟨rfl, rfl, rfl⟩

/-! ## The contract is the verifier -/

/-- The program's run: some claims. -/
theorem reduceIds_some : ∃ o, reduceIds = some o ∧ outClaims o = Data.graph.claims.map fun c ↦ (c.point, c.value) :=
  Option.map_eq_some_iff.mp reduceIds_eq

/-- The graph's root words of a claim: the root's 40 bytes, then the first coordinate's 24. -/
theorem root_words {d : Bytes} (hlen : d.length = 274) {o : Nat} (ho : o + 64 ≤ 274) (x : E) :
    wordBytes (wordValue d (vals Data.graph d) (.calldata o)) ++
      wordBytes ((wordValue d (vals Data.graph d) (.calldata (o + 32)) >>> 192 <<< 192) ||| ofE x) =
        Spec.LeanPcs.digestBytes (Spec.LeanPcs.digestOfBytes ((d.drop o).take 40)) ++ elementBytes x := by
  simp only [wordValue]
  rw [wordBytes_beNat (length_bytesAt _ _ _), wordBytes_tail (length_bytesAt _ _ _),
    digestBytes_digestOfBytes (by simp [hlen]; omega), bytesAt_eq (by omega), bytesAt_eq (by omega),
    ← List.append_assoc]
  congr 1
  rw [List.take_take, show min 8 32 = 8 from rfl, show (40 : Nat) = 32 + 8 from rfl, List.take_add, List.drop_drop,
    Nat.add_comm]

/-- **The deployed membership contract is its verifier**: on every input, it returns the statement
`pcs_statement` of the verifier's three claims, or reverts exactly where the verifier rejects. -/
theorem contract_eq_verifyFrame (d : Bytes) : Spec.Membership.contract d = verifyFrame d := by
  rw [contract_eq, verifyFrame_eq]
  simp only [entryOk_iff]
  by_cases h : d.length = 274 ∧ d.take 2 = [32, 40] ∧ ((d.drop 22).take 12).all (· == 0) = true
  swap
  · simp only [h, ↓reduceIte]
  simp only [h, and_self, ↓reduceIte]
  obtain ⟨hlen, h2, -⟩ := h
  have hI := leafOK hlen h2
  have hcheck : checkId = some 108 := by
    obtain ⟨c, hc, e⟩ := Option.map_eq_some_iff.mp checkId_eq
    rw [hc, List.singleton_inj.mp (e.trans (rfl : Data.graph.nonzero = [108]))]
  have hchk : V d 108 = checkVal (leafVals d) := checkId_spec (data := d) _ hI 108 hcheck
  have h156 : W d 108 = ofE (V d 108) := ofE_V replayable d (by decide +kernel)
  simp only [claimsAt_eq, h156, hchk, ofE_zero_iff]
  by_cases hz : checkVal (leafVals d) = 0
  · simp only [hz, ↓reduceIte, Option.map_none]
  simp only [hz, ↓reduceIte, Option.map_some, Option.some.injEq]
  obtain ⟨o, ho, hout⟩ := reduceIds_some
  obtain ⟨hw1, hw2, hf1, hf2, hc1, hc2⟩ := reduceIds_spec (data := d) (leafVals d) hI hz o ho
  have hwords := words_isWord o ho
  have e1 := claimBytes_eq ⟨.calldata 74, .calldata 106, o.wPt.map .node, .node o.wVal⟩ o.wPt o.wVal rfl rfl
    hwords.1 (commitmentsOf d).witness (root_words (o := 74) hlen (by norm_num)) _ hw1 hw2
  have e2 := claimBytes_eq ⟨.const idxHead, .const idxTail, o.fPt.map .node, .node o.fVal⟩ o.fPt o.fVal rfl rfl
    hwords.2.1 Data.indexCommitment (idx_bytes d (vals Data.graph d)) _ hf1 hf2
  have e3 := claimBytes_eq ⟨.calldata 114, .calldata 146, o.cPt.map .node, .node o.cVal⟩ o.cPt o.cVal rfl rfl
    hwords.2.2 (commitmentsOf d).table (root_words (o := 114) hlen (by norm_num)) _ hc1 hc2
  rw [Frame.pcsStatement_eq, graph_claims o hout]
  simp only [List.map_cons, List.map_nil, Claims.pcsClaims]
  rw [e1, e2, e3]

/-- **`Security.Contracts.MembershipContractIsVerifier`**: the deployed contract is its verifier, on every input. -/
theorem contractIsVerifier : Security.Contracts.MembershipContractIsVerifier := contract_eq_verifyFrame

/-- **`Security.Contracts.MembershipModelIsDeployed`**, given that the deployed index commitment is the honest one
(`Security.Contracts.MembershipIndexIsDeployed`, evaluated by `lake exe membership-data-check`): the deployed verifier
is, by definition, the verifier over a permutation at Keccak-f[1600] and the deployed index commitment. -/
theorem modelIsDeployed (h : Security.Contracts.MembershipIndexIsDeployed) :
    Security.Contracts.MembershipModelIsDeployed := ⟨h, fun _ ↦ rfl⟩

end Membership.Contract

end
