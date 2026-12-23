module

public import Membership.Contract.Transcript
public import Security.Contracts

/-!
# The membership contract is its verifier

**`contract_eq_verifyFrame`**: on every input, the deployed contract (`Spec.Membership.contract`, the deployed
graph run on the calldata at Keccak-f[1600], `Spec.Evm.run`) returns exactly what the verifier
(`Spec.Membership.verifyFrame`) returns: the statement `pcs_statement` of the three claims, or a revert where the
verifier rejects. So `Security.Contracts.MembershipContractIsVerifier` holds (`contractIsVerifier`), kernel-checked,
with no hypothesis. And the model of the games is the deployed verifier, by definition (`modelIsDeployed`).

The proof: the entry's checks are the verifier's (`entryOk_iff`: the length, the lengths `32, 64`, a zero
`piop_key`); the graph's leaves hold the verifier's transcript (`leafOK`); the node it requires nonzero holds the
denominators' product times `s Z'(s)` (`checkId_spec`), which vanishes exactly where `claimsAt` rejects
(`claimsAt_eq`); otherwise the claims' nodes hold the verifier's claims (`reduceIds_spec`) and the contract packs
them, with the roots and answers it copies from the calldata (or holds as constants, for the index), into the
claims' bytes (`claimBytes_eq`), whose `pcs_statement` it returns.

Everything is over the whole input space: no hypothesis on the calldata, no evaluated check. The equality is at
Keccak-f[1600], the deployed permutation (`Spec.Evm.run`); the games run the verifier over the random permutation
(`Spec.Membership.verifyFrameWith`), not the graph, so no statement of the graph over a permutation is needed: the
graph evaluates every node, and its five Keccak calls are the verifier's chain's, in order.
-/

@[expose] public section

namespace Membership.Contract

open Spec Spec.Evm Spec.Membership LeanVM.Parameters LeanVM.Protocol Program Formula

/-! ## The entry -/

theorem beNat_pair (a b : UInt8) : beNat [a, b] = 256 * 32 + 64 ↔ [a, b] = ([32, 64] : Bytes) := by
  simp only [beNat, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, List.cons.injEq, and_true]
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  constructor
  · intro h
    exact ⟨UInt8.toNat_inj.mp (by simp; omega), UInt8.toNat_inj.mp (by simp; omega)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- **The entry's checks**: the length, the claim's lengths `32, 64`, a zero `piop_key`. -/
theorem entryOk_iff (d : Bytes) : entryOk Data.graph d = true ↔
    d.length = 346 ∧ d.take 2 = [32, 64] ∧ ((d.drop 22).take 12).all (· == 0) = true := by
  simp only [entryOk, Bool.and_eq_true, beq_iff_eq, show Data.graph.inputLen = 346 from rfl,
    show Data.graph.keyLen = 32 from rfl, show Data.graph.msgLen = 64 from rfl]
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

theorem mapM_id {α β : Type} (f : α → Id β) (l : List α) : Id.run (l.mapM f) = l.map (fun a ↦ Id.run (f a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons]; exact congrArg (List.cons _) ih

/-- The deployed graph's run: the entry, the value required nonzero, the statement of the claims it packs. -/
theorem contract_eq (d : Bytes) : Spec.Membership.contract d =
    if entryOk Data.graph d = true then
      if W d 169 = 0 then none
      else some (Frame.h40 Frame.statementTag
        (Data.graph.claims.map fun c ↦ Frame.claimHash (claimBytes d (vals d) c)).flatten)
    else none := by
  have hz : Data.graph.zero = [] := rfl
  have hn : Data.graph.nonzero = [169] := rfl
  have hg : Data.graph.given = (0, 0) := rfl
  unfold Spec.Membership.contract Evm.run runWith
  by_cases he : entryOk Data.graph d = true
  · simp only [he, hz, hn, hg, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.all_nil, List.all_cons,
      Bool.and_true, Bool.false_or]
    simp only [Id.run_bind]
    have hv : (evalWith keccakPerm Data.graph d).run = vals d := rfl
    have hw' : wordAt (vals d) 169 = W d 169 := by rw [W_vals]; rfl
    rw [hv, hw']
    by_cases hw : W d 169 = 0
    · simp [hw]
    · simp [hw, bytesAt]
      rfl
  · simp only [he, Bool.false_eq_true, ↓reduceIte]
    rfl

/-! ## The verifier, unfolded -/

/-- The commitments the input names: `W`'s and `T`'s roots and answers. -/
def commitmentsOf (d : Bytes) : Commitments :=
  ⟨⟨LeanPcs.digestOfBytes ((d.drop 98).take 40), scalarAt d 0⟩,
    ⟨LeanPcs.digestOfBytes ((d.drop 138).take 40), scalarAt d 1⟩⟩

theorem wellFormed_iff {d : Bytes} (hlen : d.length = 346) :
    (stmtOf d).wellFormed = ((d.drop 22).take 12).all (· == 0) := by
  simp [stmtOf, parseInput, Statement.wellFormed, hlen, List.drop_take, List.drop_drop]

/-- **The verifier**: the entry's checks, then the statement of `claimsAt`'s claims on the input's commitments. -/
theorem verifyFrame_eq (d : Bytes) : verifyFrame d =
    if d.length = 346 ∧ d.take 2 = [32, 64] ∧ ((d.drop 22).take 12).all (· == 0) = true then
      (claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
        (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV).map fun cl ↦
          Frame.pcsStatement (cl.pcsClaims Data.indexCommitment (commitmentsOf d))
    else none := by
  unfold verifyFrame verifyFrameWith verifyFrameAt
  by_cases hlen : d.length = 346
  swap
  · simp [hlen, inputLen]
  by_cases h2 : d.take 2 = [32, 64]
  swap
  · simp [hlen, h2, inputLen]
  simp only [hlen, h2, inputLen, bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, true_and,
    parseInput_eq]
  unfold verifyWith
  rw [wellFormed_iff hlen, show logRows = 22 from rfl]
  by_cases hk : ((d.drop 22).take 12).all (· == 0) = true
  swap
  · simp [hk]
  simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Id.run_bind]
  rw [reduce_eq]
  have h0 : halvesRoot (rootAt d 0) = some ((d.drop 98).take 40) := halvesRoot_rootHalves (by simp [hlen])
  have h1 : halvesRoot (rootAt d 1) = some ((d.drop 138).take 40) := halvesRoot_rootHalves (by simp [hlen])
  rcases claimsAt 22 (leafVals d).words (leafVals d).α (leafVals d).s (leafVals d).t (leafVals d).r (leafVals d).x
    (leafVals d).c (leafVals d).sum (leafVals d).nU (leafVals d).nV with _ | cl
  · rfl
  · simp only [Option.map_some, h0, h1]
    rfl

end Membership.Contract

end
